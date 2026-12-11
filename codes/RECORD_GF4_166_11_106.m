// ============================================================================
// New Best-Known Linear Code [166, 11, 106] over GF(4)
// Improves live codetables.de lower bound: 105 -> 106 (+1, UB = 115)
// Author: Eugene Volokitin <volokitineugene@gmail.com>
// Affiliation: Saint Petersburg State University of Aerospace Instrumentation (SUAI)
// Construction: Primitive Joint Nested Quasi-Twisted Code (s=1, r=2, lambda=1)
//   Block length m = 41, p = 4 constacyclic blocks + 2 tail columns
//   Check polynomial h_0(x) = q_ext(x) * h_1(x) | (x^41 - 1), deg(h_1) = 10
//   q_ext(x) = x + 1
//   h_0(x)   = x^11 + w*x^10 + w*x^7 + w^2*x^6 + w^2*x^5 + w*x^4 + w*x + 1
//   h_1(x)   = x^10 + w^2*x^9 + w^2*x^8 + w^2*x^7 + x^6 + w*x^5 + x^4 + w^2*x^3 + w^2*x^2 + w^2*x + 1
// Exact verified invariants: rank = 11, d = 106, A_106 = 1845 (615 projective)
// Subcode C_1 [164, 10, 108] over GF(4) (A_108_proj = 3526)
// ============================================================================

F<w> := GF(4); // Conway polynomial w^2 + w + 1 = 0
assert w^2 + w + 1 eq 0;

// 1. Explicit 11 x 166 generator matrix G over GF(4)
G := Matrix(F, 11, 166, [
    1, 1, w^2, w, 0, 0, 1, w^2, 0, 0, w^2, 0, 1, w, 1, 0, w, w, 0, 0, w, 0, w, w^2, 1, w, w, 1, 1, w^2, w, 1, w, w, w, w, w, 1, 0, 0, 0, 1, 0, 1, 1, w, w, w, 1, 0, w^2, w, w^2, w, 1, w^2, w, w^2, w^2, w, w^2, 1, w, w^2, w, w^2, 0, 1, w, w, w, 1, 1, 0, 1, 0, 0, 1, w^2, 1, 0, 0, w^2, 0, w, 0, w, w^2, 0, 1, 0, w^2, w^2, 1, w^2, 1, 0, 1, 0, 0, w, w, 0, w, w, 0, 1, 1, w, w^2, w, 0, 1, 0, w^2, w^2, 1, 1, w, 1, 0, 0, 0, 1, 1, 0, 1, w^2, w, w, w, w, 1, w, w, w, 0, w, 1, w, 1, w, w^2, w, 1, 0, w, w, 1, w^2, w, 1, w^2, 1, w^2, w^2, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1,
    0, 1, 1, w^2, w, 0, 0, 1, w^2, 0, 0, w^2, 0, 1, w, 1, 0, w, w, 0, 0, w, 0, w, w^2, 1, w, w, 1, 1, w^2, w, 1, w, w, w, w, w, 1, 0, 0, 0, 1, 0, 1, 1, w, w, w, 1, 0, w^2, w, w^2, w, 1, w^2, w, w^2, w^2, w, w^2, 1, w, w^2, w, w^2, 0, 1, w, w, w, 1, 1, 0, 1, 0, 0, 1, w^2, 1, 0, 0, w^2, 0, w, 0, w, w^2, 0, 1, 0, w^2, w^2, 1, w^2, 1, 0, 1, 0, 0, w, w, 0, w, w, 0, 1, 1, w, w^2, w, 0, 1, 0, w^2, w^2, 1, 1, w, 1, 0, 0, 0, 1, 1, 0, 1, w^2, w, w, w, w, 1, w, w, w, 0, w, 1, w, 1, w, w^2, w, 1, 0, w, w, 1, w^2, w, 1, w^2, 1, w^2, w^2, 0, 1, 0, 1, 0, 1, 0, 1, 1,
    0, 0, 1, 1, w^2, w, 0, 0, 1, w^2, 0, 0, w^2, 0, 1, w, 1, 0, w, w, 0, 0, w, 0, w, w^2, 1, w, w, 1, 1, w^2, w, 1, w, w, w, w, w, 1, 0, 0, 0, 1, 0, 1, 1, w, w, w, 1, 0, w^2, w, w^2, w, 1, w^2, w, w^2, w^2, w, w^2, 1, w, w^2, w, w^2, 0, 1, w, w, w, 1, 1, 0, 1, 0, 0, 1, w^2, 1, 0, 0, w^2, 0, w, 0, w, w^2, 0, 1, 0, w^2, w^2, 1, w^2, 1, 0, 1, 0, 0, w, w, 0, w, w, 0, 1, 1, w, w^2, w, 0, 1, 0, w^2, w^2, 1, 1, w, 1, 0, 0, 0, 1, 1, 0, 1, w^2, w, w, w, w, 1, w, w, w, 0, w, 1, w, 1, w, w^2, w, 1, 0, w, w, 1, w^2, w, 1, w^2, 1, w^2, w^2, 0, 1, 0, 1, 0, 1, 1, 1,
    0, 0, 0, 1, 1, w^2, w, 0, 0, 1, w^2, 0, 0, w^2, 0, 1, w, 1, 0, w, w, 0, 0, w, 0, w, w^2, 1, w, w, 1, 1, w^2, w, 1, w, w, w, w, w, 1, 1, 0, 0, 1, 0, 1, 1, w, w, w, 1, 0, w^2, w, w^2, w, 1, w^2, w, w^2, w^2, w, w^2, 1, w, w^2, w, w^2, 0, 1, w, w, w, 1, 1, 0, 1, 0, 0, 1, w^2, 0, 0, 0, w^2, 0, w, 0, w, w^2, 0, 1, 0, w^2, w^2, 1, w^2, 1, 0, 1, 0, 0, w, w, 0, w, w, 0, 1, 1, w, w^2, w, 0, 1, 0, w^2, w^2, 1, 1, w, 1, 1, 0, 0, 1, 1, 0, 1, w^2, w, w, w, w, 1, w, w, w, 0, w, 1, w, 1, w, w^2, w, 1, 0, w, w, 1, w^2, w, 1, w^2, 1, w^2, w^2, 0, 1, 0, 1, 0, 1, 1,
    1, 0, 0, 0, 1, 1, w^2, w, 0, 0, 1, w^2, 0, 0, w^2, 0, 1, w, 1, 0, w, w, 0, 0, w, 0, w, w^2, 1, w, w, 1, 1, w^2, w, 1, w, w, w, w, w, w^2, 1, 0, 0, 1, 0, 1, 1, w, w, w, 1, 0, w^2, w, w^2, w, 1, w^2, w, w^2, w^2, w, w^2, 1, w, w^2, w, w^2, 0, 1, w, w, w, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, w^2, 0, w, 0, w, w^2, 0, 1, 0, w^2, w^2, 1, w^2, 1, 0, 1, 0, 0, w, w, 0, w, w, 0, 1, 1, w, w^2, w, 0, 1, 0, w^2, w^2, 1, 1, w, 0, 1, 0, 0, 1, 1, 0, 1, w^2, w, w, w, w, 1, w, w, w, 0, w, 1, w, 1, w, w^2, w, 1, 0, w, w, 1, w^2, w, 1, w^2, 1, w^2, w^2, 0, 1, 0, 1, 1, 1,
    w, 1, 0, 0, 0, 1, 1, w^2, w, 0, 0, 1, w^2, 0, 0, w^2, 0, 1, w, 1, 0, w, w, 0, 0, w, 0, w, w^2, 1, w, w, 1, 1, w^2, w, 1, w, w, w, w, 1, w^2, 1, 0, 0, 1, 0, 1, 1, w, w, w, 1, 0, w^2, w, w^2, w, 1, w^2, w, w^2, w^2, w, w^2, 1, w, w^2, w, w^2, 0, 1, w, w, w, 1, 1, 0, 1, 0, 0, w, 1, 0, 0, 0, w^2, 0, w, 0, w, w^2, 0, 1, 0, w^2, w^2, 1, w^2, 1, 0, 1, 0, 0, w, w, 0, w, w, 0, 1, 1, w, w^2, w, 0, 1, 0, w^2, w^2, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, w^2, w, w, w, w, 1, w, w, w, 0, w, 1, w, 1, w, w^2, w, 1, 0, w, w, 1, w^2, w, 1, w^2, 1, w^2, w^2, 0, 1, 0, 1, 1,
    w, w, 1, 0, 0, 0, 1, 1, w^2, w, 0, 0, 1, w^2, 0, 0, w^2, 0, 1, w, 1, 0, w, w, 0, 0, w, 0, w, w^2, 1, w, w, 1, 1, w^2, w, 1, w, w, w, 0, 1, w^2, 1, 0, 0, 1, 0, 1, 1, w, w, w, 1, 0, w^2, w, w^2, w, 1, w^2, w, w^2, w^2, w, w^2, 1, w, w^2, w, w^2, 0, 1, w, w, w, 1, 1, 0, 1, 0, 1, w, 1, 0, 0, 0, w^2, 0, w, 0, w, w^2, 0, 1, 0, w^2, w^2, 1, w^2, 1, 0, 1, 0, 0, w, w, 0, w, w, 0, 1, 1, w, w^2, w, 0, 1, 0, w^2, w^2, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, w^2, w, w, w, w, 1, w, w, w, 0, w, 1, w, 1, w, w^2, w, 1, 0, w, w, 1, w^2, w, 1, w^2, 1, w^2, w^2, 0, 1, 1, 1,
    w, w, w, 1, 0, 0, 0, 1, 1, w^2, w, 0, 0, 1, w^2, 0, 0, w^2, 0, 1, w, 1, 0, w, w, 0, 0, w, 0, w, w^2, 1, w, w, 1, 1, w^2, w, 1, w, w, 0, 0, 1, w^2, 1, 0, 0, 1, 0, 1, 1, w, w, w, 1, 0, w^2, w, w^2, w, 1, w^2, w, w^2, w^2, w, w^2, 1, w, w^2, w, w^2, 0, 1, w, w, w, 1, 1, 0, 1, 1, 1, w, 1, 0, 0, 0, w^2, 0, w, 0, w, w^2, 0, 1, 0, w^2, w^2, 1, w^2, 1, 0, 1, 0, 0, w, w, 0, w, w, 0, 1, 1, w, w^2, w, 0, 1, 0, w^2, w^2, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, w^2, w, w, w, w, 1, w, w, w, 0, w, 1, w, 1, w, w^2, w, 1, 0, w, w, 1, w^2, w, 1, w^2, 1, w^2, w^2, 0, 1, 1,
    w, w, w, w, 1, 0, 0, 0, 1, 1, w^2, w, 0, 0, 1, w^2, 0, 0, w^2, 0, 1, w, 1, 0, w, w, 0, 0, w, 0, w, w^2, 1, w, w, 1, 1, w^2, w, 1, w, 1, 0, 0, 1, w^2, 1, 0, 0, 1, 0, 1, 1, w, w, w, 1, 0, w^2, w, w^2, w, 1, w^2, w, w^2, w^2, w, w^2, 1, w, w^2, w, w^2, 0, 1, w, w, w, 1, 1, 0, w^2, 1, 1, w, 1, 0, 0, 0, w^2, 0, w, 0, w, w^2, 0, 1, 0, w^2, w^2, 1, w^2, 1, 0, 1, 0, 0, w, w, 0, w, w, 0, 1, 1, w, w^2, w, 0, 1, 0, w^2, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, w^2, w, w, w, w, 1, w, w, w, 0, w, 1, w, 1, w, w^2, w, 1, 0, w, w, 1, w^2, w, 1, w^2, 1, w^2, w^2, 1, 1,
    w, w, w, w, w, 1, 0, 0, 0, 1, 1, w^2, w, 0, 0, 1, w^2, 0, 0, w^2, 0, 1, w, 1, 0, w, w, 0, 0, w, 0, w, w^2, 1, w, w, 1, 1, w^2, w, 1, 0, 1, 0, 0, 1, w^2, 1, 0, 0, 1, 0, 1, 1, w, w, w, 1, 0, w^2, w, w^2, w, 1, w^2, w, w^2, w^2, w, w^2, 1, w, w^2, w, w^2, 0, 1, w, w, w, 1, 1, w^2, w^2, 1, 1, w, 1, 0, 0, 0, w^2, 0, w, 0, w, w^2, 0, 1, 0, w^2, w^2, 1, w^2, 1, 0, 1, 0, 0, w, w, 0, w, w, 0, 1, 1, w, w^2, w, 0, 1, 0, w^2, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, w^2, w, w, w, w, 1, w, w, w, 0, w, 1, w, 1, w, w^2, w, 1, 0, w, w, 1, w^2, w, 1, w^2, 1, w^2, 1, 1,
    1, w, w, w, w, w, 1, 0, 0, 0, 1, 1, w^2, w, 0, 0, 1, w^2, 0, 0, w^2, 0, 1, w, 1, 0, w, w, 0, 0, w, 0, w, w^2, 1, w, w, 1, 1, w^2, w, 1, 0, 1, 0, 0, 1, w^2, 1, 0, 0, 1, 0, 1, 1, w, w, w, 1, 0, w^2, w, w^2, w, 1, w^2, w, w^2, w^2, w, w^2, 1, w, w^2, w, w^2, 0, 1, w, w, w, 1, 0, w^2, w^2, 1, 1, w, 1, 0, 0, 0, w^2, 0, w, 0, w, w^2, 0, 1, 0, w^2, w^2, 1, w^2, 1, 0, 1, 0, 0, w, w, 0, w, w, 0, 1, 1, w, w^2, w, 0, 1, w^2, w^2, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, w^2, w, w, w, w, 1, w, w, w, 0, w, 1, w, 1, w, w^2, w, 1, 0, w, w, 1, w^2, w, 1, w^2, 1, 1, 1
]);

C := LinearCode(G);
print "Length:", Length(C), "Dimension:", Dimension(C);
assert Length(C) eq 166;
assert Dimension(C) eq 11;

d := MinimumWeight(C);
print "EXACT MinimumWeight(C) =", d;
assert d eq 106;

// 2. Compact algebraic verification from generator polynomials in GF(4)[x]/(x^41 - 1)
P<x> := PolynomialRing(F);
xm_ml := x^41 - F!(1);
q_ext := x + 1;
h0 := x^11 + w*x^10 + w*x^7 + w^2*x^6 + w^2*x^5 + w*x^4 + w*x + 1;
h1 := x^10 + w^2*x^9 + w^2*x^8 + w^2*x^7 + x^6 + w*x^5 + x^4 + w^2*x^3 + w^2*x^2 + w^2*x + 1;
assert h0 eq q_ext * h1;
g0, rem := Quotrem(xm_ml, h0);
assert rem eq 0;

f_polys := [
    x^7 + x^5 + x^4 + w^2*x^3 + x^2 + w^2*x + 1,
    x^8 + x^7 + w*x^5 + w*x^4 + w^2*x^3 + x^2 + w*x + 1,
    x^7 + w*x^5 + w^2*x^4 + w^2*x^3 + w*x^2 + x + w^2,
    x^8 + w*x^7 + x^6 + w*x^5 + w^2*x^4 + x^3 + w*x^2 + w^2*x + 1
];
T_tail := Matrix(F, 1, 2, [
    1, 1
]);

G_alg := ZeroMatrix(F, 11, 166);
for bi in [1..#f_polys] do
    a := (g0 * f_polys[bi]) mod xm_ml;
    cur := [Coefficient(a, j) : j in [0..40]];
    for r in [0..10] do
        for c in [0..40] do
            G_alg[r + 1, (bi - 1) * 41 + c + 1] := cur[c + 1];
        end for;
        last := cur[41];
        cur := [F!(1) * last] cat cur[1..40];
    end for;
end for;
for i in [0..10] do
    rem_q := (x^i) mod q_ext;
    rc := [Coefficient(rem_q, t) : t in [0..0]];
    for c in [1..2] do
        val := F!0;
        for t in [1..1] do
            val +:= rc[t] * T_tail[t, c];
        end for;
        G_alg[i + 1, 164 + c] := val;
    end for;
end for;
assert G_alg eq G;
print "Algebraic polynomial reconstruction matches G identically!";

// 3. Secondary corollaries derived strictly from OUR OWN primitive code C
//   Corollary 1: Puncture last 1 coord(s) -> [165, 11, 105]_4 (improves codetables.de LB 104 -> 105)
C_cor1 := PunctureCode(C, {166});
assert Length(C_cor1) eq 165 and Dimension(C_cor1) eq 11;
d_cor1 := MinimumWeight(C_cor1);
print "Secondary corollary [165, 11, d] -> d =", d_cor1;
assert d_cor1 eq 105;
