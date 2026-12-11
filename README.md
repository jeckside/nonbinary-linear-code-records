# New Non-Binary Linear Codes via Joint Nested Quasi-Twisted Orbit Optimization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25084522.svg)](https://doi.org/10.5281/zenodo.25084522)
[![Field](https://img.shields.io/badge/Fields-GF(3)%20%7C%20GF(4)-blue)]()
[![Records](https://img.shields.io/badge/codetables.de%20Improvements-19%20(5%20Primitive%20%2B%2014%20Corollaries)-brightgreen)]()
[![Verification](https://img.shields.io/badge/Verification-100%25%20Exhaustive%20Exact-success)]()

**Author:** Eugene Volokitin (`volokitineugene@gmail.com`)  
**Affiliation:** Saint Petersburg State University of Aerospace Instrumentation (SUAI), Saint Petersburg, Russia  
**DOI (Zenodo Preprint):** [`10.5281/zenodo.25084522`](https://doi.org/10.5281/zenodo.25084522) ([Zenodo Record](https://zenodo.org/records/25084522))  
**Preprint:** [`paper/paper.pdf`](paper/paper.pdf) ([LaTeX source](paper/paper.tex), [arXiv tarball](paper/arxiv_submission.tar.gz))

---

## Summary of World-Record Linear Codes

We construct **5 new primitive best-known linear codes** over $\mathbb{F}_4$ and $\mathbb{F}_3$ using **Joint Nested Quasi-Twisted (NQT) Orbit Optimization** (solving the subcode $C_1$ and supercode $C_0$ jointly inside a single exact per-orbit weight matrix with clean full-factor-period splits and Breakout Tabu Search + full-pool 1-swap finisher).

None of these five primary codes is obtained by puncturing, shortening, extending, or combining any pre-existing code from `codetables.de` or prior literature. Together with **14 verified secondary corollaries** derived strictly from our own five primitive codes, these constructions improve **19 live entries of Markus Grassl's [`codetables.de`](https://www.codetables.de/)** (verified December 11, 2026), including **$+2$ minimum-distance jumps** at $[221, 13, 127]_3$ and $[220, 13, 126]_3$.

### Primary Primitive World-Record Codes

| # | Field | New Primitive Code $[n, k, d]_q$ | `codetables.de` Old $d_{\mathrm{LB}}$ | $\Delta d$ | $d_{\mathrm{UB}}$ | Structure $(m, p, r)$ | Subcode $C_1$ | Exact $A_d^{\mathrm{proj}}$ / $A_d^{\mathrm{full}}$ | Magma Script |
|---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---|
| 1 | $\mathbb{F}_4$ | **`[166, 11, 106]_4`** | 105 | **+1** | 115 | $(41, 4, 2)$ | $[164, 10, 108]_4$ | `615` / `1,845` | [`RECORD_GF4_166_11_106.m`](codes/RECORD_GF4_166_11_106.m) |
| 2 | $\mathbb{F}_3$ | **`[221, 13, 127]_3`** | 125 | **+2** | 137 | $(73, 3, 2)$ | $[219, 12, 127]_3$ | `1,241` / `2,482` | [`RECORD_GF3_221_13_127.m`](codes/RECORD_GF3_221_13_127.m) |
| 3 | $\mathbb{F}_3$ | **`[211, 13, 120]_3`** | 119 | **+1** | 130 | $(35, 6, 1)$ | $[210, 12, 120]_3$ | `2,065` / `4,130` | [`RECORD_GF3_211_13_120.m`](codes/RECORD_GF3_211_13_120.m) |
| 4 | $\mathbb{F}_3$ | **`[177, 13, 99]_3`**  | 98  | **+1** | 108 | $(35, 5, 2)$ | $[175, 12, 99]_3$  | `1,680` / `3,360` | [`RECORD_GF3_177_13_99.m`](codes/RECORD_GF3_177_13_99.m) |
| 5 | $\mathbb{F}_3$ | **`[143, 13, 78]_3`**  | 77  | **+1** | 86  | $(35, 4, 3)$ | $[140, 12, 78]_3$  | `2,520` / `5,040` | [`RECORD_GF3_143_13_78.m`](codes/RECORD_GF3_143_13_78.m) |

### 14 Secondary Corollaries (Derived Strictly from Our Own 5 Primitive Codes)

| Field | Parent Code | Operation | Secondary Code | Old $d_{\mathrm{LB}}$ | $\Delta d$ | $d_{\mathrm{UB}}$ | Exact $A_d^{\mathrm{proj}}$ |
|:---:|:---:|:---|:---:|:---:|:---:|:---:|:---:|
| $\mathbb{F}_4$ | `[166, 11, 106]_4` | Puncture last 1 | `[165, 11, 105]_4` | 104 | **+1** | 114 | `615` |
| $\mathbb{F}_3$ | `[221, 13, 127]_3` | Puncture last 1 | `[220, 13, 126]_3` | 124 | **+2** | 136 | `584` |
| $\mathbb{F}_3$ | `[221, 13, 127]_3` | Puncture last 2 | `[219, 13, 125]_3` | 124 | **+1** | 135 | `584` |
| $\mathbb{F}_3$ | `[221, 13, 127]_3` | Puncture last 3 | `[218, 13, 124]_3` | 123 | **+1** | 135 | `336` |
| $\mathbb{F}_3$ | `[221, 13, 127]_3` | Puncture last 4 | `[217, 13, 123]_3` | 122 | **+1** | 134 | `194` |
| $\mathbb{F}_3$ | `[221, 13, 127]_3` | Zero-extend +1  | `[222, 13, 127]_3` | 126 | **+1** | 137 | `1,241` |
| $\mathbb{F}_3$ | `[221, 13, 127]_3` | Zero-extend +2  | `[223, 13, 127]_3` | 126 | **+1** | 138 | `1,241` |
| $\mathbb{F}_3$ | `[211, 13, 120]_3` | Puncture last 1 | `[210, 13, 119]_3` | 118 | **+1** | 129 | `1,260` |
| $\mathbb{F}_3$ | `[211, 13, 120]_3` | Puncture last 2 | `[209, 13, 118]_3` | 117 | **+1** | 129 | `693` |
| $\mathbb{F}_3$ | `[177, 13, 99]_3`  | Puncture last 1 | `[176, 13, 98]_3`  | 97  | **+1** | 107 | `735` |
| $\mathbb{F}_3$ | `[177, 13, 99]_3`  | Puncture last 2 | `[175, 13, 97]_3`  | 96  | **+1** | 106 | `735` |
| $\mathbb{F}_3$ | `[177, 13, 99]_3`  | Zero-extend +1  | `[178, 13, 99]_3`  | 98  | **+1** | 108 | `1,680` |
| $\mathbb{F}_3$ | `[143, 13, 78]_3`  | Puncture last 1 | `[142, 13, 77]_3`  | 76  | **+1** | 85  | `595` |
| $\mathbb{F}_3$ | `[143, 13, 78]_3`  | Puncture last 2 | `[141, 13, 76]_3`  | 75  | **+1** | 84  | `595` |

---

## Independent Verification (Zero Dependencies)

### 1. Pure-Python Exhaustive Verifier (Checks ALL Projective Codewords)
Requires only Python 3 (no external libraries):
```bash
python verify_code_independent.py codes/RECORD_GF4_166_11_106.json --method exhaustive --claimed-d 106
python verify_code_independent.py codes/RECORD_GF3_221_13_127.json --method exhaustive --claimed-d 127
python verify_code_independent.py codes/RECORD_GF3_211_13_120.json --method exhaustive --claimed-d 120
python verify_code_independent.py codes/RECORD_GF3_177_13_99.json  --method exhaustive --claimed-d 99
python verify_code_independent.py codes/RECORD_GF3_143_13_78.json  --method exhaustive --claimed-d 78
```

### 2. Magma Verification (Checks `MinimumWeight`, Algebraic Reconstruction & All Corollaries)
```bash
magma codes/RECORD_GF4_166_11_106.m
magma codes/RECORD_GF3_221_13_127.m
magma codes/RECORD_GF3_211_13_120.m
magma codes/RECORD_GF3_177_13_99.m
magma codes/RECORD_GF3_143_13_78.m
```

### 3. SageMath Verification
```bash
sage codes/RECORD_GF3_221_13_127.sage
```

All SHA-256 digests and verbatim Rust + Python exhaustive logs are archived in [`codes/SHA256SUMS.txt`](codes/SHA256SUMS.txt) and [`codes/verification_logs.txt`](codes/verification_logs.txt).

---

## Citation

```bibtex
@misc{volokitin2026nqt,
  author       = {Volokitin, Eugene},
  title        = {New Non-Binary Linear Codes via Joint Nested Quasi-Twisted Orbit Optimization},
  month        = dec,
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1.0.1},
  doi          = {10.5281/zenodo.25084522},
  url          = {https://doi.org/10.5281/zenodo.25084522}
}
```
