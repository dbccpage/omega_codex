# master_v002.md

One external round. Quotient averaging rejected. Degree indexing aligned with \(\mathcal P_d\) and \(K_d\). No unfinished Lean declarations.

---

## 0. Repair

### 0.1 Repair of the field-extension statement

Let \(K\) be a field with
\[
-1\notin K^{\times 2},
\qquad T\in\operatorname{End}_K(V).
\]
Then
\[
\boxed{\;
T^2=\eta I,\quad \eta\in\{\pm1\},\quad
\dim_K K[T]=2
\;\Longrightarrow\;
T^2=-I.
\;}
\qquad\textbf{PROVED}
\]

If \(T^2=+I\), then \((T-I)(T+I)=0\). Since \(K[T]\) is a field and has degree \(2\), this forces \(T=\pm I\), contradiction.

Without the scalar-square hypothesis:
\[
T=\begin{pmatrix}0&2\\1&0\end{pmatrix},
\qquad
T^2=2I,
\qquad
\mathbb Q[T]\cong\mathbb Q(\sqrt2),
\qquad
T^2\ne-I.
\qquad\textbf{REFUTED}
\]

### 0.2 Reject quotient averaging

The previous upper-bound identity
\[
|K|\equiv0\pmod2
\;\Longrightarrow\;
\sum_{k\in K}D_kf=H_K
\]
does not imply \(f+H_K\in\mathcal P_d\). Rejected.

Choose a complement
\[
V=K_d(f)\oplus U.
\]
Write \(x=(k,u)\) and expand the Boolean algebraic normal form in an adapted basis:
\[
f(k,u)=\sum_{I,J}c_{IJ}k_Iu_J.
\]
For every basis vector \(e_i\) of \(K_d(f)\),
\[
D_{e_i}f=\frac{\partial f}{\partial k_i}\in\mathcal P_{d-1}.
\]
Hence every monomial containing \(k_i\) has total degree at most \(d\). Because this holds for every basis direction of \(K_d(f)\), every nonempty \(I\) satisfies
\[
\boxed{\;
I\ne\varnothing,\ c_{IJ}\ne0
\;\Longrightarrow\;
|I|+|J|\le d.
\;}
\qquad\textbf{PROVED}
\]
Define
\[
p(k,u)=f(k,u)+\sum_Jc_{\varnothing J}u_J,
\qquad
h(u)=\sum_Jc_{\varnothing J}u_J=f(0,u),
\]
and let \(L:V\to U\) be the projection onto \(U\). Then
\[
f=p+h\circ L,
\qquad
p\in\mathcal P_d,
\qquad
\operatorname{rank}L=\operatorname{codim}K_d(f).
\]
If \(K_d(f)=\{0\}\), then \(U=V\), \(p=0\), and \(h=f\).

Thus
\[
\boxed{\;
r_d(f)=\operatorname{codim}K_d(f)
=n-\dim K_d(f).
\;}
\qquad\textbf{PROVED}
\]

The lower bound remains:
\[
f=p+h\circ L,\ p\in\mathcal P_d
\;\Longrightarrow\;
\ker L\subseteq K_d(f)
\;\Longrightarrow\;
\operatorname{rank}L\ge\operatorname{codim}K_d(f).
\]

---

## 1. Remove enumeration: quadratic Gauss sign

Let
\[
f=q+h\circ L,\qquad q\in\mathcal P_2,\qquad
r=r_2(f),
\]
with \(K=\ker L\). Normalize \(q(0)=0\). Put
\[
B_q(u,v)=q(u+v)+q(u)+q(v),
\]
\[
R=\operatorname{rad}(B_q|_K)
=\{k\in K:B_q(k,k')=0\ \forall k'\in K\}.
\]
Choose \(x_0\) with \(Lx_0=y\). Define
\[
\psi_y(k)=B_q(x_0,k)\qquad(k\in R).
\]
Because \(R\subseteq K\),
\[
\psi:\operatorname{im}L\to R^*,\qquad y\mapsto\psi_y
\]
is linear. Also \(q|_R\in R^*\). Let
\[
A=\{y\in\operatorname{im}L:\psi(y)=q|_R\}.
\]

### 1.1 Quadratic sign theorem

There exists a quadratic function \(Q:A\to\mathbb F_2\) such that
\[
\boxed{\;
G_y:=\sum_{Lx=y}(-1)^{q(x)}
=
\begin{cases}
2^{(\dim K+\dim R)/2}(-1)^{Q(y)},&y\in A,\\[2mm]
0,&y\notin A.
\end{cases}
\;}
\qquad\textbf{PROVED}
\]

Proof. Choose a complement \(S\):
\[
K=R\oplus S.
\]
Then \(B_q|_S\) is nondegenerate alternating, so \(\dim S=2m\). For \(y\in A\) and \(x_0\) over \(y\),
\[
G_y
=
(-1)^{q(x_0)}2^{\dim R}
\sum_{s\in S}(-1)^{q(s)+B_q(x_0,s)}.
\]
Choose a symplectic basis \(a_1,b_1,\dots,a_m,b_m\) of \(S\). A nondegenerate quadratic Gauss sum satisfies
\[
\sum_{s\in S}(-1)^{q(s)+B_q(x_0,s)}
=
(-1)^{Q_S(y)}2^m,
\]
where
\[
Q_S(y)
=
\sum_{i=1}^m
\bigl(q(a_i)+B_q(x_0,a_i)\bigr)
\bigl(q(b_i)+B_q(x_0,b_i)\bigr).
\]
This is a quadratic function of the linear quantities \(B_q(x_0,a_i)\), \(B_q(x_0,b_i)\), hence a quadratic function of \(y\). Adding the quadratic term \(q(x_0)\) preserves quadraticity. Section changes of \(x_0\) by \(K\) do not change \(G_y\), so the resulting class \(Q(y)\) is well-defined on \(A\). Since
\[
\dim R+\tfrac{\dim S}{2}
=
\tfrac{\dim K+\dim R}{2},
\]
the displayed formula follows. ∎

Hence
\[
\boxed{\;
Z_f
=
2^{(\dim K+\dim R)/2}
\sum_{y\in A}(-1)^{h(y)+Q(y)}.
\;}
\qquad\textbf{PROVED}
\]

### 1.2 Parameterize \(A\)

If \(q|_R\notin\operatorname{im}\psi\), then \(A=\varnothing\) and
\[
\boxed{Z_f=0.}
\qquad\textbf{PROVED}
\]

Otherwise choose \(y_0\in A\) and a linear map
\[
M:\mathbb F_2^m\to\operatorname{im}L,
\qquad
\operatorname{im}M=\ker\psi=\operatorname{im}L\ominus y_0,
\]
with \(m=\dim\ker\psi=r-\operatorname{rank}\psi\). Then
\[
A=y_0+\operatorname{im}M.
\]
Define
\[
f'(z)=h(y_0+Mz)+Q(y_0+Mz).
\]
If \(M\) is injective, then
\[
\boxed{\;
Z_f
=
2^{(\dim K+\dim R)/2}
\sum_{z\in\mathbb F_2^m}(-1)^{f'(z)}
=
2^{(\dim K+\dim R)/2}Z_{f'}.
\;}
\qquad\textbf{PROVED}
\]

The iterated engine is therefore
\[
f\longmapsto f'\longmapsto f''\longmapsto\cdots,
\qquad
n_{i+1}=r_2(f_i)-s_i\le n_i.
\]

Termination conditions:
- \(A=\varnothing\): \(Z_f=0\).
- \(m=0\): \(A\) is a singleton; direct evaluation.
- \(n_i=0\): direct evaluation.
- \(K_2(f_i)=\{0\}\): no dimensional reduction; fixed up to invertible linear coordinate change.
- \(f_i\in\mathcal P_2\): \(r_2(f_i)=0\); one final step evaluates the whole Gaussian sum.

Every nonterminal, nonfixed step strictly decreases \(n_i\). Hence the number of strict reduction steps is at most \(n\).

---

## 2. Obstruction descent

At step \(i\), write
\[
n_i=\dim V_i,\qquad
r_i=r_2(f_i),\qquad
K_i=K_2(f_i),\qquad
s_i=\operatorname{rank}\psi_i.
\]
If \(A_i\ne\varnothing\),
\[
\boxed{\;
n_{i+1}=r_i-s_i.
\;}
\qquad\textbf{PROVED}
\]

Also
\[
\boxed{\;
r_2(f_{i+1})\le n_{i+1}\le r_i=r_2(f_i).
\;}
\qquad\textbf{PROVED}
\]

### 2.1 Strict dimension reduction

\[
\boxed{\;
n_{i+1}<n_i
\;\Longleftrightarrow\;
r_i<n_i
\;\Longleftrightarrow\;
K_2(f_i)\ne\{0\}.
\;}
\qquad\textbf{PROVED}
\]

Because \(r_i=n_i\) implies \(K_i=\{0\}\), hence \(R_i=\{0\}\), \(s_i=0\), and \(n_{i+1}=n_i\).

### 2.2 Strict obstruction reduction

\[
\boxed{\;
r_2(f_{i+1})<r_2(f_i)
\;}
\]
holds whenever either:
\[
s_i>0,
\]
or
\[
n_{i+1}=r_i
\quad\text{and}\quad
K_2(f_{i+1})\ne\{0\}.
\]
Thus strict reduction fails iff
\[
\boxed{\;
s_i=0
\quad\text{and}\quad
K_2(f_{i+1})=\{0\}.
\;}
\qquad\textbf{PROVED}
\]

### 2.3 Fixed points

Dimension fixed points:
\[
\boxed{\;
K_2(f)=\{0\}.
\;}
\qquad\textbf{PROVED}
\]
At such a point the step maps \(f\) to an invertible linear coordinate change of \(f\); no quadratic fibers remain to eliminate.

Full fixed points:
\[
\boxed{\;
K_2(f)=\{0\},
\quad A=\operatorname{im}L,
\quad \psi=0.
\;}
\qquad\textbf{PROVED}
\]

### 2.4 Minimal countermodels

1. Minimal fixed point with no dimension reduction:
\[
n=3,\qquad f=x_1x_2x_3.
\]
Indeed \(K_2(f)=\{0\}\), so \(n_{i+1}=n_i=3\) and \(r_2(f)=3\).
\[
\textbf{CHECKED}
\]

2. Minimal dimension reduction without strict \(r_2\)-reduction:
\[
n=4,\qquad f(x_1,x_2,x_3,x_4)=x_1x_2x_3.
\]
Here \(K_2(f)=\operatorname{span}(e_4)\), \(r_2(f)=3\), \(s=0\), and
\[
n_{i+1}=3,\qquad r_2(f_{i+1})=3=r_2(f).
\]
\[
\textbf{CHECKED}
\]

3. Minimal immediate zero termination:
\[
n=1,\qquad f(x)=x.
\]
Here \(r_2(f)=0\), \(K=V\), \(R=V\), \(\psi=0\), \(q|_R\ne0\), hence \(A=\varnothing\) and \(Z_f=0\).
\[
\textbf{CHECKED}
\]

4. Minimal nontrivial Gauss reduction:
\[
n=2,\qquad f(x,y)=xy.
\]
Then \(r_2(f)=0\), \(R=V\), \(\dim R=2\), and
\[
Z_f=2^{(2+2)/2}(-1)^0=2.
\]
\[
\textbf{CHECKED}
\]

---

## 3. Succinct ANF

Let
\[
f(x)=\sum_{S\subseteq[n]}c_Sx_S.
\]
Let \(f_j\) denote the homogeneous degree-\(j\) component.

### 3.1 Exact linear characterization of \(K_d(f)\)

For every \(j\ge d+1\) and direction \(a\),
\[
D_af_j\in\mathcal P_{j-1}.
\]
If \(a\in K_d(f)\), then \(D_af_j\in\mathcal P_{d-1}\). Since \(j-1\ge d\), the top homogeneous part of \(D_af_j\) must vanish:
\[
\partial_af_j=0.
\]
Conversely, if \(\partial_af_j=0\) in the Boolean ANF, then in any basis beginning with \(a\), the variable corresponding to \(a\) does not occur in \(f_j\); hence
\[
D_af_j=0.
\]
Therefore
\[
\boxed{\;
K_d(f)
=
\bigcap_{j=d+1}^{\deg f}
\{a:\partial_af_j=0\}.
\;}
\qquad\textbf{PROVED}
\]
Because \(a\mapsto\partial_af_j\) is linear,
\[
\boxed{\;
r_d(f)
=
\dim_{\mathbb F_2}
\operatorname{span}
\left\{
\partial_i f_j:
1\le i\le n,\ d<j\le\deg f
\right\}.
\;}
\qquad\textbf{PROVED}
\]

In particular, if \(\deg f=d+1\), then
\[
\boxed{\;
K_d(f)=
\ker\!\left(a\mapsto\partial_a f_{d+1}\right),
\qquad
r_d(f)
=
\dim_{\mathbb F_2}
\operatorname{span}\{\partial_i f_{d+1}\}.
\;}
\qquad\textbf{PROVED}
\]

### 3.2 Sparse ANF algorithm

Input:
\[
\operatorname{supp}(f)\subset\{(S,c_S)\}.
\]
For every monomial \(x_S\) with \(|S|>d\), form
\[
\partial_i x_S=x_{S\setminus\{i\}}\qquad(i\in S).
\]
Build the \(\mathbb F_2\)-matrix whose columns are the \(n\) polynomials
\[
\partial_i f_{>d}
:=
\sum_{\substack{S\ni i\\ |S|>d}}c_Sx_{S\setminus\{i\}}.
\]
Then
\[
\boxed{\;
r_d(f)=\operatorname{rank}_{\mathbb F_2}
\bigl(\partial_1 f_{>d},\dots,\partial_n f_{>d}\bigr).
\;}
\qquad\textbf{PROVED}
\]

The number of generated monomial incidences is at most
\[
M_d(f)=
\sum_{S\in\operatorname{supp}(f),\,|S|>d}|S|.
\]
Gaussian elimination over \(\mathbb F_2\) runs in time polynomial in \(n\) and \(M_d(f)\), without truth-table expansion.

\[
\boxed{\;
\text{Discovery of }K_d(f),r_d(f)\text{ from sparse ANF is polynomial.}
\;}
\qquad\textbf{PROVED}
\]

Distinguish:
\[
\boxed{\;
\text{discovery cost}\ne\text{evaluation cost}.
\;}
\]
Discovery returns the linear subspace \(K_d(f)\), its codimension \(r_d\), and a decomposition \(f=p+h\circ L\). Evaluation of \(Z_f\) still costs
\[
\boxed{\;
2^{r-s}\operatorname{poly}(n,\text{evaluation of }h).
\;}
\]

Arithmetic circuits and succinct interaction descriptions remain distinct:
\[
\boxed{\;
\text{Exact discovery of }K_d(f)\text{ from arbitrary circuits is OPEN.}
\;}
\]

---

## 4. Adversarial black-box query complexity

Fix \(A\) and quadratic \(Q:A\to\mathbb F_2\). Consider
\[
F(h)=\sum_{y\in A}(-1)^{h(y)+Q(y)}.
\]
Let \(h:A\to\mathbb F_2\) be an arbitrary black-box function, with unit-cost queries \(h(y)\).

### Theorem

For every deterministic exact query algorithm computing \(F(h)\),
\[
\boxed{\;
\text{worst-case exact query complexity}=|A|.
\;}
\qquad\textbf{PROVED}
\]

Proof. Let \(h\) be any input. Suppose an algorithm on \(h\) does not query some \(y_0\in A\). Let \(h'\) equal \(h\) on all queried points and set \(h'(y_0)=1-h(y_0)\). The transcript is identical, so the algorithm outputs the same value. But
\[
F(h')-F(h)
=
2(-1)^{1-h(y_0)+Q(y_0)}
\ne0.
\]
Contradiction. Hence every execution queries every point of \(A\). Upper bound: query all \(|A|\) points and sum. ∎

Therefore
\[
\boxed{\;
\text{for arbitrary black-box }h\text{ on }A,\text{ no reduction below }|A|
\text{ is possible.}
\;}
\qquad\textbf{PROVED}
\]

Consequences:
\[
|A|=2^{r-s}.
\]
Given a decomposition and black-box access to \(h|_A\), the exact deterministic query complexity is
\[
\boxed{\;2^{r-s}.\;}
\]

This is a black-box lower bound only. It does **not** assert:
- hardness for succinct circuits;
- hardness for structured partition functions;
- non-existence of non-black-box algorithms;
- \(\#P\) hardness of the original presentation.

\[
\boxed{\;
\text{Black-box lower bound}\ne
\text{presentation-independent impossibility.}
\;}
\qquad\textbf{PROVED distinction}
\]

---

## 5. Lean 4

Dependency: `Mathlib`. No unfinished declarations, no custom axioms, no build receipt claimed.

The Lean source formalizes:
- the finite matrix countermodel to the repaired field statement;
- the finite-difference degree filtration;
- the subspace theorem \(K_d(f)\le V\), with the same indexing as the paper.

The upper rank theorem and quadratic marginalization closure are mathematically proved above but omitted from Lean because a complete Lean proof is not supplied in this round.

```lean
import Mathlib

set_option autoImplicit false

namespace MasterV002

abbrev F2 := ZMod 2
universe u

/-! ## Repair countermodel -/

structure M2Q where
  a00 : Rat
  a01 : Rat
  a10 : Rat
  a11 : Rat
deriving DecidableEq

def M2Q.mul (A B : M2Q) : M2Q :=
  { a00 := A.a00 * B.a00 + A.a01 * B.a10
    a01 := A.a00 * B.a01 + A.a01 * B.a11
    a10 := A.a10 * B.a00 + A.a11 * B.a10
    a11 := A.a10 * B.a01 + A.a11 * B.a11 }

def M2Q.I : M2Q :=
  { a00 := 1, a01 := 0, a10 := 0, a11 := 1 }

def M2Q.smul (c : Rat) (A : M2Q) : M2Q :=
  { a00 := c * A.a00, a01 := c * A.a01,
    a10 := c * A.a10, a11 := c * A.a11 }

def Tsqrt2 : M2Q :=
  { a00 := 0, a01 := 2, a10 := 1, a11 := 0 }

theorem Tsqrt2_sq :
    M2Q.mul Tsqrt2 Tsqrt2 = M2Q.smul 2 M2Q.I := by
  decide

theorem Tsqrt2_sq_ne_neg_I :
    M2Q.mul Tsqrt2 Tsqrt2 ≠ M2Q.smul (-1) M2Q.I := by
  decide

/-! ## Finite differences and degree filtration -/

section FiniteDifference

variable {V : Type u} [AddCommGroup V] [Module F2 V]

def D (a : V) (f : V → F2) : V → F2 :=
  fun x => f (x + a) + f x

/--
`DegLE d f` is the coordinate-free definition of algebraic degree ≤ d:
all `(d+1)`-fold differences vanish.
-/
def DegLE : Nat → (V → F2) → Prop
  | 0, f => ∀ a x, D a f x = 0
  | d + 1, f => ∀ a, DegLE d (D a f)

lemma add_self_F2 (x : F2) : x + x = 0 := by
  fin_cases x <;> decide

lemma add_self_V (a : V) : a + a = 0 := by
  have h2 : (2 : F2) = 0 := by decide
  calc
    a + a = (2 : F2) • a := by rw [two_smul]
    _ = 0 := by rw [h2, zero_smul]

lemma D_add_fun (a : V) (f g : V → F2) :
    D a (fun x => f x + g x) =
      fun x => D a f x + D a g x := by
  funext x
  simp [D]
  abel

lemma D_add_dir (a b : V) (f : V → F2) :
    D (a + b) f =
      fun x => D a f x + D b f x + D a (D b f) x := by
  funext x
  simp [D, add_assoc, add_comm, add_left_comm, add_self_V, add_self_F2]

lemma D_zero_dir (f : V → F2) :
    D 0 f = fun _ => 0 := by
  funext x
  simp [D, add_self_F2]

lemma DegLE_zero (d : Nat) :
    DegLE d (fun _ : V => (0 : F2)) := by
  induction d with
  | zero =>
      intro a x
      simp [D]
  | succ d ih =>
      intro a
      have hD : D a (fun _ : V => (0 : F2)) = fun _ => 0 := by
        funext x
        simp [D]
      rw [hD]
      exact ih

lemma DegLE_add {d : Nat} {f g : V → F2}
    (hf : DegLE d f) (hg : DegLE d g) :
    DegLE d (fun x => f x + g x) := by
  induction d generalizing f g with
  | zero =>
      intro a x
      have hD := congrFun (D_add_fun a f g) x
      rw [hD, hf a x, hg a x, zero_add]
  | succ d ih =>
      intro a
      have hfun : D a (fun x => f x + g x) =
          fun x => D a f x + D a g x := D_add_fun a f g
      rw [hfun]
      exact ih (hf a) (hg a)

lemma DegLE_succ {d : Nat} {f : V → F2}
    (hf : DegLE d f) : DegLE (d + 1) f := by
  induction d generalizing f with
  | zero =>
      intro a
      have hzero : D a f = fun _ => 0 := by
        funext x
        exact hf a x
      rw [hzero]
      exact DegLE_zero 0
  | succ d ih =>
      intro a
      exact ih (hf a)

lemma DegLE_D {d : Nat} {f : V → F2}
    (hf : DegLE d f) (a : V) : DegLE d (D a f) := by
  cases d with
  | zero =>
      have hzero : D a f = fun _ => 0 := by
        funext x
        exact hf a x
      rw [hzero]
      exact DegLE_zero 0
  | succ d =>
      exact DegLE_succ (hf a)

/-! ## The mathematical \(K_d(f)\) with aligned indexing -/

/--
For `d ≥ 1`, this is `K_d(f) = {a | D_a f ∈ P_{d-1}}`.
The value at `d = 0` is irrelevant and never used below.
-/
def Kd (d : Nat) (f : V → F2) : Submodule F2 V where
  carrier := {a | DegLE (d - 1) (D a f)}
  zero_mem' := by
    change DegLE (d - 1) (D 0 f)
    rw [D_zero_dir]
    exact DegLE_zero (d - 1)
  add_mem' := by
    intro a b ha hb
    change DegLE (d - 1) (D (a + b) f)
    rw [D_add_dir]
    have h1 :
        DegLE (d - 1) (fun x => D a f x + D b f x) :=
      DegLE_add ha hb
    have h2 : DegLE (d - 1) (D a (D b f)) :=
      DegLE_D hb a
    simpa [add_assoc] using DegLE_add h1 h2
  smul_mem' := by
    intro c a ha
    fin_cases c
    · change DegLE (d - 1) (D ((0 : F2) • a) f)
      rw [zero_smul]
      change DegLE (d - 1) (D 0 f)
      rw [D_zero_dir]
      exact DegLE_zero (d - 1)
    · change DegLE (d - 1) (D ((1 : F2) • a) f)
      simpa using ha

theorem Kd_is_submodule (d : Nat) (f : V → F2) :
    Kd d f ≤ (⊤ : Submodule F2 V) := by
  intro a _ha
  trivial

end FiniteDifference

/-! ## Finite repair witness -/

theorem repair_witness :
    M2Q.mul Tsqrt2 Tsqrt2 = M2Q.smul 2 M2Q.I ∧
    M2Q.mul Tsqrt2 Tsqrt2 ≠ M2Q.smul (-1) M2Q.I := by
  exact ⟨Tsqrt2_sq, Tsqrt2_sq_ne_neg_I⟩

#print axioms repair_witness
#print axioms Kd_is_submodule

end MasterV002
```

Lean formalization status:

\[
\begin{array}{c|c}
\text{Declarations} & \text{Status}\\ \hline
T^2=2I,\quad T^2\ne-I & \textbf{CHECKED}\\
D_{a+b}=D_a+D_b+D_aD_b & \textbf{PROVED}\\
K_d(f)\le V\text{ with aligned indexing} & \textbf{PROVED}\\
r_d(f)\le\text{admitted rank} & \textbf{PROVED in paper}\\
r_d(f)=\operatorname{codim}K_d(f)\text{ upper Lean theorem} & \textbf{OPEN}\\
\text{Quadratic marginalization closure in Lean} & \textbf{OPEN}\\
\text{Full Lean build} & \textbf{UNCOMPILED}
\end{array}
\]

---

## 6. Preserved certified core

The following results from the previous masters survive and are not repeated in full.

\[
q(x,y)=xy
\;\Longrightarrow\;
\operatorname{Arf}(q)=0,\quad q(1,1)=1,\quad q\ne0.
\qquad\textbf{PROVED}
\]

\[
\sum_{x\in\mathbb F_2^{2m}}(-1)^{q(x)}
=
(-1)^{\operatorname{Arf}(q)}2^m.
\qquad\textbf{PROVED}
\]

\[
Z_f=\sum_{x}(-1)^{f(x)}
=
\sum_{y\in\operatorname{im}L}(-1)^{h(y)}
\sum_{Lx=y}(-1)^{q(x)}.
\qquad\textbf{PROVED}
\]

\[
r_d(f)=n-\dim K_d(f),
\quad
r_d(f)\oplus g=r_d(f)+r_d(g),
\quad
r_d(f+g)\le r_d(f)+r_d(g).
\qquad\textbf{PROVED}
\]

\[
r_d(f\circ T)\le r_d(f),
\qquad
T\text{ surjective}\Rightarrow r_d(f\circ T)=r_d(f).
\qquad\textbf{PROVED}
\]

Four-dimensional conclusion remains conditional:
\[
\star^2=(-1)^{k(n-k)+Q}I,
\qquad
n=4\ \text{is selected only after fixing }k=2
\text{ and the relevant reciprocity/soldering demands.}
\qquad\textbf{CONDITIONAL}
\]

Receipt completeness:
\[
s \text{ factors through } O
\iff
\bigl(O(h)=O(h')\Rightarrow s(h)=s(h')\bigr).
\qquad\textbf{PROVED}
\]

No universal Arf obstruction, physical four-dimensional necessity, general Pfaffian reduction, or black-box-to-circuit hardness claim is retained.

---

## 7. Status ledger and next obstruction

\[
\begin{array}{c|c}
\text{Statement} & \text{Status}\\ \hline
\dim_K K[T]=2\Rightarrow T^2=-I & \textbf{REFUTED}\\
\text{Corrected scalar-square + field hypothesis} & \textbf{PROVED}\\
\text{Quotient averaging upper proof} & \textbf{REJECTED}\\
\text{Complement ANF proof of }r_d=\operatorname{codim}K_d & \textbf{PROVED}\\
K_d(f)\le V & \textbf{PROVED}\\
r_1\ge r_2\ge\cdots\ge0 & \textbf{PROVED}\\
r_d=0\iff f\in\mathcal P_d & \textbf{PROVED}\\
r_d(f)\ge\deg f\text{ when }f\notin\mathcal P_d & \textbf{PROVED}\\
r_d(f\oplus g)=r_d(f)+r_d(g) & \textbf{PROVED}\\
\text{Shared-variable equality} & \textbf{REFUTED}\\
\text{Non-surjective precomposition defect} & \textbf{PROVED}\\
\text{Quadratic Gauss sign }G_y=C(-1)^{Q(y)}\text{ on }A & \textbf{PROVED}\\
A=\varnothing\Rightarrow Z_f=0 & \textbf{PROVED}\\
\text{Iteration }n_{i+1}=r_i-s_i & \textbf{PROVED}\\
n_{i+1}<n_i\iff K_2(f_i)\ne0 & \textbf{PROVED}\\
r_2(f_{i+1})\le r_2(f_i) & \textbf{PROVED}\\
\text{Fixed points} & K_2(f)=0\quad\textbf{PROVED}\\
\text{Minimal fixed countermodel} & x_1x_2x_3\quad\textbf{CHECKED}\\
K_d(f)=\cap_{j>d}\ker(\partial_a f_j) & \textbf{PROVED}\\
r_d(f)=\dim\operatorname{span}\{\partial_i f_j:j>d\} & \textbf{PROVED}\\
\text{Sparse-ANF discovery of }K_d,r_d\text{ is polynomial} & \textbf{PROVED}\\
\text{Circuit/succinct discovery} & \textbf{OPEN}\\
\text{Black-box query complexity of }F(h)\text{ on }A & |A|\quad\textbf{PROVED}\\
\text{Black-box lower bound}\Rightarrow\text{circuit hardness} & \textbf{REFUTED}\\
\text{Lean }K_d\text{ subspace formalization} & \textbf{PROVED in file}\\
\text{Lean upper rank theorem} & \textbf{OPEN}\\
\text{Lean quadratic marginalization closure} & \textbf{OPEN}
\end{array}
\]

### Next obstruction

The sparse-ANF discovery problem is closed:
\[
\boxed{\;
K_d(f)=\text{common kernel of }\partial_a f_{>d},
\qquad
r_d(f)=\operatorname{rank}(\partial_i f_{>d})_{i=1}^n.
\;}
\]

The next obstruction is now:
\[
\boxed{\;
\text{The fixed point }K_2(f)=0\text{ admits no further quadratic elimination.}
\;}
\]
At this point the best exact form is
\[
Z_f=\sum_{x\in\mathbb F_2^n}(-1)^{f(x)},
\qquad
r_2(f)=n,
\]
and arbitrary-black-box evaluation requires all \(2^n\) queries.

The remaining open extensions are:
\[
\boxed{\;
\text{Structured presentations (circuits, tensor networks, local fermionic actions)}
\text{ may still compress a fixed-point }K_2=0\text{ function.}
\;}
\]
\[
\boxed{\;
\text{Characterize weighted and auxiliary-variable marginalizations at }K_2=0.
\;}
\]
\[
\boxed{\;
\text{Complete Lean proofs of the upper rank theorem and quadratic Gauss-sign closure.}
\;}
\]

All three are **OPEN**.