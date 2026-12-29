
> **Editorial audit (2026-12-20).** The scalar-square theorem requires the explicit hypothesis that K[T] is a field (or an integral domain). Dimension two alone is insufficient: diag(1,-1) over Q is a counterexample. All embedded Lean snippets are uncompiled unless a separate execution receipt is supplied. PROVED in prose does not mean Lean-verified.

# master_v002.md

One external round. Quotient averaging rejected. Degree indexing aligned with \(\mathcal P_d\) and \(K_d\). Embedded Lean is not independently compiled.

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
K[T]\text{ is a field},\quad T^2=\eta I,\quad \eta\in\{\pm1\},\quad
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
Choose a linear section \(x_0(y)\) with \(Lx_0(y)=y\). Define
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
\operatorname{im}M=\ker\psi,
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
Then \(r_2(f)=0\), \(K=V\), \(R=0\), \(\dim R=0\), and
\[
Z_f=2^{(2+0)/2}(-1)^0=2.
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

### 3.1 Sparse ANF discovery — corrected boundary

For degree at most d+1, the degree-d component of D_a f is the contraction of the top homogeneous ANF by a. Its vanishing is equivalent to membership in K_d. Thus the rank of the matrix of partial derivatives of f_{d+1} computes r_d in polynomial time in the sparse input size in this restricted case.

For arbitrary degree the simultaneous homogeneous derivative test is REFUTED in both directions. Set d=2, a=(1,1,1,0,0), f=(x1*x2+x1*x3+x2*x3)*x4*x5. All directional formal partials vanish but D_a f=x4*x5. Conversely g=f+(x1+x2+x3)*x4*x5 has D_a g=0 but its degree-three directional partial is x4*x5. The top-degree contraction remains a necessary condition.

### 3.2 Exact descending kernel algorithm (PROVED)

For d>=1, m=deg f, start H=V. For j=m-1 down to d, maintain deg(D_a f)<=j for all a in H. The map a -> [D_a f]_j is linear on H: the cross term D_a D_b f has degree <=j-1. Evaluate on a basis of H and replace H by its kernel. At termination H=K_d(f). For m<=d the loop is empty.

Exact coefficient formula:
\[
[x_T]D_af=\sum_{S\supsetneq T}c_S\prod_{i\in S\setminus T}a_i.
\]
Vanishing for all |T|>=d is equivalent to membership. Expanding sparse monomials costs at most 2^m terms each, so bounded-degree sparse discovery is polynomial; unrestricted sparse-input polynomial complexity remains OPEN. No general lower bound follows from the counterexamples.

Lean indexing: Kd d uses Nat subtraction and is intended only for d>=1; Kd 0 is not the mathematical zero-degree kernel. The Submodule construction, not its tautological inclusion in top, is the closure witness. The matrix square witness alone does not formalize dimension two; independence of I,T follows from diagonal and lower-left entries respectively.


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
K_d(f)=\cap_{j>d}\ker(\partial_a f_j) & \textbf{REFUTED as stated}\\
r_d(f)=\dim\operatorname{span}\{\partial_i f_j:j>d\} & \textbf{REFUTED as stated}\\
\text{Sparse-ANF discovery of }K_d,r_d\text{ is polynomial} & \textbf{REFUTED as stated}\\
\text{Circuit/succinct discovery} & \textbf{OPEN}\\
\text{Black-box query complexity of }F(h)\text{ on }A & |A|\quad\textbf{PROVED}\\
\text{Black-box lower bound}\Rightarrow\text{circuit hardness} & \textbf{REFUTED}\\
\text{Lean }K_d\text{ subspace formalization} & \textbf{UNCOMPILED}\\
\text{Lean upper rank theorem} & \textbf{OPEN}\\
\text{Lean quadratic marginalization closure} & \textbf{OPEN}
\end{array}
\]

### Next obstruction

General sparse-ANF discovery remains OPEN; the degree-(d+1) case is established above.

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

---

## 8. Receipt integration: finite descent, parity and positivity

Source: [Nemotron integration receipt](../nemotron_ultra_op35_op10_receipt.md), OP-08, quantum branch R-1, and FOC-035 B9–B13. Historical execution reports are not fresh build receipts.

### 8.1 Exact two-coverage: close R-1

Let \(G=(C,E)\) be the finite multigraph of contexts: each variable is an edge incident to exactly two distinct contexts. Over \(\mathbb F_2\), let \(D\) be its unsigned vertex-edge incidence matrix. Demands \(t\in\mathbb F_2^C\).

\[
\boxed{Dx=t\text{ solvable}\iff
\forall H\in\pi_0(G),\ \sum_{c\in H}t_c=0.}
\qquad\textbf{PROVED}
\]

Necessity: each edge contributes twice within its component. Sufficiency: choose a spanning tree in each component, set non-tree edges to zero, and eliminate leaves by assigning the unique parent edge the current leaf demand and adding that demand to the parent. The final root demand is the component sum, hence zero.

\[
\operatorname{rank}D=|C|-|\pi_0(G)|,\qquad
\dim\ker D=|E|-|C|+|\pi_0(G)|.
\]

Thus the square and Cabello parity exclusions are instances of a single incidence obstruction. Global evenness alone is insufficient for disconnected graphs: two disjoint single-edge components, with one odd vertex demand in each, have even total demand but no solution. No assertion of general hypergraph sufficiency follows.

### 8.2 Positivity is a separate obstruction

For deterministic CHSH assignments \(a_0,a_1,b_0,b_1\in\{\pm1\}\), put
\[
s=a_0(b_0+b_1)+a_1(b_0-b_1)\in\{-2,2\}.
\]
For signed normalized weights \(q\), \(N=\sum_{q<0}|q|\),
\[
|S|=|\sum q s|\le2\sum|q|=2+4N.
\]
PR witness \(q=(1+s)/16\): eight weights \(3/16\), eight weights \(-1/16\), uniform single-site marginals, correlators \((1,1,1,-1)\). Hence \(S=4,\ N_{\min}=1/2\). The lower bound is attained here; no general equality for arbitrary empirical tables is asserted.

\[
\delta_0 e=0\ \not\Rightarrow\ e\in A\Delta,
\]
where \(A\Delta\) is the convex hull of deterministic marginal tables. Compatibility, parity feasibility and positivity must remain distinct tests.

### 8.3 Projection and transport controls

For a normalized origin shift \(u_i\), directed affine comparison \(F_{ij}(t)=a_jt/a_i+b_{ij}\) transforms by \(b'_{ij}=b_{ij}+a_j(u_j-u_i)\). Therefore normalized edge offsets \(w_{ij}=b_{ij}/a_j\) change by a coboundary, and cycle sums are invariant. No metric curvature follows from this identity alone.

For independent phase errors \(|d_i|\le\epsilon\),
\[
|d_1-2d_2+d_3|\le4\epsilon
\]
with equality at \((\epsilon,-\epsilon,\epsilon)\). For unequal positive spacings \(h_1,h_2\), the sharp divided-difference error is \(2\epsilon(1/h_1+1/h_2)\). These are unwrapped phase bounds.

### 8.4 Dependency boundary

\[
\text{witnessed distinction}\to\text{fiber obstruction}
\to
\begin{cases}
\text{incidence/parity repair}\\
\text{positive marginal feasibility}\\
\text{transport/cycle repair}
\end{cases}
\]
The common mechanism is demand preservation under projection, not an equivalence of the three residuals. Amplitude algebra, physical composition, metric soldering and coupled dynamics remain separate admissions or proof obligations.

Status: incidence theorem and displayed elementary identities proved in prose; no new Lean build performed. R-1 is closed for finite exact two-coverage, not arbitrary hypergraphs.


---

## 9. Dynamics and Hamilton–Jacobi (HJ-01–08, DYN-01–08)

Source: supplied 820-line Init-only DynamicsAndHamiltonJacobi module. Mathematical integration; source Lean not kernel checked.

### 9.1 Nullity, work and descent

\[
Z(D(x,x)),\quad \neg Z(D(x,y))\Rightarrow x\ne y.
\]
\[
D(x,z)=D(x,y)+D(y,z)\Rightarrow D(x,y)=D(o,y)-D(o,x).
\]
For residual \(r\in V^*\) and admitted variations \(W\subseteq V\),
\[
\forall w\in W:r(w)=0\iff r\in(\operatorname{span}W)^\perp.
\]
Thus full variation detects every residual; restricted variation need not. Witness \(r=(1,0),W=\{(0,v)\}\). Zero verdict loses signed residual \(+1,-1\).

### 9.2 Discrete action and relational clock

\[
A(q)=(q-a)^2+(b-q)^2,\quad R=2(2q-a-b),
\quad A(q+s)-A(q)=Rs+2s^2.
\]
Stationarity is not finite invariance. Integer stationary midpoint exists iff \(a+b\) is even.

For positive rational clock increments \(h,k\), mass \(m>0\), displacements \(u,v\),
\[
\boxed{\frac m2\left(\frac{u^2}{h}+\frac{v^2}{k}-\frac{(u+v)^2}{h+k}\right)
=\frac{m(ku-hv)^2}{2hk(h+k)}.}
\]
Zero defect iff equal rates. Endpoint report \((u+v,h+k)\) loses action: \(m=2,h=k=1,(u,v)=(1,1),(0,2)\) gives costs \(2,4\).

General finite chain \(h_i>0\):
\[
H=\sum h_i,\ U=\sum u_i,\quad
\sum_i\frac{u_i^2}{h_i}-\frac{U^2}{H}
=\sum_i h_i(u_i/h_i-U/H)^2
=\frac1H\sum_{i<j}\frac{(h_j u_i-h_i u_j)^2}{h_i h_j}.
\]
Both equalities follow by expansion. Exact endpoint descent on equal-rate histories; otherwise retain excess as receipt. This is a conditional quadratic action, not a derivation of mass or time from U0.

\[
\delta A=\sum_i(p_i^{in}-p_i^{out})\delta q_i+\text{boundary terms},
\quad z'=z+Bj,\quad \mathbf1^TB=0\Rightarrow\mathbf1^Tz'=\mathbf1^Tz.
\]

### 9.3 Bellman descent and HJ

For finite nonempty legal candidate sets, additive costs, and a state report preserving future legality and incremental costs,
\[
S_{k+1}(y)=\min_{x\to y}\{S_k(x)+K_k(x,y)\}.
\]
Unreachable states carry \(+\infty\). Proof: partition legal histories by predecessor; each attained prefix minimum can be extended by an attained legal edge minimum. A lower bound on extension cost alone does not imply attainment. Dead-end prefix cost 0 and extensible prefix cost 1 with the same report refute naive quotient minimization.

For \(m>0,\ t>h>0,\ d=x-x_0\),
\[
S(t,x)=md^2/(2t),\quad L(v)=mv^2/2,
\]
\[
S_t+S_x^2/(2m)=0,\qquad
S(t-h,x-hv)+hL(v)-S(t,x)=\frac{mh(tv-d)^2}{2t(t-h)}.
\]
Equality requires admissible \(v=d/t\); not automatic on integer velocity grids.
Crossing branches \(m(x\pm1)^2/(2t)\) coincide at \(x=0\) but have opposite slopes. At (t,x)=(1,0), the common value is m/2 and slopes are +m and -m. Their minimum is not differentiable there. Null verdicts for \(mv^2\) cannot determine positive mass. Any affine-in-velocity \(L=c(t,q)\cdot v+f(t,q)\) collapses the Legendre map.

### 9.4 Hamiltonian controls and separate complex lift

\[
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad
C_s=\frac{(1-s^2)I+2sJ}{1+s^2},\quad C_s^TC_s=I,\ C_s^TJC_s=J.
\]
Cleared numerator scales both norm squared and symplectic form by \((1+s^2)^2\); explicit Euler \(I+hJ\) scales both by \(1+h^2\).
Free shear \((q,p)\mapsto(q+tp,p)\) preserves symplectic form and \(p^2\), commutes with translations, preserves \(p\). Example, not a general Noether theorem.

For symmetric positive definite \(g\), \(J^2=-I\), \(g(Ju,v)=-g(u,Jv)\),
\[
h(u,v)=g(u,v)+i g(Ju,v),\quad h(v,u)=\overline{h(u,v)}.
\]
With \(i\) acting as \(J\), this convention is conjugate-linear in the first argument. Anisotropic \(g=\operatorname{diag}(2,1)\) fails skew compatibility for the displayed \(J\).
\[
\delta(A)=-i[H,A],\quad \delta(AB)=\delta(A)B+A\delta(B),\quad
H^\dagger=H\Rightarrow\delta(A^\dagger)=\delta(A)^\dagger.
\]
Associative complex star algebra assumed. Intensity-only report on \((3,\pm4)/5\) collides; first mixed intensity for normalized Hadamard is \(49/50\) versus \(1/50\). Classical nullity and HJ do not force the complex lift.

### 9.5 Lean admission audit

- cycle_balance_conserves_charge: explicitly bind z0', z1', z2' : Int under autoImplicit false.
- best_append: strengthen with an attained extension at bestI and conclude existence of an actual extension, not merely equality to a supplied edgeCost.
- algebraic_derivation_product_rule: Leibniz only; add separate involution hypotheses and theorem for Hermiticity.
- Integer polynomial identities are not analytic differentiation proofs; normalized rational Cayley is distinct from its integer numerator.
- All supplied declarations remain UNCOMPILED; no kernel receipt asserted.

Minimal proposed Lean repair (uncompiled):

```lean
import Init
set_option autoImplicit false
namespace MasterDynamics
theorem cycleBalance (z0 z1 z2 j0 j1 j2 z0' z1' z2' : Int)
    (h0 : z0' = z0 + j2 - j0)
    (h1 : z1' = z1 + j0 - j1)
    (h2 : z2' = z2 + j1 - j2) :
    z0' + z1' + z2' = z0 + z1 + z2 := by omega

theorem bestAppend {I : Type} {P E : I → Type}
    (p : (i : I) → P i → Int) (e : (i : I) → E i → Int)
    (bp : (i : I) → P i) (be : (i : I) → E i) (b : I)
    (hp : ∀ i x, p i (bp i) ≤ p i x)
    (he : ∀ i x, e i (be i) ≤ e i x)
    (hb : ∀ i, p b (bp b) + e b (be b) ≤ p i (bp i) + e i (be i)) :
    ∀ i x y, p b (bp b) + e b (be b) ≤ p i x + e i y := by
  intro i x y
  have h1 := hp i x
  have h2 := he i y
  have h3 := hb i
  omega
end MasterDynamics
```

Next: characterize the minimal future-legality/cost receipt for Bellman descent; distinguish preserving all histories from preserving only optimal value. No external clock or ambient spacetime is needed for the finite recurrence.

### 9.6 RGB dynamics consolidation: additional hypotheses and evidence

Source: attached seven-document RGB audit, HJ-01–08 / DYN-01–08. Its reported Fraction checks and source Lean counts are historical receipts, not builds performed by this commit.

For nonzero m,h,k and h+k nonzero the quadratic defect identity in §9.2 holds without positivity. Its sign is that of m/[hk(h+k)] when ku-hv is nonzero. At m=2,u=v=1,h=-1,k=2 the defect is -9/2; h=1,k=-1 is undefined. Positive m,h,k suffice for the unique intermediate minimizer y=(kx+hz)/(h+k) over rational or real positions.

For compact nonempty V, uniform one-step cost h L+o(h), differentiable S and consistency to o(h):
\[
S_t+\sup_{v\in V}(S_x\cdot v-L)=0.
\]
Equality with the unrestricted Hamiltonian requires a global maximizer in V (assuming attained maxima); a local Legendre inverse is insufficient. Example L=v², p=12/5, V={0,1}: 7/5<36/25.

For a smooth stationary branch with fixed initial event, moving endpoint variation gives dS=p dx-H dt. With local invertible L_v and H=pv-L, dH=v dp-L_q dq-L_t dt. The unforced equations are qdot=H_p, pdot=-H_q, Hdot=H_t. A C² action branch gives characteristics. No global smooth branch or convergence follows.

For a C¹ planar field X=(u,v), area preservation implies div X=0; on a simply connected open patch u dp-v dq=dH. This is conditional on the supplied symplectic form. For a smooth discrete stationary branch defining a locally invertible endpoint momentum map, dG=-p0 dq0+pn dqn implies preservation of the endpoint symplectic form by d²G=0.

Full matrix algebra M_d(Q(i)): every Q(i)-linear derivation is inner; adjoint compatibility makes its generator skew-adjoint modulo a central scalar, hence delta=-i[H0,-] with H0 Hermitian, unique modulo Q I. This does not select a physical Hamiltonian.

Evidence: HJ-05/DYN-06 source logs report VirtualWork 12 public theorems (4 axiom-free), HamiltonJacobi 26 (6 axiom-free; earlier 12). Not independently replayed. Continuous calculus is PAPER. No physical laws, Born probabilities, Bell correlations or Everett interpretation follow from marks alone.

Canonical source package: [010_what_is_dynamics](../../../../010_theory_of_finite_quantum_mechanics/docs/dynamics/paper.md), [claim ledger](../../../../010_theory_of_finite_quantum_mechanics/docs/dynamics/paper_claim_ledger.md), [relational clock](../../../../010_theory_of_finite_quantum_mechanics/docs/dynamics/relational_clock_action.md). Retain the three separate demands: least-cost recurrence, stationary action, actual-history action recovery.


## 10. RGB receipt corrections (December 20)

PAPER: withdraw CR-21. For disjoint unit vectors f,g in L1, an isometry F into Hilbert space, translated so F(0)=0, gives a=F(f), b=F(g), c=F(f+g). Norms squared are 1,1,4; ||a-b||²=4 forces b=-a. Then ||c-a||²+||c+a||²=2, contradicting the parallelogram value 10. The linear norm counterexample 8≠4 is separate.

OP-06 remains open in general; finite witnesses are source receipts. OP-02 corrected acceleration is (v²/b) sqrt(cos²θ+1/sin²θ) on the admitted domain. OP-07 full bearing vectors (0,1,0) and (sinθ,0,cosθ) always differ; cosθ≠0 is only needed for elevation separation. OP-09 per-point and stepwise drift bounds are distinct (4ε and 2ε for the second difference).

Finite report order: N realized reports allow at most N−1 consecutive strict improvements. The transition entering a repeated report need not itself fail (A,B,A with A>B). Equal latency endpoints do not imply constant intermediate reports (A,B,A); alternating reports at lag two refute detection of every intermediate change. No authorized-step bound follows from staleness alone. A budget bound requires every improvement to consume a positive integer budget unit, not the converse.

Joint adequacy: f factors through (q1,q2) iff constant on joint fibers; separate fiber constancy is stronger. Appending f itself is a trivial completing extension, not a minimality theorem.

CHSH local boundary: eight deterministic assignments win exactly three of four constraints, and each context is won by six of those eight. Cyclic group order N must be positive, including k=1 in the reported 2k−2≤N criterion. R-1 exact two-coverage already closed in §8.1.

Attached audit reports 346 exact checks and 245 mutation controls, Cabello enumeration 4^9, entropy enclosures and Q8 counts; these are SOURCE-RECEIPT for this integration, not independently executed. Raw archive preserved. No new Lean verification.
