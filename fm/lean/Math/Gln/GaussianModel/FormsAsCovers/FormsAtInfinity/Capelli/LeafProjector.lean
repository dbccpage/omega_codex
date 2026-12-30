import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.WeylClifford
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.OrderRaising

noncomputable section

namespace FormsAsCovers.Infinity.Capelli

open Finset Polynomial
open scoped Matrix

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}
  {M : Type*} [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]

def traceless (L : Fin n → Fin n → A) : Matrix (Fin n) (Fin n) A := less (.of L) ((n : ℂ)⁻¹ • ∑ i, L i i)

lemma traceless_apply (L : Fin n → Fin n → A) (a b) :
    traceless L a b = L a b - if a = b then (n : ℂ)⁻¹ • ∑ i, L i i else 0 := rfl

lemma traceless_mem {L : Fin n → Fin n → A} {S : Subalgebra ℂ A} (h : ∀ a b, L a b ∈ S) (a b) :
    traceless L a b ∈ S := by
  refine sub_mem (h a b) ?_
  split_ifs
  exacts [S.smul_mem (sum_mem fun i _ => h i i) _, S.zero_mem]

lemma aeval_mem {L : Matrix (Fin n) (Fin n) A} {S : Subalgebra ℂ A} (h : ∀ a b, L a b ∈ S) (P : ℂ[X]) (a b) :
    aeval L P a b ∈ S := by
  induction P using Polynomial.induction_on generalizing b with
  | C c => rw [aeval_C, Matrix.algebraMap_matrix_apply]; split_ifs <;> simp
  | add P Q p q => rw [map_add]; exact add_mem (p b) (q b)
  | monomial k c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Matrix.mul_apply]
    exact sum_mem fun i _ => mul_mem (ih i) (h i b)

namespace Weyl

variable (W : Weyl n A)

omit [Algebra ℂ A] in
lemma γ_g (v : Fin n → A) (a) : ∑ k, W.γ k a * ∑ i, W.z (.g i k) * v i = v a := by
  simp only [mul_sum, ← mul_assoc, ← (commutator_eq_zero_iff_commute.1 (W.zγ _ _ _)).eq]
  rw [sum_comm]
  simp [← sum_mul, gγ]

omit [Algebra ℂ A] in
lemma γ_g' (v : Fin n → A) (k) : ∑ a, W.γ k a * ∑ l, W.z (.g a l) * v l = v k := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul, γg]

omit [Algebra ℂ A] in
lemma trace_E : ∑ i, W.E i i = ∑ k, W.R k k := by
  have this (i : Fin n) := W.γ_g (W.E · i) i
  simp only [g_E] at this
  simp only [← this]
  rw [sum_comm]
  simp only [γ_g']

lemma g_aeval (P : ℂ[X]) (j k) : ∑ i, W.z (.g i k) * aeval (traceless W.E) P i j =
    ∑ l, W.z (.g j l) * aeval (traceless W.R)ᵀ P l k := by
  induction P using Polynomial.induction_on generalizing j with
  | C c => simp [Matrix.algebraMap_matrix_apply]
  | add P Q p q => simp [mul_add, sum_add_distrib, p, q]
  | monomial r c ih =>
    rw [pow_succ, ← mul_assoc]
    generalize C c * X ^ r = P at ih
    have c (m l) : aeval (traceless W.R)ᵀ P l k * traceless W.E m j = _ :=
      (aeval_mem (S := .centralizer ℂ {traceless W.E m j}) (L := (traceless W.R)ᵀ) (fun a b => traceless_mem
        (fun a b => by
          rintro _ rfl
          exact (traceless_mem W.within.E m j _ ⟨a, b, rfl⟩).symm) b a) P l k _ rfl).symm
    have e (l) : ∑ m, W.z (.g m l) * traceless W.E m j = ∑ s, W.z (.g j s) * traceless W.R l s := by
      simp [traceless_apply, mul_sub, g_E, trace_E]
    conv_rhs => rw [mul_comm P]
    simp only [map_mul, aeval_X, Matrix.mul_apply, mul_sum, ← mul_assoc, Matrix.transpose_apply]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    simp only [← sum_mul, ih, ← e]
    simp only [sum_mul, mul_assoc, c]
    exact sum_comm

lemma aeval_iff (P : ℂ[X]) (w : M) : (∀ a b, aeval (traceless W.E) P a b • w = 0) ↔
    ∀ a b, aeval (traceless W.R)ᵀ P a b • w = 0 := by
  constructor <;> intro h a b
  · rw [← W.γ_g' (aeval (traceless W.R)ᵀ P · b)]
    simp only [← g_aeval]
    simp [Finset.sum_smul, mul_smul, h]
  · rw [← W.γ_g (aeval (traceless W.E) P · b)]
    simp only [g_aeval]
    simp [Finset.sum_smul, mul_smul, h]

def cross (U : Fin n → A) (a b : Fin n) : A := W.p a * U b - W.p b * U a

structure IsRow (U : Fin n → A) : Prop where
  L : ∀ i j a, br (W.L i j) (U a) = if i = a then U j else 0
  R : ∀ a, U a ∈ W.invariants
  p : ∀ a b, br (U a) (W.p b) = 0
  q : ∀ a b, br (U a) (W.q b) = 0

def dp (a : Fin n) : A := W.ψ (.inl a)

lemma isRow_p : W.IsRow W.p := ⟨by simp, W.within.p, by simp, by simp⟩
lemma isRow_dp : W.IsRow W.dp := ⟨by simp [dp], W.within.ψ, by simp [dp], by simp [dp]⟩
lemma isRow_dσ : W.IsRow W.dσ :=
  ⟨by simp [dσ, commutator_sum_right, bracket_mul₃], W.within.dσ, by simp [dσ, sum_bracket, mul_bracket], by simp [dσ, sum_bracket, mul_bracket]⟩
lemma isRow_ισ : W.IsRow W.ισ :=
  ⟨by simp [ισ, commutator_sum_right, bracket_mul₃], W.within.ισ, by simp [ισ, sum_bracket, mul_bracket], by simp [ισ, sum_bracket, mul_bracket]⟩
lemma isRow_rowDifferential : W.IsRow W.dw := by
  refine ⟨fun i j a => ?_, W.within.dw, by simp [dw, T, sum_bracket, mul_bracket], by simp [dw, T, bos, sum_bracket, mul_bracket]⟩
  simp [dw, T, bos, commutator_sum_right, bracket_mul₃, sum_add_distrib, mul_add]

def evens : Set A := {y | ∃ a b, y = W.cross W.dw a b ∨ y = W.cross W.dσ a b}

def odds : Set A := {y | ∃ a b, y = W.cross W.dp a b ∨ y = W.cross W.ισ a b}

def orderOneOperators : Set A := W.evens ∪ W.odds

omit [Algebra ℂ A] in
lemma orderOneOperators_cases {P : A → Prop} (h₁ : ∀ a b, P (W.cross W.dw a b)) (h₂ : ∀ a b, P (W.cross W.dσ a b))
    (h₃ : ∀ a b, P (W.cross W.dp a b)) (h₄ : ∀ a b, P (W.cross W.ισ a b)) : ∀ y ∈ W.orderOneOperators, P y := by
  rintro _ (⟨a, b, rfl | rfl⟩ | ⟨a, b, rfl | rfl⟩)
  exacts [h₁ a b, h₂ a b, h₃ a b, h₄ a b]

lemma orderOneOperators_row {P : A → Prop} (h : ∀ U, W.IsRow U → (∀ a b, W.cross U a b ∈ W.orderOneOperators) →
    ∀ a b, P (W.cross U a b)) : ∀ y ∈ W.orderOneOperators, P y :=
  W.orderOneOperators_cases (h _ W.isRow_rowDifferential fun a b => .inl ⟨a, b, .inl rfl⟩) (h _ W.isRow_dσ fun a b => .inl ⟨a, b, .inr rfl⟩)
    (h _ W.isRow_dp fun a b => .inr ⟨a, b, .inl rfl⟩) (h _ W.isRow_ισ fun a b => .inr ⟨a, b, .inr rfl⟩)

omit [Algebra ℂ A] in
lemma p_left (a b) (x : A) : W.p a * (W.p b * x) = W.p b * (W.p a * x) := (commutator_eq_zero_iff_commute.1 (W.zz _ _)).left_comm x

lemma mul_cross {x : A} {U : Fin n → A} (ε : ℂ) (c : A) (p : ∀ b, br x (W.p b) = 0)
    (h : ∀ b, x * U b = ε • (U b * x) + W.p b * c) (a b) :
    x * W.cross U a b = ε • (W.cross U a b * x) := by
  simp only [cross, mul_sub, (commutator_eq_zero_iff_commute.1 (p _)).left_comm, h, mul_add, mul_smul_comm, sub_mul, mul_assoc,
    W.p_left a b]
  module

lemma cross_mul {y : A} {U : Fin n → A} (ε : ℂ) (p : ∀ b, br y (W.p b) = 0)
    (h : ∀ b, U b * y = ε • (y * U b)) (a b) : W.cross U a b * y = ε • (y * W.cross U a b) := by
  simp only [cross, mul_sub, (commutator_eq_zero_iff_commute.1 (p _)).left_comm, h, mul_smul_comm, sub_mul, mul_assoc, smul_sub]

lemma orderOneOperators_p : ∀ y ∈ W.orderOneOperators, ∀ b, br y (W.p b) = 0 :=
  W.orderOneOperators_row fun U u _ a b c => by simp [cross, sub_bracket, mul_bracket, u.p]

lemma orderOneOperators_q : ∀ y ∈ W.orderOneOperators, ∀ b, br y (W.q b) = 0 :=
  W.orderOneOperators_row fun U u _ a b c => by simp [cross, sub_bracket, mul_bracket, u.q]

omit [Algebra ℂ A] in
lemma mul_ισ {x : A} (g : ∀ a, br x (W.z a) = 0) (h : ∀ l, x * W.ι (.inr l) = -(W.ι (.inr l) * x)) (j) :
    x * W.ισ j = -(W.ισ j * x) := by
  simp [ισ, mul_sum, sum_mul, (commutator_eq_zero_iff_commute.1 (g _)).left_comm, h, mul_assoc]

structure IsOdd (x : A) : Prop where
  evens : ∀ y ∈ W.evens, y * x = (1 : ℂ) • (x * y)
  odds : ∀ y ∈ W.odds, y * x = (-1 : ℂ) • (x * y)

lemma isOdd_cross {U : Fin n → A} (u : W.IsRow U) (c : Fin n → A) (h₁ : ∀ j b, br (W.dw j) (U b) = W.p b * c j)
    (h₂ : ∀ j b, br (W.dσ j) (U b) = 0) (h₃ : ∀ j b, W.dp j * U b = -(U b * W.dp j))
    (h₄ : ∀ j b, W.ισ j * U b = -(U b * W.ισ j)) (a b) : W.IsOdd (W.cross U a b) := by
  have p (c) : br (W.cross U a b) (W.p c) = 0 := by simp [cross, sub_bracket, mul_bracket, u.p]
  constructor <;> rintro _ ⟨i, k, rfl | rfl⟩ <;> refine W.cross_mul _ p (fun j => ?_) i k
  · exact W.mul_cross 1 (c j) (W.isRow_rowDifferential.p j) (fun b => by rw [mul_eq_add_bracket, h₁, one_smul]) a b
  · exact W.mul_cross 1 0 (W.isRow_dσ.p j) (fun b => by rw [mul_eq_add_bracket, h₂]; simp) a b
  · exact W.mul_cross (-1) 0 (W.isRow_dp.p j) (fun b => by simp [h₃]) a b
  · exact W.mul_cross (-1) 0 (W.isRow_ισ.p j) (fun b => by simp [h₄]) a b

lemma isOdd_oddOperators : ∀ x ∈ W.odds, W.IsOdd x := by
  have dι (a b) : W.dp a * W.ισ b = -(W.ισ b * W.dp a) := W.mul_ισ (by simp [dp]) (by simp [dp, ιψ]) b
  rintro _ ⟨a, b, rfl | rfl⟩
  · exact W.isOdd_cross W.isRow_dp 0 (by simp [dp, dw, T, sum_bracket, mul_bracket]) (by simp [dp, dσ, sum_bracket, mul_bracket])
      (fun _ _ => W.ψψ _ _) (by simp [dι]) a b
  · refine W.isOdd_cross W.isRow_ισ W.ισ (fun j b => ?_) (by simp [ισ, dσ, sum_bracket, mul_bracket, commutator_sum_right, bracket_mul₃]) dι
      (fun j => W.mul_ισ (by simp [ισ, sum_bracket, mul_bracket]) fun l => ?_) a b
    · simp [ισ, dw, T, sum_bracket, mul_bracket, commutator_sum_right, bracket_mul₃, ite_and, mul_sum, mul_assoc]
    · rw [W.mul_ισ (x := W.ι _) (by simp) fun _ => W.ιι _ _, neg_neg]

def ιp : A := ∑ i, W.p i * W.ι (.inl i)

lemma signed_ιp : ∀ y ∈ W.orderOneOperators, Signed W.ιp y := by
  have z (b) : br W.ιp (W.z b) = 0 := by simp [ιp, sum_bracket, mul_bracket]
  refine W.orderOneOperators_cases (fun a b => .inl ?_) (fun a b => .inl ?_) (fun a b => .inr ?_) fun a b => .inr ?_
  · refine (W.mul_cross 1 0 (fun _ => z _) (fun b => ?_) a b).trans (one_smul _ _)
    have : br W.ιp (W.dw b) = 0 := by simp [ιp, dw, T, bos, sum_bracket, mul_bracket, commutator_sum_right, bracket_mul₃]
    simpa using (commutator_eq_zero_iff_commute.1 this).eq
  · refine (W.mul_cross 1 0 (fun _ => z _) (fun b => ?_) a b).trans (one_smul _ _)
    have : br W.ιp (W.dσ b) = 0 := by simp [ιp, dσ, sum_bracket, mul_bracket, commutator_sum_right, bracket_mul₃]
    simpa using (commutator_eq_zero_iff_commute.1 this).eq
  · refine (W.mul_cross (-1) 1 (fun _ => z _) (fun b => ?_) a b).trans (neg_one_smul _ _)
    simp only [ιp, dp, sum_mul, mul_sum, mul_assoc, ιψ, mul_sub, (commutator_eq_zero_iff_commute.1 (W.zψ _ _)).left_comm]
    simp [sub_eq_neg_add, sum_add_distrib]
  · refine (W.mul_cross (-1) 0 (fun _ => z _) (fun b => ?_) a b).trans (neg_one_smul _ _)
    rw [W.mul_ισ z fun l => ?_]
    · simp
    · simp [ιp, sum_mul, mul_sum, mul_assoc, W.ιι (.inl _) (.inr l), (commutator_eq_zero_iff_commute.1 (W.zι _ _)).left_comm]

def eu : A := ∑ i, W.L i i - ∑ i, W.E i i

def row (j : Fin n) : A :=
  ∑ i, W.p i * W.L i j - W.p j * ∑ i, W.L i i + (1 - (n : ℂ)⁻¹) • (W.p j * ∑ i, W.E i i)

def line : A := ∑ a, W.row a * W.q a

lemma row_L (j) : (W.p ᵥ* traceless W.L) j = W.row j + (1 - (n : ℂ)⁻¹) • (W.p j * W.eu) := by
  simp only [Matrix.vecMul, dotProduct, traceless_apply, mul_sub, mul_ite, mul_zero, sum_sub_distrib,
    sum_ite_eq', mem_univ, ite_true, mul_smul_comm, row, eu]
  module

lemma row_E (j) : (W.p ᵥ* traceless W.E) j = W.row j -
    ∑ i, (W.cross W.dp i j * W.ι (.inl i) - W.cross W.dσ i j * W.β i + W.cross W.ισ i j * W.e i) := by
  have e (i) : W.cross W.dp i j * W.ι (.inl i) - W.cross W.dσ i j * W.β i + W.cross W.ισ i j * W.e i =
      W.p i * (W.L i j - W.E i j) - W.p j * (W.L i i - W.E i i) := by
    simp only [L_sub_E]
    simp only [cross, dp, mul_add, mul_sub, sub_mul, mul_assoc, W.p_left i j]
    abel
  simp only [e, Matrix.vecMul, dotProduct, traceless_apply, mul_sub, mul_ite, mul_zero, sum_sub_distrib,
    sum_ite_eq', mem_univ, ite_true, mul_smul_comm, row, ← mul_sum]
  module

lemma cross_row (a b) : W.cross W.row a b = W.cross W.dw a b + W.cross W.dp a b * W.ιp := by
  obtain ⟨Z, e⟩ : ∃ Z, ∀ j, W.row j = W.dw j + W.dp j * W.ιp + W.p j * Z := by
    refine ⟨∑ i, W.p i * W.d (.p i) - ∑ i, W.L i i + (1 - (n : ℂ)⁻¹) • ∑ i, W.E i i, fun j => ?_⟩
    have : ∑ i, W.p i * W.L i j = W.dw j + W.p j * ∑ i, W.p i * W.d (.p i) + W.dp j * W.ιp := by
      simp only [L, dw, dp, ιp, bos, fer, mul_add, sum_add_distrib, mul_sum, W.p_left j,
        (commutator_eq_zero_iff_commute.1 (W.zψ _ _)).left_comm]
    simp only [row, this, mul_add, mul_sub, mul_smul_comm]
    abel
  simp only [cross, e, mul_add, sub_mul, mul_assoc, W.p_left a b]
  abel

variable {W}

lemma IsRow.trace_E {U : Fin n → A} (u : W.IsRow U) (a) : br (∑ i, W.E i i) (U a) = 0 := by
  simp [W.trace_E, sum_bracket, W.mem_invariants.1 (u.R a)]

lemma IsRow.row {U : Fin n → A} (u : W.IsRow U) (j a) : br (W.row j) (U a) = W.cross U a j := by
  simp only [Weyl.row, add_bracket, sub_bracket, smul_bracket₂, mul_bracket, u.trace_E]
  simp [sum_bracket, mul_bracket, u.L, commutator_swap (W.p _), u.p, cross]

variable (W)

lemma row_p (j a) : br (W.row j) (W.p a) = 0 := by
  rw [W.isRow_p.row, cross, z_comm, sub_self]

lemma row_line (k) : W.row k - W.line * W.p k = ∑ a, W.cross W.row a k * W.q a := by
  simp only [cross, ← (commutator_eq_zero_iff_commute.1 (W.row_p _ _)).eq, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, line, sum_mul]
  simp only [W.pq, mul_one, (commutator_eq_zero_iff_commute.1 (W.zq (.p k) _)).eq]

lemma line_mul : ∀ y ∈ W.orderOneOperators, W.line * y = y * (W.line - 1) := by
  have r : ∀ y ∈ W.orderOneOperators, ∀ j, br (W.row j) y = -(W.p j * y) := W.orderOneOperators_row fun U u _ a b j => by
    rw [cross, bracket_sub, bracket_mul₃, bracket_mul₃, row_p, row_p, u.row, u.row]
    simp only [cross, mul_sub, zero_mul, W.p_left a b, W.p_left a j, W.p_left b j]
    abel
  intro y m
  have e (a) : W.row a * W.q a * y = y * (W.row a * W.q a) - y * (W.p a * W.q a) := by
    rw [mul_assoc, ← (commutator_eq_zero_iff_commute.1 (W.orderOneOperators_q y m a)).eq, ← mul_assoc, mul_eq_add_bracket _ y, r y m,
      ← (commutator_eq_zero_iff_commute.1 (W.orderOneOperators_p y m a)).eq]
    noncomm_ring
  simp only [line, sum_mul, e, sum_sub_distrib, ← mul_sum, W.pq, mul_sub]

omit [Algebra ℂ A] in
lemma trace_L (a b) : Commute (∑ i, W.L i i) (W.L a b) := commutator_eq_zero_iff_commute.1 (by simp [sum_bracket, L_L])

lemma hasGLCommutators_traceless : HasGLCommutators (traceless W.L) := HasGLCommutators.less (L := .of W.L) W.L_L fun a b => (W.trace_L a b).smul_left _

variable {W} {S : Subalgebra ℂ A} {N : Submodule ℂ M}

lemma Within.orderOneOperators (h : W.Within S) : ∀ y ∈ W.orderOneOperators, y ∈ S := by
  have c {U : Fin n → A} (u : ∀ a, U a ∈ S) (a b) : W.cross U a b ∈ S :=
    sub_mem (mul_mem (h.p a) (u b)) (mul_mem (h.p b) (u a))
  exact W.orderOneOperators_cases (c h.dw) (c h.dσ) (c h.ψ) (c h.ισ)

def Within.parabolic (h : W.Within (keeper A N)) :
    Parabolic (traceless W.L) (traceless W.E) W.eu W.orderOneOperators N :=
  have kq (j a) : W.q a ∈ keeper A (order W.orderOneOperators N j) :=
    keeps_of_signed (h.q a) (fun y m => .inl (commutator_eq_zero_iff_commute.1 (W.orderOneOperators_q y m a)).symm) j
  have r (j w) (m : w ∈ order W.orderOneOperators N j) (k) :
      (W.row k - W.line * W.p k) • w ∈ order W.orderOneOperators N (j + 1) := by
    simp only [row_line, cross_row, Finset.sum_smul, mul_smul, add_smul]
    exact sum_mem fun a _ => add_mem (smul_mem_order (.inl ⟨a, k, .inl rfl⟩) (kq j a w m))
      (smul_mem_order (.inr ⟨a, k, .inl rfl⟩) (keeps_of_signed (x := W.ιp)
        (sum_mem fun i _ => mul_mem (h.p i) (h.ι i)) W.signed_ιp j _ (kq j a w m)))
  { κ := -(n : ℂ)⁻¹
    p := W.p
    q := W.q
    l := W.line
    gl := W.hasGLCommutators_traceless
    cov a b j := by
      rw [mul_eq_add_bracket _ (W.p j), add_assoc, traceless_apply]
      congr 1
      by_cases e : a = b <;> simp [e, sub_bracket, smul_bracket₂, sum_bracket]
      abel
    pq := W.pq
    qp := by simpa only [(commutator_eq_zero_iff_commute.1 (W.zq _ _)).eq] using W.pq
    euler_commute a b := traceless_mem (S := .centralizer ℂ {W.eu}) (fun a b => by
      rintro _ rfl
      refine (W.trace_L a b).sub_left ?_
      rw [W.trace_E]
      exact Commute.sum_left _ _ _ fun k _ => W.within.L a b _ ⟨k, k, rfl⟩) a b _ rfl
    keepL j := traceless_mem fun a b => keeps_order (h.L a b) (W.orderOneOperators_row fun U u m c d => ⟨1, by
      have e : br (W.L a b) (W.cross U c d) =
          (if a = c then W.cross U b d else 0) + if a = d then W.cross U c b else 0 := by
        simp only [cross, bracket_sub, bracket_mul₃, u.L, L_p]
        split_ifs <;> noncomm_ring
      rw [one_smul, ← br, e]
      refine add_mem ?_ ?_ <;> split_ifs <;> first | exact Submodule.subset_span (m _ _) | exact zero_mem _⟩) j
    p_preserves_order j a := keeps_of_signed (h.p a) (fun y m => .inl (commutator_eq_zero_iff_commute.1 (W.orderOneOperators_p y m a)).symm) j
    q_preserves_order := kq
    keepE := traceless_mem h.E
    l_preserves := sum_mem fun a _ => mul_mem (add_mem (sub_mem (sum_mem fun i _ => mul_mem (h.p i) (h.L i a))
      (mul_mem (h.p a) (sum_mem fun i _ => h.L i i)))
      (Subalgebra.smul_mem _ (mul_mem (h.p a) (sum_mem fun i _ => h.E i i)) _)) (h.q a)
    weight := W.line_mul
    rowL j w m z a := by
      rw [row_L, add_sub_right_comm, add_smul, smul_assoc, mul_smul (W.p a), z]
      simpa using r j w m a
    rowE w m a := by
      rw [row_E, sub_right_comm, sub_smul, Finset.sum_smul]
      refine sub_mem (r 0 w m a) (sum_mem fun i _ => ?_)
      simp only [add_smul, sub_smul, mul_smul]
      exact add_mem (sub_mem (smul_mem_order (j := 0) (.inr ⟨i, a, .inl rfl⟩) (h.ι i w m))
        (smul_mem_order (j := 0) (.inl ⟨i, a, .inr rfl⟩) (h.β i w m)))
        (smul_mem_order (j := 0) (.inr ⟨i, a, .inr rfl⟩) (h.e i w m)) }

theorem Within.projector (h : W.Within (keeper A N)) {μ : Fin n → ℂ}
    (ch : ∀ w ∈ N, ∀ a b, aeval (traceless W.R)ᵀ (rooted μ) a b • w = 0) {w : M}
    (m : w ∈ order W.orderOneOperators N 1) (z : W.eu • w = 0) (k : ℕ) :
    projector (traceless W.L) μ (k + 2 * n ^ 2) • w ∈ order W.evens N k := by
  classical
  let O : Finset A := univ.image fun t : Bool × Fin n × Fin n => W.cross (cond t.1 W.dp W.ισ) t.2.1 t.2.2
  have e : (O : Set A) = W.odds := by
    ext y
    simp only [O, coe_image, coe_univ, Set.image_univ]
    constructor
    · rintro ⟨⟨_ | _, a, b⟩, rfl⟩
      exacts [⟨a, b, .inr rfl⟩, ⟨a, b, .inl rfl⟩]
    · rintro ⟨a, b, rfl | rfl⟩
      exacts [⟨(true, a, b), rfl⟩, ⟨(false, a, b), rfl⟩]
  have c : O.card ≤ 2 * n ^ 2 := card_image_le.trans (by simp [sq])
  have o (x) (m : x ∈ O) := W.isOdd_oddOperators x (e ▸ m)
  refine order_union O (e ▸ h.orderOneOperators) (fun x m y l => .symm ?_) (fun x m => ?_) k ?_
  · obtain l | l := l
    exacts [.inl (by simpa using (o x m).evens y l), .inr (by simpa using (o x m).odds y (e ▸ l))]
  · exact eq_zero_of_neg (by simpa using (o x m).odds x (e ▸ m))
  rw [e]
  exact order_anti (Y := W.orderOneOperators) h.orderOneOperators (by omega)
    (h.parabolic.projector (fun w m => (W.aeval_iff _ w).2 (ch w m)) m z _)

end Weyl

end FormsAsCovers.Infinity.Capelli
