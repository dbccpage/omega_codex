import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.Determinant

noncomputable section

namespace FormsAsCovers.Infinity.Capelli

open Finset

variable {A : Type*} [Ring A] {n : ℕ}

def br (x y : A) : A := x * y - y * x

section
variable (x y z : A) {ι : Type*} (s : Finset ι) (f : ι → A)
lemma bracket_mul₃ : br x (y * z) = br x y * z + y * br x z := by unfold br; noncomm_ring
lemma mul_bracket : br (x * y) z = x * br y z + br x z * y := by unfold br; noncomm_ring
lemma bracket_add₄ : br x (y + z) = br x y + br x z := by unfold br; noncomm_ring
lemma bracket_sub : br x (y - z) = br x y - br x z := by unfold br; noncomm_ring
lemma add_bracket : br (x + y) z = br x z + br y z := by unfold br; noncomm_ring
lemma sub_bracket : br (x - y) z = br x z - br y z := by unfold br; noncomm_ring
lemma commutator_sum_right : br x (∑ i ∈ s, f i) = ∑ i ∈ s, br x (f i) := by simp [br, mul_sum, sum_mul]
lemma sum_bracket : br (∑ i ∈ s, f i) x = ∑ i ∈ s, br (f i) x := by simp [br, mul_sum, sum_mul]
lemma smul_bracket₂ [Algebra ℂ A] (c : ℂ) : br (c • x) y = c • br x y := by simp [br, smul_sub]
lemma commutator_swap : br x y = -br y x := by simp [br]
lemma mul_eq_add_bracket : x * y = y * x + br x y := by simp [br]
lemma commutator_eq_zero_iff_commute {x y : A} : br x y = 0 ↔ Commute x y := sub_eq_zero
end

inductive CoordinateIndex₂ (n : ℕ)
  | g (a l : Fin n)
  | p (a : Fin n)
  | α (l : Fin n)
  deriving DecidableEq

structure Weyl (n : ℕ) (A : Type*) [Ring A] where
  (z d : CoordinateIndex₂ n → A)
  (ψ ι : Fin n ⊕ Fin n → A)
  γ : Fin n → Fin n → A
  q : Fin n → A
  dz : ∀ a b, br (d a) (z b) = if a = b then 1 else 0
  zz : ∀ a b, br (z a) (z b) = 0
  dd : ∀ a b, br (d a) (d b) = 0
  zψ : ∀ a b, br (z a) (ψ b) = 0
  zι : ∀ a b, br (z a) (ι b) = 0
  dψ : ∀ a b, br (d a) (ψ b) = 0
  dι : ∀ a b, br (d a) (ι b) = 0
  ιψ : ∀ a b, ι a * ψ b = (if a = b then 1 else 0) - ψ b * ι a
  ψψ : ∀ a b, ψ a * ψ b = -(ψ b * ψ a)
  ιι : ∀ a b, ι a * ι b = -(ι b * ι a)
  γg : ∀ k l, ∑ a, γ k a * z (.g a l) = if k = l then 1 else 0
  gγ : ∀ a b, ∑ k, z (.g a k) * γ k b = if a = b then 1 else 0
  pq : ∑ a, z (.p a) * q a = 1
  qq : ∀ a b, br (q a) (q b) = 0
  zq : ∀ a b, br (z a) (q b) = 0
  ψq : ∀ a b, br (ψ a) (q b) = 0
  ιq : ∀ a b, br (ι a) (q b) = 0
  gq : ∀ a l b, br (d (.g a l)) (q b) = 0
  αq : ∀ l b, br (d (.α l)) (q b) = 0

namespace Weyl

variable (W : Weyl n A)

attribute [simp] dz zz dd zψ zι dψ dι zq ψq ιq gq αq

@[simp] lemma zd (a b) : br (W.z a) (W.d b) = -if b = a then 1 else 0 := by rw [commutator_swap, dz]
@[simp] lemma ψz (a b) : br (W.ψ a) (W.z b) = 0 := by rw [commutator_swap]; simp
@[simp] lemma ιz (a b) : br (W.ι a) (W.z b) = 0 := by rw [commutator_swap]; simp
@[simp] lemma ψd (a b) : br (W.ψ a) (W.d b) = 0 := by rw [commutator_swap]; simp
@[simp] lemma ιd (a b) : br (W.ι a) (W.d b) = 0 := by rw [commutator_swap]; simp

lemma commutator_gamma (x : A) (c a) : br x (W.γ c a) = -∑ m, (∑ b, W.γ c b * br x (W.z (.g b m))) * W.γ m a := by
  have e (m) : ∑ b, W.γ c b * br x (W.z (.g b m)) = -∑ b, br x (W.γ c b) * W.z (.g b m) := by
    refine eq_neg_of_add_eq_zero_right ?_
    simp only [← sum_add_distrib, ← bracket_mul₃, ← commutator_sum_right, γg]
    simp [br]
  simp only [e, neg_mul, sum_neg_distrib, neg_neg, sum_mul, mul_assoc]
  rw [sum_comm]
  simp [← mul_sum, gγ]

@[simp] lemma zγ (b c a) : br (W.z b) (W.γ c a) = 0 := by simp [commutator_gamma]
@[simp] lemma ιγ (b c a) : br (W.ι b) (W.γ c a) = 0 := by simp [commutator_gamma]
@[simp] lemma αγ (b c a) : br (W.d (.α b)) (W.γ c a) = 0 := by simp [commutator_gamma]

def bos (a b : CoordinateIndex₂ n) : A := W.z a * W.d b
def fer (a b : Fin n ⊕ Fin n) : A := W.ψ a * W.ι b

@[simp] lemma bracket_weylElementary_z (a b c) : br (W.bos a b) (W.z c) = if b = c then W.z a else 0 := by simp [bos, mul_bracket]
@[simp] lemma bracket_weylElementary_d (a b c) : br (W.bos a b) (W.d c) = -if c = a then W.d b else 0 := by simp [bos, mul_bracket]
@[simp] lemma bracket_weylElementary_psi (a b c) : br (W.bos a b) (W.ψ c) = 0 := by simp [bos, mul_bracket]
@[simp] lemma bracket_weylElementary_iota (a b c) : br (W.bos a b) (W.ι c) = 0 := by simp [bos, mul_bracket]
@[simp] lemma bracket_cliffordElementary_z (a b c) : br (W.fer a b) (W.z c) = 0 := by simp [fer, mul_bracket]
@[simp] lemma bracket_cliffordElementary_d (a b c) : br (W.fer a b) (W.d c) = 0 := by simp [fer, mul_bracket]
@[simp] lemma bracket_cliffordElementary_psi (a b c) : br (W.fer a b) (W.ψ c) = if b = c then W.ψ a else 0 := by
  rw [br, fer, mul_assoc, ιψ, mul_sub, ← mul_assoc, W.ψψ a c]
  simp [mul_assoc]
@[simp] lemma bracket_cliffordElementary_iota (a b c) : br (W.fer a b) (W.ι c) = -if c = a then W.ι b else 0 := by
  rw [br, fer, mul_assoc, W.ιι b c, ← mul_assoc, ιψ, sub_mul]
  simp [mul_assoc]
  abel

def T (i j : Fin n) : A := ∑ l, W.bos (.g j l) (.g i l)

def L (i j : Fin n) : A := W.T i j + W.bos (.p j) (.p i) + W.fer (.inl j) (.inl i)

def R (k l : Fin n) : A := ∑ a, W.bos (.g a k) (.g a l) + W.bos (.α k) (.α l) + W.fer (.inr k) (.inr l)

variable (i j k l a b : Fin n)

@[simp] lemma L_g : br (W.L i j) (W.z (.g a l)) = if i = a then W.z (.g j l) else 0 := by
  simp [L, T, add_bracket, sum_bracket, ite_and]
@[simp] lemma L_p : br (W.L i j) (W.z (.p a)) = if i = a then W.z (.p j) else 0 := by simp [L, T, add_bracket, sum_bracket]
@[simp] lemma bracket_left_dg : br (W.L i j) (W.d (.g a l)) = -if a = j then W.d (.g i l) else 0 := by
  simp [L, T, add_bracket, sum_bracket, ite_and]
@[simp] lemma L_dp : br (W.L i j) (W.d (.p a)) = -if a = j then W.d (.p i) else 0 := by simp [L, T, add_bracket, sum_bracket]
@[simp] lemma L_α : br (W.L i j) (W.z (.α l)) = 0 := by simp [L, T, add_bracket, sum_bracket]
@[simp] lemma L_ψα : br (W.L i j) (W.ψ (.inr a)) = 0 := by simp [L, T, add_bracket, sum_bracket]
@[simp] lemma L_dα : br (W.L i j) (W.d (.α l)) = 0 := by simp [L, T, add_bracket, sum_bracket]
@[simp] lemma L_ψ : br (W.L i j) (W.ψ (.inl a)) = if i = a then W.ψ (.inl j) else 0 := by simp [L, T, add_bracket, sum_bracket]
@[simp] lemma L_ι : br (W.L i j) (W.ι (.inl a)) = -if a = j then W.ι (.inl i) else 0 := by simp [L, T, add_bracket, sum_bracket]
@[simp] lemma L_ια : br (W.L i j) (W.ι (.inr a)) = 0 := by simp [L, T, add_bracket, sum_bracket]

@[simp] lemma R_g : br (W.R k l) (W.z (.g a b)) = if l = b then W.z (.g a k) else 0 := by
  simp [R, add_bracket, sum_bracket, ite_and]
@[simp] lemma R_α : br (W.R k l) (W.z (.α b)) = if l = b then W.z (.α k) else 0 := by simp [R, add_bracket, sum_bracket]
@[simp] lemma R_ψ : br (W.R k l) (W.ψ (.inr b)) = if l = b then W.ψ (.inr k) else 0 := by simp [R, add_bracket, sum_bracket]
@[simp] lemma bracket_right_dg : br (W.R k l) (W.d (.g a b)) = -if b = k then W.d (.g a l) else 0 := by
  simp [R, add_bracket, sum_bracket, ite_and]
@[simp] lemma R_dα : br (W.R k l) (W.d (.α b)) = -if b = k then W.d (.α l) else 0 := by simp [R, add_bracket, sum_bracket]
@[simp] lemma R_ι : br (W.R k l) (W.ι (.inr b)) = -if b = k then W.ι (.inr l) else 0 := by simp [R, add_bracket, sum_bracket]
@[simp] lemma R_p : br (W.R k l) (W.z (.p b)) = 0 := by simp [R, add_bracket, sum_bracket]
@[simp] lemma R_dp : br (W.R k l) (W.d (.p b)) = 0 := by simp [R, add_bracket, sum_bracket]
@[simp] lemma R_ψp : br (W.R k l) (W.ψ (.inl b)) = 0 := by simp [R, add_bracket, sum_bracket]
@[simp] lemma R_ιp : br (W.R k l) (W.ι (.inl b)) = 0 := by simp [R, add_bracket, sum_bracket]
@[simp] lemma R_q : br (W.R k l) (W.q b) = 0 := by simp [R, add_bracket, sum_bracket, bos, fer, mul_bracket]
@[simp] lemma R_γ : br (W.R k l) (W.γ b a) = -if b = k then W.γ l a else 0 := by simp [commutator_gamma, γg]

lemma L_L : br (W.L i j) (W.L a b) = (if i = b then W.L a j else 0) - if a = j then W.L i b else 0 := by
  conv_lhs => enter [2]; simp only [L, T, bos, fer]
  simp only [bracket_add₄, commutator_sum_right, bracket_mul₃, L_g, bracket_left_dg, L_p, L_dp, L_ψ, L_ι]
  split_ifs <;> simp [L, T, bos, fer, sum_add_distrib] <;> abel

lemma R_R : br (W.R k l) (W.R a b) = (if l = a then W.R k b else 0) - if b = k then W.R a l else 0 := by
  conv_lhs => enter [2]; simp only [R, bos, fer]
  simp only [bracket_add₄, commutator_sum_right, bracket_mul₃, R_g, bracket_right_dg, R_α, R_dα, R_ψ, R_ι]
  split_ifs <;> simp [R, bos, fer, sum_add_distrib] <;> abel

abbrev p : A := W.z (.p a)
def β : A := ∑ k, W.γ k i * W.z (.α k)
def e : A := ∑ k, W.γ k i * W.ψ (.inr k)
def dw : A := ∑ i, W.p i * W.T i j
def dσ : A := ∑ l, W.z (.g j l) * W.d (.α l)
def ισ : A := ∑ l, W.z (.g j l) * W.ι (.inr l)

def E : A := W.T i j + W.β i * W.dσ j + W.e i * W.ισ j

lemma z_comm (a b) : W.z a * W.z b = W.z b * W.z a := (commutator_eq_zero_iff_commute.1 (W.zz a b)).eq

lemma dσ_β : W.β i * W.dσ j = W.dσ j * W.β i - if j = i then 1 else 0 := by
  rw [mul_eq_add_bracket (W.dσ j)]
  simp [β, dσ, commutator_sum_right, sum_bracket, bracket_mul₃, mul_bracket, ← (commutator_eq_zero_iff_commute.1 (W.zγ (.g _ _) _ _)).eq, gγ]

lemma ισ_e : W.e i * W.ισ j = (if j = i then 1 else 0) - W.ισ j * W.e i := by
  have c (l) : W.e i * W.z (.g j l) = W.z (.g j l) * W.e i :=
    (commutator_eq_zero_iff_commute.1 (by simp [e, commutator_sum_right, bracket_mul₃])).eq.symm
  have d (l) : W.ι (.inr l) * W.e i = W.γ l i - W.e i * W.ι (.inr l) := by
    simp only [e, mul_sum, sum_mul, (commutator_eq_zero_iff_commute.1 (W.ιγ _ _ _)).left_comm, ιψ, mul_assoc]
    simp [mul_sub]
  simp only [ισ, mul_sum, sum_mul, mul_assoc, d, mul_sub, sum_sub_distrib, gγ, sub_sub_cancel]
  simp only [← mul_assoc, c]

lemma L_sub_E : W.L i j - W.E i j = W.p j * W.d (.p i) + W.ψ (.inl j) * W.ι (.inl i) -
    W.dσ j * W.β i + W.ισ j * W.e i := by
  simp only [L, E, dσ_β, ισ_e, bos, fer]; abel

lemma g_E : ∑ i, W.z (.g i k) * W.E i j = ∑ l, W.z (.g j l) * W.R k l := by
  have c (v : Fin n → A) : ∑ i, W.z (.g i k) * ∑ m, W.γ m i * v m = v k := by
    simp only [mul_sum, ← mul_assoc, (commutator_eq_zero_iff_commute.1 (W.zγ _ _ _)).eq]
    rw [sum_comm]
    simp [← sum_mul, γg]
  simp only [E, R, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, β, e, c]
  simp only [T, dσ, ισ, bos, fer, mul_sum, ← mul_assoc, (commutator_eq_zero_iff_commute.1 (W.zψ _ _)).eq]
  rw [sum_comm]
  simp only [W.z_comm]

variable [Algebra ℂ A]

structure Within (S : Subalgebra ℂ A) : Prop where
  T : ∀ i j, W.T i j ∈ S
  p : ∀ i, W.p i ∈ S
  q : ∀ i, W.q i ∈ S
  dp : ∀ i, W.d (.p i) ∈ S
  ψ : ∀ i, W.ψ (.inl i) ∈ S
  ι : ∀ i, W.ι (.inl i) ∈ S
  β : ∀ i, W.β i ∈ S
  e : ∀ i, W.e i ∈ S
  dσ : ∀ i, W.dσ i ∈ S
  ισ : ∀ i, W.ισ i ∈ S

def invariants : Subalgebra ℂ A := .centralizer ℂ {x | ∃ k l, W.R k l = x}

lemma mem_invariants {x : A} : x ∈ W.invariants ↔ ∀ k l, br (W.R k l) x = 0 :=
  ⟨fun h k l => commutator_eq_zero_iff_commute.2 (h _ ⟨k, l, rfl⟩), fun h => by rintro _ ⟨k, l, rfl⟩; exact commutator_eq_zero_iff_commute.1 (h k l)⟩

lemma within : W.Within W.invariants := by
  constructor <;> intros <;>
    simp [mem_invariants, T, bos, β, e, dσ, ισ, commutator_sum_right, bracket_mul₃, sum_add_distrib]

namespace Within

variable {W} {S S' : Subalgebra ℂ A} (h : W.Within S)
include h

lemma inf (k : W.Within S') : W.Within (S ⊓ S') :=
  ⟨fun i j => ⟨h.T i j, k.T i j⟩, fun i => ⟨h.p i, k.p i⟩, fun i => ⟨h.q i, k.q i⟩, fun i => ⟨h.dp i, k.dp i⟩,
    fun i => ⟨h.ψ i, k.ψ i⟩, fun i => ⟨h.ι i, k.ι i⟩, fun i => ⟨h.β i, k.β i⟩, fun i => ⟨h.e i, k.e i⟩,
    fun i => ⟨h.dσ i, k.dσ i⟩, fun i => ⟨h.ισ i, k.ισ i⟩⟩

lemma mono (l : S ≤ S') : W.Within S' :=
  ⟨fun i j => l (h.T i j), fun i => l (h.p i), fun i => l (h.q i), fun i => l (h.dp i), fun i => l (h.ψ i),
    fun i => l (h.ι i), fun i => l (h.β i), fun i => l (h.e i), fun i => l (h.dσ i), fun i => l (h.ισ i)⟩

lemma L (i j) : W.L i j ∈ S := add_mem (add_mem (h.T i j) (mul_mem (h.p j) (h.dp i))) (mul_mem (h.ψ j) (h.ι i))
lemma E (i j) : W.E i j ∈ S := add_mem (add_mem (h.T i j) (mul_mem (h.β i) (h.dσ j))) (mul_mem (h.e i) (h.ισ j))
lemma dw (j) : W.dw j ∈ S := sum_mem fun i _ => mul_mem (h.p i) (h.T i j)

end Within

end Weyl

end FormsAsCovers.Infinity.Capelli
