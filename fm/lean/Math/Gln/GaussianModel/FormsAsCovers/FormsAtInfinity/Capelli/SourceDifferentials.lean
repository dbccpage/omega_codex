import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.LeafProjector

noncomputable section

namespace FormsAsCovers.Infinity.Capelli.Weyl

open Finset

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}
  {M : Type*} [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M] (W : Weyl n A)

def del : A := ∑ i, W.ψ (.inl i) * W.d (.p i) + ∑ k, W.ψ (.inr k) * W.d (.α k)

def theta : A := ∑ i, W.ψ (.inl i) * ∑ k, W.z (.α k) * W.d (.g i k) +
  ∑ k, W.ψ (.inr k) * ∑ i, W.p i * W.d (.g i k)

omit [Algebra ℂ A] in
lemma L_del (i j) : br (W.L i j) W.del = 0 := by simp [del, bracket_add₄, commutator_sum_right, bracket_mul₃, sum_add_distrib]
omit [Algebra ℂ A] in
lemma R_del (i j) : br (W.R i j) W.del = 0 := by simp [del, bracket_add₄, commutator_sum_right, bracket_mul₃, sum_add_distrib]
omit [Algebra ℂ A] in
lemma L_theta (i j) : br (W.L i j) W.theta = 0 := by simp [theta, bracket_add₄, commutator_sum_right, bracket_mul₃, sum_add_distrib]
omit [Algebra ℂ A] in
lemma R_theta (i j) : br (W.R i j) W.theta = 0 := by simp [theta, bracket_add₄, commutator_sum_right, bracket_mul₃, sum_add_distrib]

omit [Algebra ℂ A] in
lemma euler_commute {x : A} (l : ∀ i j, br (W.L i j) x = 0) (r : ∀ i j, br (W.R i j) x = 0) : Commute W.eu x :=
  commutator_eq_zero_iff_commute.1 (by simp [eu, trace_E, sub_bracket, sum_bracket, l, r])

omit [Algebra ℂ A] in
lemma contraction (u v : Fin n → A) (c : ∀ a k, br (W.z a) (u k) = 0) :
    ∑ a, (∑ k, W.γ k a * u k) * ∑ l, W.z (.g a l) * v l = ∑ k, u k * v k := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← W.γ_g' (fun l => u k * v l)]
  simp only [mul_assoc, mul_sum, (commutator_eq_zero_iff_commute.1 (c _ _)).left_comm]

omit [Algebra ℂ A] in
lemma rowDifferential_eq_sum (j) : W.dw j = ∑ l, W.z (.g j l) * ∑ i, W.p i * W.d (.g i l) := by
  simp only [dw, T, bos, mul_sum, (commutator_eq_zero_iff_commute.1 (W.zz (.p _) (.g _ _))).left_comm]
  exact sum_comm

omit [Algebra ℂ A] in
lemma commutator_dw_gamma (j k a) : br (W.dw j) (W.γ k a) = -if j = a then ∑ i, W.p i * W.γ k i else 0 := by
  have (i : Fin n) : br (W.T i j) (W.γ k a) = -if j = a then W.γ k i else 0 := by
    rw [commutator_gamma]
    simp [T, sum_bracket, ite_and, mul_assoc, ← mul_sum, gγ]
  simp [dw, sum_bracket, mul_bracket, this]

def along (U : Fin n → A) : A := ∑ a, W.q a * U a

variable {W} {N : Submodule ℂ M}

lemma IsRow.reduce {U : Fin n → A} (u : W.IsRow U) (r : ∀ a b, W.cross U a b ∈ W.orderOneOperators)
    (h : W.Within (keeper A N)) {c : Fin n → A} (k : ∀ a, c a ∈ keeper A N) {w : M} (m : w ∈ N) :
    (∑ a, U a * c a - W.along U * ∑ a, W.p a * c a) • w ∈ order W.orderOneOperators N 1 := by
  have e (a) : U a - W.along U * W.p a = ∑ b, W.cross U b a * W.q b := by
    simp only [cross, along, ← (commutator_eq_zero_iff_commute.1 (u.p _ _)).eq, ← (commutator_eq_zero_iff_commute.1 (u.q _ _)).eq, sub_mul,
      sum_sub_distrib, mul_assoc, ← mul_sum, sum_mul]
    simp only [W.pq, mul_one, (commutator_eq_zero_iff_commute.1 (W.zq (.p a) _)).eq]
  simp only [mul_sum, ← mul_assoc, ← sum_sub_distrib, ← sub_mul, e, Finset.sum_smul, mul_smul]
  exact sum_mem fun a _ => sum_mem fun b _ => smul_mem_order (j := 0) (r b a) (h.q b _ (k a w m))

lemma Within.y {S : Subalgebra ℂ A} (h : W.Within S) : ∑ a, W.p a * W.β a ∈ S :=
  sum_mem fun a _ => mul_mem (h.p a) (h.β a)

variable (W) in
structure IsSource (w : M) : Prop where
  eu : W.eu • w = 0
  dw : W.along W.dw • w = (1 - n : ℂ) • w
  dσ : W.along W.dσ • w = 0
  ισ : W.along W.ισ • w = 0

omit [Algebra ℂ A] in
variable (W) in
lemma qp : ∑ a, W.q a * W.p a = 1 := by simpa only [(commutator_eq_zero_iff_commute.1 (W.zq _ _)).eq] using W.pq

variable {w : M} (s : W.IsSource w) (h : W.Within (keeper A N)) (m : w ∈ N)
include s h m

lemma IsSource.sum_mul_dw_smul_mem_span {c : Fin n → A} (k : ∀ a, c a ∈ keeper A N) (q : ∀ a b, br (W.q a) (c b) = 0)
    (d : ∀ j a, br (W.dw j) (c a) = -if j = a then ∑ i, W.p i * c i else 0) :
    (∑ a, c a * W.dw a) • w ∈ Submodule.span ℂ (Set.image2 (· • ·) W.evens N) := by
  have u := W.isRow_rowDifferential
  have e (a) : W.dw a - W.along W.dw * W.p a = ∑ b, W.cross W.dw b a * W.q b := by
    simp only [cross, along, ← (commutator_eq_zero_iff_commute.1 (u.p _ _)).eq, ← (commutator_eq_zero_iff_commute.1 (u.q _ _)).eq, sub_mul,
      sum_sub_distrib, mul_assoc, ← mul_sum, sum_mul]
    simp only [W.pq, mul_one, (commutator_eq_zero_iff_commute.1 (W.zq (.p a) _)).eq]
  have b : br (W.along W.dw) (∑ a, W.p a * c a) = -∑ a, W.p a * c a := by
    have (j : Fin n) : br (W.dw j) (∑ a, W.p a * c a) = -(W.p j * ∑ a, W.p a * c a) := by
      simp [commutator_sum_right, bracket_mul₃, u.p, d]
    have z (j : Fin n) : br (W.q j) (∑ a, W.p a * c a) = 0 := by simp [commutator_sum_right, bracket_mul₃, q, commutator_swap (W.q _) (W.z _)]
    simp [along, sum_bracket, mul_bracket, this, z, ← mul_assoc, ← sum_mul, qp]
  have t : (∑ a, c a * W.dw a) • w = (∑ a, (W.dw a - W.along W.dw * W.p a) * c a) • w := by
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    rw [mul_eq_add_bracket (W.along _), b]
    simp only [mul_eq_add_bracket (W.dw _) (c _), d, ite_true, sum_add_distrib, sub_smul, add_smul, mul_smul, s.dw,
      sum_const, card_univ, Fintype.card_fin, smul_assoc, neg_smul, smul_comm (∑ a, W.p a * c a) (_ : ℂ), smul_sub]
    simp only [Nat.cast_smul_eq_nsmul, one_smul, smul_neg]
    abel
  rw [t]
  simp only [e, Finset.sum_smul, mul_smul]
  exact sum_mem fun a _ => sum_mem fun b _ =>
    Submodule.subset_span ⟨_, ⟨b, a, .inl rfl⟩, _, h.q b _ (k a w m), rfl⟩

theorem IsSource.theta_mem : W.theta • w ∈ order W.orderOneOperators N 1 := by
  have q (a b c) : br (W.q a) (W.γ b c) = 0 := by simp [commutator_gamma, commutator_swap (W.q _) (W.z _)]
  have key {u : Fin n → A} (k : ∀ a, ∑ l, W.γ l a * u l ∈ keeper A N) (z : ∀ a k, br (W.z a) (u k) = 0)
      (uq : ∀ a k, br (u k) (W.q a) = 0) (d : ∀ j k, br (W.dw j) (u k) = 0) :
      (∑ k, u k * ∑ i, W.p i * W.d (.g i k)) • w ∈ order W.evens N 1 := by
    rw [← W.contraction u _ z]
    simp only [← rowDifferential_eq_sum]
    refine s.sum_mul_dw_smul_mem_span h m k (by simp [commutator_sum_right, bracket_mul₃, q, commutator_swap (W.q _) (u _), uq]) fun j a => ?_
    simp only [commutator_sum_right, bracket_mul₃, d, commutator_dw_gamma]
    split_ifs <;> simp [mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  rw [theta, add_smul]
  refine add_mem ?_ (order_mono Set.subset_union_left le_rfl 1
    (key h.e (by simp) (by simp) (by simp [Weyl.dw, T, sum_bracket, mul_bracket])))
  have c (i) : ∑ k, W.z (.α k) * W.d (.g i k) ∈ keeper A N := by
    rw [← W.contraction _ _ (by simp)]
    exact sum_mem fun a _ => mul_mem (h.β a) (h.T i a)
  have r := W.isRow_dp.reduce (fun a b => .inr ⟨a, b, .inl rfl⟩) h c m
  rw [sub_smul] at r
  refine (Submodule.sub_mem_iff_left _ ?_).1 r
  have e : ∑ i, W.p i * ∑ k, W.z (.α k) * W.d (.g i k) = ∑ k, W.z (.α k) * ∑ i, W.p i * W.d (.g i k) := by
    simp only [mul_sum, (commutator_eq_zero_iff_commute.1 (W.zz (.p _) (.α _))).left_comm]
    exact sum_comm
  rw [e, mul_smul]
  refine order_mono Set.subset_union_left le_rfl 1 (keeps_of_signed (x := W.along W.dp)
    (sum_mem fun a _ => mul_mem (h.q a) (h.ψ a)) (fun y l => .inl (commutator_eq_zero_iff_commute.1 ?_).symm) 1 _
    (key h.β (by simp) (by simp) (by simp [Weyl.dw, T, sum_bracket, mul_bracket])))
  have d (a) : br y (W.dp a) = 0 := by
    obtain ⟨i, j, rfl | rfl⟩ := l <;> simp [cross, dp, Weyl.dw, Weyl.dσ, T, sub_bracket, sum_bracket, mul_bracket]
  simp [along, commutator_sum_right, bracket_mul₃, W.orderOneOperators_q y (.inl l), d]

theorem IsSource.del_mem : W.del • w ∈ order W.orderOneOperators N 1 := by
  have q (a b c) : br (W.q a) (W.γ b c) = 0 := by simp [commutator_gamma, commutator_swap (W.q _) (W.z _)]
  have r₁ {c} (k) := W.isRow_dp.reduce (c := c) (fun a b => .inr ⟨a, b, .inl rfl⟩) h k m
  have r₂ {c} (k) := W.isRow_dσ.reduce (c := c) (fun a b => .inl ⟨a, b, .inr rfl⟩) h k m
  have r₃ {c} (k) := W.isRow_ισ.reduce (c := c) (fun a b => .inr ⟨a, b, .inr rfl⟩) h k m
  have qe (a b) : br (W.q a) (W.e b) = 0 := by simp [e, commutator_sum_right, bracket_mul₃, q, commutator_swap (W.q _) (W.ψ _)]
  have de (a b) : br (W.dσ a) (W.e b) = 0 := by simp [e, Weyl.dσ, commutator_sum_right, bracket_mul₃, sum_bracket, mul_bracket]
  rw [del, add_smul]
  refine add_mem ?_ ?_
  swap
  · have c : Commute (W.along W.dσ) (∑ a, W.p a * W.e a) := commutator_eq_zero_iff_commute.1 (by
      simp [along, commutator_sum_right, bracket_mul₃, sum_bracket, mul_bracket, qe, de, W.isRow_dσ.p, commutator_swap (W.q _) (W.z _)])
    have := r₂ h.e
    rw [sub_smul, c.eq, mul_smul, s.dσ, smul_zero, sub_zero] at this
    rw [← W.contraction _ _ (by simp)]
    simpa only [(commutator_eq_zero_iff_commute.1 (de _ _)).eq] using! this
  have k : W.along W.dp ∈ keeper A (order W.orderOneOperators N 1) := by
    refine sum_mem fun a _ => mul_mem (h.parabolic.q_preserves_order 1 a) (keeps_of_signed (h.ψ a) ?_ 1)
    refine W.orderOneOperators_cases (fun i j => .inl (commutator_eq_zero_iff_commute.1 ?_).symm) (fun i j => .inl (commutator_eq_zero_iff_commute.1 ?_).symm)
      (fun i j => .inr ?_) fun i j => .inr ?_
    · simp [cross, Weyl.dw, T, sub_bracket, sum_bracket, mul_bracket]
    · simp [cross, Weyl.dσ, sub_bracket, sum_bracket, mul_bracket]
    · exact (W.mul_cross (-1) 0 (by simp) (fun b => by simp [dp, W.ψψ (.inl a)]) i j).trans (neg_one_smul _ _)
    · exact (W.mul_cross (-1) 0 (by simp) (fun b => by
        simpa using W.mul_ισ (x := W.ψ (.inl a)) (by simp) (by simp [ιψ]) b) i j).trans (neg_one_smul _ _)
  have sq : W.along W.dp * W.along W.dp = 0 := by
    refine eq_zero_of_neg ?_
    simp only [along, dp, sum_mul_sum, ← sum_neg_distrib, (commutator_eq_zero_iff_commute.1 (W.ψq _ _)).mul_mul_mul_comm]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [W.ψψ, mul_neg, (commutator_eq_zero_iff_commute.1 (W.qq b a)).eq]
  have b₁ : W.along W.dσ * ∑ a, W.p a * W.β a = (∑ a, W.p a * W.β a) * W.along W.dσ + 1 := by
    have x (a b) : br (W.dσ a) (W.β b) = if a = b then 1 else 0 := by rw [br, dσ_β]; abel
    have y (a b) : br (W.q a) (W.β b) = 0 := by simp [β, commutator_sum_right, bracket_mul₃, q, commutator_swap (W.q _) (W.z _)]
    rw [mul_eq_add_bracket]
    simp [along, commutator_sum_right, bracket_mul₃, sum_bracket, mul_bracket, x, y, W.isRow_dσ.p, commutator_swap (W.q _) (W.z _), W.pq, qp]
  have b₂ : W.along W.ισ * ∑ a, W.p a * W.e a = 1 - (∑ a, W.p a * W.e a) * W.along W.ισ := by
    have x (a) : W.ισ a * ∑ b, W.p b * W.e b = W.p a - (∑ b, W.p b * W.e b) * W.ισ a := by
      simp [mul_sum, sum_mul, mul_assoc, ισ_e, mul_sub, (commutator_eq_zero_iff_commute.1 (W.isRow_ισ.p _ _)).left_comm]
    have y (a) : Commute (W.q a) (∑ b, W.p b * W.e b) :=
      commutator_eq_zero_iff_commute.1 (by simp [commutator_sum_right, bracket_mul₃, qe, commutator_swap (W.q _) (W.z _)])
    rw [along, sum_mul, mul_sum]
    simp only [mul_assoc, x, mul_sub, sum_sub_distrib, qp, (y _).left_comm]
  have u : (∑ a, W.p a * W.d (.p a) + W.along W.dp * W.ιp) • w ∈ order W.orderOneOperators N 1 := by
    have z := s.eu
    simp only [Weyl.eu, ← sum_sub_distrib, L_sub_E] at z
    simp only [sum_add_distrib, sum_sub_distrib, add_smul, sub_smul] at z
    convert sub_mem (sub_mem (r₂ h.β) (r₃ h.e)) (r₁ h.ι) using 1
    simp only [b₁, b₂, add_smul, sub_smul, mul_smul, s.dσ, s.ισ, smul_zero, one_smul, ιp, dp]
    linear_combination (norm := abel) z
  have v := k _ u
  rw [← mul_smul, mul_add, ← mul_assoc, sq, zero_mul, add_zero] at v
  simpa [sub_smul, dp] using add_mem (r₁ h.dp) v

end FormsAsCovers.Infinity.Capelli.Weyl
