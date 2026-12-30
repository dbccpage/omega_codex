import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.TeichmullerMap
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Basic

open Filter Topology WittVector

noncomputable section
namespace ArtinSoluble.P.Bdry
open Phase
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] {B : Boundary p C}
  {x y : WittVector p B.T} {n k i : ℕ}

theorem q0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 pR0
theorem q1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ pR
theorem tendsto_inv_prime_pow_zero₃ : Tendsto (fun k : ℕ => (p : ℝ)⁻¹ ^ k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1
theorem qle (h : i ≤ k) : (p : ℝ)⁻¹ ^ k ≤ (p : ℝ)⁻¹ ^ i := pow_le_pow_of_le_one q0.le q1.le h

def unitBall (K : Type) [NormedCommRing K] [NormOneClass K] [IsUltrametricDist K] : Subring K where
  carrier := {a | ‖a‖ ≤ 1}
  mul_mem' a b := nmul a b
  one_mem' := norm_one.le
  add_mem' a b := norm_add_le_of_le_ultrametric₄ a b
  zero_mem' := by simp
  neg_mem' := by simp

theorem root_pow (k : ℕ) (a : B.T) : (iterateFrobeniusEquiv B.T p k).symm a ^ p ^ k = a :=
  (iterateFrobeniusEquiv B.T p k).apply_symm_apply a
theorem digit_pow (x : WittVector p B.T) (i : ℕ) : B.digit x i ^ p ^ i = x.coeff i := root_pow _ _
theorem digit_eq {a : B.T} : B.digit x i = a ↔ x.coeff i = a ^ p ^ i := (iterateFrobeniusEquiv B.T p i).symm_apply_eq
@[simp] theorem digit_zero : B.digit 0 i = 0 := by simp [Boundary.digit]
theorem digit_nil : B.digit x 0 = constantCoeff x := digit_eq.2 (by simp)

theorem dvd_iff : (p : WittVector p B.T) ^ k ∣ x - y ↔ ∀ i < k, B.digit x i = B.digit y i := by
  simp only [← Ideal.mem_span_singleton, mem_span_p_pow_iff_le_coeff_eq_zero, ← le_coeff_eq_iff_le_sub_coeff_eq_zero,
    Boundary.digit, EmbeddingLike.apply_eq_iff_eq]

theorem digit_mon (a : B.T) : B.digit (teichmuller p a * p ^ k) i = if i = k then a else 0 := digit_eq.2 <| by
  split_ifs with h
  · rw [h, teichmuller_mul_pow_coeff]
  · rw [teichmuller_mul_pow_coeff_of_ne _ h, zero_pow (NeZero.ne _)]

theorem digit_ser (a : ℕ → B.T) :
    B.digit (∑ j ∈ .range k, teichmuller p (a j) * p ^ j) i = if i < k then a i else 0 := by
  rw [Boundary.digit, sum_coeff_eq_coeff_sum, map_sum]
  · exact (Finset.sum_congr rfl fun j _ => digit_mon (a j)).trans (by simp)
  · intro n
    have : ∀ r, (teichmuller p (a r) * p ^ r).coeff n ≠ 0 → n = r := fun r => not_imp_comm.1 (teichmuller_mul_pow_coeff_of_ne _)
    exact ⟨fun r s => Subtype.ext ((this r r.2.2).symm.trans (this s s.2.2))⟩

theorem digit_ext (h : ∀ i, B.digit x i = B.digit y i) : x = y := WittVector.ext fun i => by rw [← digit_pow, h, digit_pow]

theorem digit_tail (x : WittVector p B.T) :
    B.digit (x - ∑ j ∈ .range k, teichmuller p (B.digit x j) * p ^ j) i = if k ≤ i then B.digit x i else 0 := by
  have : ∑ j ∈ .range k, teichmuller p (B.digit x j) * p ^ j = init k x := digit_ext fun i => by
    rw [digit_ser]; split_ifs with h <;> simp [Boundary.digit, init, select, coeff_mk, h]
  rw [this, sub_eq_of_eq_add' (init_add_tail x k).symm]
  split_ifs with h <;> simp [Boundary.digit, tail, select, coeff_mk, h]

theorem digit_teichmuller_mul (c : B.T) : B.digit (teichmuller p c * x) i = c * B.digit x i := by
  have := ((dvd_iff (k := i + 1) (y := x)).2 fun j h => (digit_ser (B.digit x)).trans (if_pos h)).mul_left (teichmuller p c)
  simp only [mul_sub, Finset.mul_sum, ← mul_assoc, ← map_mul] at this
  rw [← dvd_iff.1 this i i.lt_succ_self, digit_ser, if_pos i.lt_succ_self]

theorem digit_p_zero : B.digit (x * p) 0 = 0 := digit_eq.2 (by simp [mul_charP_coeff_zero])
theorem digit_p_succ : B.digit (x * p) (i + 1) = B.digit x i := digit_eq.2 (by rw [mul_charP_coeff_succ, pow_succ, pow_mul, digit_pow])

theorem exists_shift (x : WittVector p B.T) : ∃ y, x = teichmuller p (B.digit x 0) + y * p ∧ ∀ i, B.digit y i = B.digit x (i + 1) := by
  have h : ∀ i, B.digit (mk p fun i => B.digit x (i + 1) ^ p ^ i) i = B.digit x (i + 1) := fun i => digit_eq.2 rfl
  refine ⟨_, eq_add_of_sub_eq' (digit_ext fun i => ?_), h⟩
  have := digit_tail (k := 1) (i := i) x
  cases i <;> simpa [digit_p_zero, digit_p_succ, h] using this

theorem norm_tm_le_one_iff {a : B.T} : ‖B.tm n a‖ ≤ 1 ↔ ‖a‖ ≤ 1 := by
  rw [← B.norm_teichmuller_pow n a, pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)]
theorem root_le_one {a : B.T} : ‖(iterateFrobeniusEquiv B.T p k).symm a‖ ≤ 1 ↔ ‖a‖ ≤ 1 := by
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ k)), ← norm_pow, root_pow]

def psum (n k : ℕ) (x : WittVector p B.T) : C := ∑ i ∈ .range (k + 1), (p : C) ^ i * B.tm n (B.digit x i)

theorem carry_one (hx : ∀ i ≤ k, ‖B.tm n (B.digit x i)‖ ≤ 1) (hy : ∀ i ≤ k, ‖B.tm n (B.digit y i)‖ ≤ 1) :
    ‖B.tm n (B.digit (x - y) k)‖ ≤ 1 ∧ ‖psum n k (x - y) - (psum n k x - psum n k y)‖ ≤ (p : ℝ)⁻¹ ^ k := by
  have := B.ultraC
  have lift : ∀ x : WittVector p B.T, (∀ i ≤ k, ‖B.tm n (B.digit x i)‖ ≤ 1) →
      ∃ X, (p : WittVector p B.T) ^ (k + 1) ∣ x - WittVector.map (unitBall B.T).subtype X := fun x h =>
    ⟨mk p fun i => if l : i ≤ k then ⟨x.coeff i, root_le_one.1 (norm_tm_le_one_iff.1 (h i l))⟩ else 0,
      dvd_iff.2 fun i l => by simp [Boundary.digit, coeff_mk, Nat.le_of_lt_succ l]⟩
  obtain ⟨X, hX⟩ := lift x hx
  obtain ⟨Y, hY⟩ := lift y hy
  have hZ := hX.sub hY
  rw [sub_sub_sub_comm, ← map_sub] at hZ
  refine ⟨by rw [dvd_iff.1 hZ k k.lt_succ_self]; exact norm_tm_le_one_iff.2 (root_le_one.2 ((X - Y).coeff k).2), ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : unitBall B.T →* unitBall C, ∀ a, (g a : C) = B.tm n ((iterateFrobeniusEquiv B.T p k).symm a) :=
    ⟨⟨⟨fun a => ⟨_, (norm_tm_le_one_iff (n := n)).2 ((root_le_one (k := k)).2 a.2)⟩, Subtype.ext (by simp)⟩, fun a b => Subtype.ext (by simp)⟩, fun _ => rfl⟩
  have p0 : (p : C) ≠ 0 := norm_pos_iff.1 (B.norm_prime_eq_inv₈ ▸ q0)
  let g' := RingHom.mk' ((Ideal.Quotient.mk (Ideal.span {(p : unitBall C)})).toMonoidHom.comp g) fun a b => by
    refine Eq.trans (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨⟨((g (a + b) : C) - (g a + g b)) / p, ?_⟩,
      Subtype.ext (div_mul_cancel₀ _ p0)⟩)) (map_add (Ideal.Quotient.mk _) (g a) (g b))
    show ‖_‖ ≤ 1
    rw [norm_div, B.norm_prime_eq_inv₈, div_le_one q0, hg, hg, hg, Subring.coe_add, map_add]
    exact (B.teich n).add' (root_le_one.2 a.2) (root_le_one.2 b.2)
  have key : ∀ {x X}, (p : WittVector p B.T) ^ (k + 1) ∣ x - WittVector.map (unitBall B.T).subtype X → ∃ s : unitBall C,
      (s : C) = psum n k x ∧ ghostComponentModPPow k (WittVector.map g' X) = Ideal.Quotient.mk _ s := fun {x X} h => by
    refine ⟨_, ?_, ghostComponentModPPow_map_mk k (mk p fun i => g (X.coeff i))⟩
    rw [ghostComponent_apply, aeval_wittPolynomial]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [dvd_iff.1 h i hi, coeff_mk, hg, ← map_pow, digit_eq.2]
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (by omega), root_pow]; rfl
  obtain ⟨a, ha, ea⟩ := key hX; obtain ⟨b, hb, eb⟩ := key hY; obtain ⟨c, hc, ec⟩ := key hZ
  rw [map_sub, map_sub, ea, eb, ← map_sub, eq_comm, Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ec
  obtain ⟨d, hd⟩ := ec
  have := congrArg Subtype.val hd
  push_cast at this
  rw [← ha, ← hb, ← hc, ← this]
  exact nmul d.2 (by rw [norm_pow, B.norm_prime_eq_inv₈]; exact qle k.le_succ)

def WeightedDigitsLe (n k : ℕ) (M : ℝ) (x : WittVector p B.T) : Prop := ∀ i ≤ k, (p : ℝ)⁻¹ ^ k * ‖B.tm n (B.digit x i)‖ ≤ M

theorem term_eq : B.term n x i = (p : ℝ)⁻¹ ^ i * ‖B.tm n (B.digit x i)‖ := by rw [B.teichmuller_apply, B.norm_sharp]; rfl

theorem carry {M : ℝ} (hx : WeightedDigitsLe n k M x) (hy : WeightedDigitsLe n k M y) :
    B.term n (x - y) k ≤ M ∧ ‖psum n k (x - y) - (psum n k x - psum n k y)‖ ≤ M := by
  obtain ⟨c, hc, mx⟩ := Set.exists_max_image _ (fun c => ‖B.tm n c‖)
    (((Set.finite_Iic k).image (B.digit x)).union ((Set.finite_Iic k).image (B.digit y))) ⟨_, .inl ⟨k, le_refl k, rfl⟩⟩
  have hM : (p : ℝ)⁻¹ ^ k * ‖B.tm n c‖ ≤ M := by
    obtain ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩ := hc
    exacts [hx i h, hy i h]
  have a := fun i (h : i ≤ k) => mx _ (.inl ⟨i, h, rfl⟩)
  have b := fun i (h : i ≤ k) => mx _ (.inr ⟨i, h, rfl⟩)
  clear mx hc hx hy
  obtain rfl | c0 := eq_or_ne c 0
  · simp only [map_zero, norm_zero, norm_le_zero_iff, map_eq_zero, mul_zero, ← Nat.lt_succ_iff] at a b hM
    have d := (dvd_iff (x := x - y) (y := 0) (k := k + 1)).1 (by rw [sub_zero]; exact dvd_iff.2 fun i h => by rw [a i h, b i h])
    simp only [digit_zero] at d
    have z : ∀ {x}, (∀ i < k + 1, B.digit x i = 0) → psum n k x = 0 := fun h =>
      Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.1 hi)]
    simp [term_eq, z a, z b, z d, d k k.lt_succ_self, hM]
  obtain ⟨x, rfl⟩ := (c0.isUnit.map (teichmuller p)).dvd (a := x)
  obtain ⟨y, rfl⟩ := (c0.isUnit.map (teichmuller p)).dvd (a := y)
  have pos : 0 < ‖B.tm n c‖ := by simpa using c0
  simp only [digit_teichmuller_mul, map_mul, norm_mul, mul_le_iff_le_one_right pos] at a b
  obtain ⟨h1, h2⟩ := carry_one a b
  have e : ∀ x, psum n k (teichmuller p c * x) = psum n k x * B.tm n c := fun x => by
    simp only [psum, Finset.sum_mul, digit_teichmuller_mul, mul_comm c, map_mul, mul_assoc]
  rw [← mul_sub, e, e, e, ← sub_mul, ← sub_mul, norm_mul, term_eq, digit_teichmuller_mul, map_mul, norm_mul, ← mul_assoc]
  exact ⟨(mul_le_of_le_one_right (by positivity) h1).trans hM, le_trans (by gcongr) hM⟩

end ArtinSoluble.P.Bdry
