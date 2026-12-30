import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.Equivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.FamilyStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.CompatibleFamily

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ]

theorem lm_C_add {C : Φ → Φ → ℤ_[p]} (hC : isContinuousCrossedHomToFun p C) {W : Subgroup Φ} [W.Normal]
    (hW : ∀ z q : Φ, ∀ v ∈ W, C z (q * v) = C z q) {u : Φ} (hu : u ∈ W) (z : Φ) : C (u * z) 1 = C u 1 + C z 1 := by
  rw [hC.2, left_invariant_of_right_invariant_of_normal p (hW z) u⁻¹ (W.inv_mem hu)]

theorem lm_C_conj {C : Φ → Φ → ℤ_[p]} (hC : isContinuousCrossedHomToFun p C) {W : Subgroup Φ} [W.Normal]
    (hW : ∀ z q : Φ, ∀ v ∈ W, C z (q * v) = C z q) {u : Φ} (hu : u ∈ W) (y : Φ) :
    C (y * u * y⁻¹) 1 = C u y⁻¹ := by
  have h1 := hC.2 1 1 1
  have h2 := hC.2 y y⁻¹ 1
  simp only [mul_one, inv_one, mul_inv_cancel] at h1 h2
  rw [hC.2, hC.2, mul_one, mul_one, mul_inv_rev, left_invariant_of_right_invariant_of_normal p (hW y⁻¹) u⁻¹ (W.inv_mem hu)]
  linear_combination -h1 - h2

variable {R : Subgroup Φ} {V : ℕ → Subgroup Φ} {L : Φ → (Φ → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]}

theorem exists_crossedHom_eq_on_cosetIndicator_sub (hG : functionalsComeFromCrossedHoms p R V L) (i : ℕ) [(V i).Normal] (y : Φ) :
    ∃ C : Φ → Φ → ℤ_[p], isContinuousCrossedHomToFun p C ∧ (∀ z q : Φ, ∀ v ∈ V i, C z (q * v) = C z q) ∧
      ∀ r ∈ R, ∀ q : Φ, C r q⁻¹ = L r fun t : Φ => (cosetIndicator₂ p (V i) y - cosetIndicator₂ p (V i) 1) (q * t) := by
  obtain ⟨C, c1, c2, c3⟩ := hG i y⁻¹
  refine ⟨C, c1, c2, fun r hr q => (c3 r hr _).trans (congrArg _ (funext fun t => ?_))⟩
  rw [← mul_inv_rev, cosetIndicator_inv, cosetIndicator_inv, inv_inv, inv_one, Pi.sub_apply]

theorem lm_dif_mem (hT : IsCofinalOpenNormalTower R V) (hG : functionalsComeFromCrossedHoms p R V L) (i : ℕ) (y : Φ) :
    cosetIndicator₂ p (V i) y - cosetIndicator₂ p (V i) 1 ∈ equivarianceSubmodule p R L := by
  have := (hT.2.2.2.1 i).1
  have hle := (hT.2.2.2.1 i).2.2.2
  obtain ⟨C, c1, c2, c3⟩ := exists_crossedHom_eq_on_cosetIndicator_sub p hG i y
  have c4 : ∀ r ∈ R, L r (cosetIndicator₂ p (V i) y - cosetIndicator₂ p (V i) 1) = C r 1 := fun r hr => by
    have := c3 r hr 1
    simp only [inv_one, one_mul] at this
    exact this.symm
  refine ⟨(c1.1 1).continuousOn.congr c4, fun r hr r' hr' => ?_, fun z r hr => ?_⟩
  · rw [c4 r hr, c4 r' hr', c4 _ (R.mul_mem hr hr'), lm_C_add p c1 c2 (hle hr)]
  · rw [c4 _ (hT.1.conj_mem r hr z), lm_C_conj p c1 c2 (hle hr), c3 r hr]
end

theorem lm_out : lm_Out p := by
  intro Φ _ _ _ _ _ _ R V L hP hT hV hG
  have hU := hT.2.2.2.1
  have hd : ∀ i : ℕ, p ∣ Nat.card (V i ⧸ (V (i + 1)).subgroupOf (V i)) := fun i => by
    obtain ⟨a, ha⟩ := hP _ (hU (i + 1)).2.1 (hU (i + 1)).1
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Fact.out).1 (ha ▸ Subgroup.relIndex_dvd_index_of_le (hU i).2.2.1)
    change p ∣ (V (i + 1)).relIndex (V i)
    rw [hb]
    refine dvd_pow_self p fun h => hV i (le_antisymm (hU i).2.2.1 (Subgroup.relIndex_eq_one.1 ?_))
    rw [hb, h, pow_zero]
  have hf : ∀ i : ℕ, Fintype (V i ⧸ (V (i + 1)).subgroupOf (V i)) := fun i =>
    have := Subgroup.quotient_finite_of_isOpen' (V i) ((V (i + 1)).subgroupOf (V i)) (hU i).2.1
      ((hU (i + 1)).2.1.preimage continuous_subtype_val)
    Fintype.ofFinite _
  have ap : ∀ (n i : ℕ) (q : Φ), ∃ f ∈ equivarianceSubmodule p R L, ∃ e : Φ → ℤ_[p],
      cosetIndicator₂ p (V i) q = f + (p : ℤ_[p]) ^ n • e := by
    intro n
    induction n with
    | zero => exact fun i q => ⟨0, zero_mem _, cosetIndicator₂ p (V i) q, by simp⟩
    | succ n ih =>
      intro i q
      obtain ⟨f, hf', e, he⟩ := ih (i + 1) 1
      obtain ⟨m, hm⟩ := hd i
      refine ⟨_ + ((p * m : ℕ) : ℤ_[p]) • f, add_mem (sum_mem (t := Finset.univ)
        fun (u : V i ⧸ (V (i + 1)).subgroupOf (V i)) _ => lm_dif_mem p hT hG (i + 1) (q * (u.out : Φ)))
        (Submodule.smul_mem _ _ hf'), (m : ℤ_[p]) • e, ?_⟩
      rw [Finset.sum_sub_distrib, ← cosetIndicator_eq_sum p (hU i).2.2.1, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hm, he, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
      push_cast
      module
  have hS : ∀ (i : ℕ) (q : Φ), cosetIndicator₂ p (V i) q ∈ equivarianceSubmodule p R L := fun i q => mem_Sb_of_approx_mod_prime_pow p fun n => ap n i q
  have he : ∀ (i : ℕ) (y : Φ), ∀ r ∈ R, ∀ q : Φ,
      L (y * r * y⁻¹) (cosetIndicator₂ p (V i) q) = L r (cosetIndicator₂ p (V i) (y⁻¹ * q)) := fun i y r hr q =>
    ((hS i q).2.2 y r hr).trans (congrArg _ (funext fun t => cosetIndicator_congr p (by rw [mul_inv_rev, mul_assoc])))
  refine ⟨lm_fam p (la := fun i r q => L r (cosetIndicator₂ p (V i) q)) ⟨fun i r q v hv => ?_, fun i r _ q => ?_,
    fun i q => (hS i q).1, fun i r hr r' hr' q => (hS i q).2.1 r hr r' hr', he⟩, fun i y => ?_⟩
  · exact congrArg _ (funext fun t => cosetIndicator_congr p (by rw [← mul_assoc]; exact (V i).mul_mem_cancel_right hv))
  · beta_reduce
    rw [finsum_eq_sum_of_fintype, ← map_sum, ← cosetIndicator_eq_sum p (hU i).2.2.1]
  · have := (hU i).1
    obtain ⟨C, c1, c2, c3⟩ := exists_crossedHom_eq_on_cosetIndicator_sub p hG i y⁻¹
    refine ⟨fun z => C z 1, ⟨(c1.1 1).continuousOn, fun u hu z _ => lm_C_add p c1 c2 hu z⟩, fun r hr => ?_⟩
    have := c3 r hr 1
    simp only [inv_one, one_mul] at this
    beta_reduce
    rw [he i y r hr, mul_one, ← map_sub]
    exact this

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
