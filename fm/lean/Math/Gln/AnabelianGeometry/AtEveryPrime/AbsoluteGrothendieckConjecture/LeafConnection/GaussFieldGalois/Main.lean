import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.GaussFieldGalois.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TwistedTateBound.Representation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.GaussFieldGalois.SeparatingElements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantStatements

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.TA AbsoluteGrothendieck.L0 AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_le_tate_bound_atEveryPrime (hp3 : 2 ≤ p) (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (i : ℕ)
    (hi : 1 ≤ i) (r : ℕ) (ρ : H →* ((Fin r → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p])))
    (hρ : ∀ v, Continuous fun σ : H => ρ σ v) :
    ∃ cT : ℝ, ∀ U : Subgroup (padicInertiaSubgroup p), IsOpen (U : Set (padicInertiaSubgroup p)) → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ (o : ℂ_[p]) (ε : ℝ), (∀ σ : H, (σ : padicInertiaSubgroup p) ∈ U → (∀ v, ρ σ v - v ∈ pA p r ν) →
        ‖chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
        ‖chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ i * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • o - o‖ ≤ ε) →
      ‖o‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨cT, hcT⟩ := tateBoundTwisted_holds_atEveryPrime hp3 hi H hH r ρ hρ
  refine ⟨cT + 1, fun U hU => ?_⟩
  have : Finite (padicInertiaSubgroup p ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hV : IsOpen (U.normalCore : Set (padicInertiaSubgroup p)) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen hU))
  have hi0 : U.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hi1 : (0 : ℝ) < U.normalCore.index := by exact_mod_cast Nat.pos_of_ne_zero hi0
  obtain ⟨ν0, hν0⟩ := eventually_atTop.1 (eventually_exists_separating_element_atEveryPrime hp3 U.normalCore hV _ (inv_pos.2 hi1))
  refine ⟨ν0, fun ν hν o ε ho => ?_⟩
  have h := gl_red i (repCongrSubgroup ρ ν ⊓ cyclotomicCongrSubgroup ν) U.normalCore hi0
    ((p : ℝ) ^ ((U.normalCore.index : ℝ)⁻¹)) ((p : ℝ) ^ ((ν : ℝ) + cT)) ε
    (Real.one_le_rpow hp1.le (inv_pos.2 hi1).le) (by positivity)
    (fun τ h1 h2 => by
      obtain ⟨x, a, b, c⟩ := hν0 ν hν τ h1.2 h2
      exact ⟨x, fun σ h3 h4 => a σ h4 h3.2, b, c⟩)
    (fun t e ht => hcT ν t e fun σ h1 h2 => ht σ ⟨⟨σ.2, h1⟩, h2⟩) o (by
      rintro σ ⟨⟨h1, h2⟩, h3⟩ h4
      exact ho ⟨σ, h1⟩ (U.normalCore_le h4) (fun v l => (rho_dvd ν _).2 (h2 v l))
        ((padicIntToCp_sub_norm _).trans_le h3))
  rw [Real.rpow_inv_natCast_pow hp0.le hi0] at h
  rw [← add_assoc, Real.rpow_add hp0 _ 1, Real.rpow_one]
  linarith

theorem constantIndependentOfOpenSubgroup_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : ConstantIndependentOfOpenSubgroupAtEveryPrime p := by
  intro hp3 H hH w hw r ρ hρ
  obtain ⟨i, rfl | rfl⟩ := Int.eq_nat_or_neg w
  · simp only [zpow_natCast]
    exact norm_le_tate_bound_atEveryPrime hp3 H hH i (by omega) r ρ hρ
  · obtain ⟨cT, h⟩ := norm_le_tate_bound_atEveryPrime hp3 H hH i (by omega) r ρ hρ
    refine ⟨cT, fun U hU => ?_⟩
    obtain ⟨ν0, h⟩ := h U hU
    refine ⟨ν0, fun ν hν o ε ho => ?_⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    by_cases h0 : o = 0
    · have h1 : 0 ≤ ε := (norm_nonneg _).trans (ho 1 U.one_mem
        (fun v l => by simp) (by
          have e : chi p (((1 : H) : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = 1 := by simp [chi]
          rw [e, sub_self, norm_zero]; positivity))
      rw [h0, norm_zero]; positivity
    have hn : 0 < ‖o‖ := norm_pos_iff.2 h0
    have h2 := h ν hν o⁻¹ (ε * ‖o‖⁻¹ * ‖o‖⁻¹) fun σ a b c => by
      have h3 := ho σ a b c
      have h4 : ‖chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)‖ = 1 := padicIntToCp_norm (PadicInt.norm_units _)
      have h5 := norm_padicAbsGalois_smul ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) o
      have h6 : ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • o⁻¹ = (((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • o)⁻¹ :=
        map_inv₀ (galoisExtendCompletion _) o
      rw [zpow_neg, zpow_natCast] at h3
      rw [h6]
      generalize chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = x at h3 h4
      generalize ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • o = s at h3 h5
      have hx : x ≠ 0 := norm_pos_iff.1 (by rw [h4]; exact one_pos)
      have hs : s ≠ 0 := norm_pos_iff.1 (by rw [h5]; exact hn)
      have e : x ^ i * s⁻¹ - o⁻¹ = -(((x ^ i)⁻¹ * s - o) * s⁻¹ * o⁻¹ * x ^ i) := by
        field_simp
        ring
      rw [e, norm_neg, norm_mul, norm_mul, norm_mul, norm_pow, h4, one_pow, mul_one, norm_inv, norm_inv, h5]
      gcongr
    rw [norm_inv, ← mul_assoc, ← mul_assoc, le_mul_inv_iff₀ hn, inv_mul_cancel₀ hn.ne',
      le_mul_inv_iff₀ hn, one_mul] at h2
    exact h2

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois
