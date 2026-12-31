import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.HodgeTateWeights.CuspidalHomomorphismForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.CohomologyVanishing

namespace AbsoluteGrothendieck.NodalDataConverse.HodgeTateWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)}
variable {F : Type} [Group F] [TopologicalSpace F] {ρ : H0 →* MulAut F}
  {ι : Type} [Fintype ι] {e : ι → (⊤ : Subgroup F)} {π : ι → F → ℤ_[p]} {S : Set F}

theorem killing_homs_le_span_twist_invariants (hR : ht_Rep e π) (hinv : ∀ φ ∈ ht_K p S, ∀ (σ : H0) (z : F), φ (iso0_t (ρ σ z)) = φ (iso0_t z)) :
    ht_K p S ≤ Submodule.span ℂ_[p] {g | g ∈ ht_K p S ∧ ∀ σ : H0, ht_tw ρ σ g = g} := by
  have hle : ht_K p S ≤ _ := le_trans (fun φ hφ => hφ.1) (ht_fd hR)
  have := FiniteDimensional.span_of_finite ℂ_[p]
    (Set.finite_range fun j => fun u : (⊤ : Subgroup F) => (rankOneBaseCp p).ι (π j u))
  obtain ⟨m, f, k, hk, -, hsp⟩ := AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra.stableSubspaceWeightBasis_holds p (⊤ : Subgroup F) (fun _ => id) H0 {0} (ht_K p S)
    (Submodule.finiteDimensional_of_le hle)
    (hle.trans (Submodule.span_mono (by
      rintro _ ⟨j, rfl⟩
      exact ⟨0, rfl, fun σ _ y => by rw [chiPow_zero, one_mul, padicInertia_smul_iota]; rfl⟩)))
    (fun σ _ φ hφ => ⟨ht_smul_hom hφ.1 _, fun d hd => by
      change σ⁻¹ • φ (iso0_t d) = 0
      rw [hφ.2 d hd, ht_zeroFirstPair]⟩)
  refine hsp.ge.trans (Submodule.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  have hi : f i ∈ ht_K p S := hsp.le (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨hi, fun σ => funext fun y => ?_⟩
  have h := (hk i).2 _ (H0.inv_mem σ.2) y
  rw [(hk i).1, chiPow_zero, one_mul] at h
  change (σ : padicInertiaSubgroup p)⁻¹ • f i (iso0_t (ρ σ y)) = _
  rw [hinv _ hi]
  exact h.symm

theorem ht_chi_mul (σ τ : padicInertiaSubgroup p) : cyclotomicCharPow p (σ * τ) 1 = cyclotomicCharPow p σ 1 * cyclotomicCharPow p τ 1 := by
  simp only [cyclotomicCharPow, zpow_one, map_mul, Units.val_mul]

theorem ht_lift (hp : p ≠ 2) (hH : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hA : isJointlyContinuousAction p H0 F ρ) (hR : ht_Rep e π)
    (hinv : ∀ φ ∈ ht_K p S, ∀ (σ : H0) (z : F), φ (iso0_t (ρ σ z)) = φ (iso0_t z))
    {φ : (⊤ : Subgroup F) → ℂ_[p]} (hφ : isContinuousHomToCp p ⊤ φ)
    (h1 : ∀ (σ : H0), ∀ d ∈ S, φ (iso0_t (ρ σ d)) = cyclotomicCharPow p σ 1 * (σ : padicInertiaSubgroup p) • φ (iso0_t d)) :
    ∃ g ∈ ht_K p S, ∀ σ : H0, ht_tw ρ σ (φ - g) = cyclotomicCharPow p σ 1 • (φ - g) := by
  classical
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  let D : H0 → (⊤ : Subgroup F) → ℂ_[p] := fun σ u =>
    cyclotomicCharPow p σ 1 * (σ : padicInertiaSubgroup p) • φ u - φ (iso0_t (ρ σ u))
  have hD : ∀ σ, D σ ∈ ht_K p S := fun σ =>
    ⟨(ContinuousPadicComplexHoms p ⊤).sub_mem ((ContinuousPadicComplexHoms p ⊤).smul_mem (cyclotomicCharPow p σ 1) (ht_smul_hom hφ (σ : padicInertiaSubgroup p)))
      (ht_rho_hom hA hφ σ), fun d hd => sub_eq_zero.2 (h1 σ d hd).symm⟩
  have hy : ∀ u : (⊤ : Subgroup F), ∃ y : ℂ_[p], ∀ σ : H0,
      D σ u = cyclotomicCharPow p σ 1 * (σ : padicInertiaSubgroup p) • y - y := by
    intro u
    have hc : Continuous fun σ : H0 => D σ u := by
      refine Continuous.sub (Continuous.mul ?_ (((rankOneBaseCp p).orbit_cont _).comp continuous_subtype_val))
        (hφ.1.comp ((hA.comp (continuous_id.prodMk continuous_const)).subtype_mk _))
      simp only [cyclotomicCharPow, zpow_one]
      exact (rankOneBaseCp p).ι_cont.comp ((inertiaCyclotomicChar_cont (p := p)).comp continuous_subtype_val)
    obtain ⟨y, hy⟩ := AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.tate_twist_h1_cp_vanishes p H0 1 (fun σ => if h : σ ∈ H0 then D ⟨σ, h⟩ u else 0) hp3 hH
      one_ne_zero (by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hc.congr fun σ => ?_
        change _ = if h : (σ : padicInertiaSubgroup p) ∈ H0 then D ⟨σ, h⟩ u else 0
        rw [dif_pos σ.2]) (by
        intro σ hσ τ hτ
        rw [dif_pos hσ, dif_pos hτ, dif_pos (H0.mul_mem hσ hτ)]
        have h2 := hinv _ (hD ⟨σ, hσ⟩) ⟨τ, hτ⟩ u
        have h3 : ρ ⟨σ * τ, H0.mul_mem hσ hτ⟩ (u : F) = ρ ⟨σ, hσ⟩ (ρ ⟨τ, hτ⟩ u) := by
          rw [← MulAut.mul_apply, ← map_mul]
          rfl
        change cyclotomicCharPow p σ 1 * σ • φ (iso0_t (ρ ⟨τ, hτ⟩ u)) - φ (iso0_t (ρ ⟨σ, hσ⟩ (ρ ⟨τ, hτ⟩ u))) =
          cyclotomicCharPow p σ 1 * σ • φ u - φ (iso0_t (ρ ⟨σ, hσ⟩ u)) at h2
        change cyclotomicCharPow p (σ * τ) 1 * (σ * τ) • φ u - φ (iso0_t (ρ ⟨σ * τ, _⟩ u)) =
          (cyclotomicCharPow p σ 1 * σ • φ u - φ (iso0_t (ρ ⟨σ, hσ⟩ u))) + cyclotomicCharPow p σ 1 *
            σ • (cyclotomicCharPow p τ 1 * τ • φ u - φ (iso0_t (ρ ⟨τ, hτ⟩ u)))
        rw [h3, ht_chi_mul, inertia_mul_smul, inertia_smul_sub_Cp, padicInertia_smul_mul, ht_fix]
        linear_combination h2)
    exact ⟨y, fun σ => (dif_pos σ.2).symm.trans (hy σ σ.2)⟩
  choose y hy using hy
  let g : (⊤ : Subgroup F) → ℂ_[p] := fun u => ∑ j, y (e j) * (rankOneBaseCp p).ι (π j u)
  have hg : ∀ (σ : H0) u, D σ u = cyclotomicCharPow p σ 1 * (σ : padicInertiaSubgroup p) • g u - g u := by
    intro σ u
    rw [hR.2 _ (hD σ).1 u, padicInertia_smul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy, padicInertia_smul_mul, padicInertia_smul_iota]
    ring
  have hgK : g ∈ ht_K p S := ⟨ht_comb hR.1 _, fun d hd =>
    AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂.tate_eq_zero_of_weight_ne_zero p hp3 hH one_ne_zero fun σ hσ =>
      sub_eq_zero.1 ((hg ⟨σ, hσ⟩ _).symm.trans ((hD _).2 d hd))⟩
  refine ⟨g, hgK, fun σ => funext fun u => ?_⟩
  have h2 : cyclotomicCharPow p σ 1 * (σ : padicInertiaSubgroup p) • φ u - φ (iso0_t (ρ σ u)) = _ := hg σ u
  have h3 : φ (iso0_t (ρ σ u)) - g (iso0_t (ρ σ u)) =
      (σ : padicInertiaSubgroup p) • (cyclotomicCharPow p σ 1 * (φ u - g u)) := by
    rw [hinv g hgK, padicInertia_smul_mul, ht_fix, inertia_smul_sub_Cp]
    change _ - g u = _
    linear_combination -h2
  change (σ : padicInertiaSubgroup p)⁻¹ • (φ (iso0_t (ρ σ u)) - g (iso0_t (ρ σ u))) = _
  rw [h3, ht_sinv']
  rfl

end
end AbsoluteGrothendieck.NodalDataConverse.HodgeTateWeights₂
