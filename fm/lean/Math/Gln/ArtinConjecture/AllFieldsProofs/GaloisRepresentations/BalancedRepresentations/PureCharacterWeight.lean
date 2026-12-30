import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.CofiniteNormRelation
set_option autoImplicit false
noncomputable section
open ArtinAllFieldsProofs.Top DworkFamily.St ArtinAllFieldsProofs.P3_11 Filter ArtinAllFieldsLemmas.HeckeAvatarWeights

namespace ArtinAllFieldsLemmas.HeckeAvatarWeights

theorem weight_eq {q D s1 y : ℝ} (hq : 0 < q) {N a a1 : ℕ} (hN : 0 < N) (ha1 : 0 < a1)
    (hD : 0 ≤ D) (h1 : (q ^ s1) ^ N = D ^ a1) (hy : 0 ≤ y) (h : y ^ N = D ^ a) :
    y = q ^ ((a : ℝ) * (2 * s1 / a1) / 2) := by
  have e1 : D ^ a1 = q ^ (s1 * N) := by
    rw [← h1, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
  have eD : D = q ^ (s1 * N / a1) := by
    calc D = (D ^ a1) ^ ((a1 : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hD ha1.ne').symm
      _ = q ^ (s1 * N / a1) := by rw [e1, ← Real.rpow_mul hq.le, div_eq_mul_inv]
  have e2 : D ^ a = (q ^ ((a : ℝ) * (2 * s1 / a1) / 2)) ^ N := by
    rw [eD, ← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    congr 1
    field_simp
  exact (pow_left_inj₀ hy (by positivity) hN.ne').1 (h.trans e2)

end ArtinAllFieldsLemmas.HeckeAvatarWeights

theorem ArtinAllFieldsProofs.P3_11.balancedOfPadicAvatars_holds : ArtinAllFieldsProofs.P3_11.BalancedOfPadicAvatars := by
  unfold ArtinAllFieldsProofs.P3_11.BalancedOfPadicAvatars
  intro p _ ι K _ N r hr H c hc
  by_cases hex : ∃ (a : ℕ) (χ : AutomorphicRepresentationsGL.Hecke K), 0 < a ∧ χ.cusp.IsRegularAlgebraic ∧
      ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, (χ.cusp.loc v).Sph ∧ ∃ A : Multiset ℂ, A.card = N ∧
        (∀ j ∈ Finset.Icc 1 N, c v j = UnitaryTraceFormula.ev v N j A) ∧
        ∃ B ≤ A, B.card = a ∧ AutomorphicTensorProduct.sat (χ.cusp.loc v) = {((SymplecticTransfer.qv v : ℂ)) ^ ((a : ℂ) * ((N : ℂ) - 1) / 2) * B.prod}
  · obtain ⟨a1, χ1, ha1, hRA1, hyp1⟩ := hex
    obtain ⟨s1, hs1⟩ := pure χ1
    have R1 := rel ι K N r hr H c hc a1 χ1 ha1 hRA1 hyp1
    refine ⟨2 * s1 / a1, ?_⟩
    intro a ω ha h1 hRA hyp
    obtain ⟨χ, rfl⟩ := ModularityOverCMFields.NonintegralJNoCM.rk1 ω h1
    have R := rel ι K N r hr H c hc a χ ha hRA hyp
    filter_upwards [R, R1, hyp] with v hv hv1 hyv
    intro x hx
    rw [sat_eq χ v hyv.1, Multiset.mem_singleton] at hx
    subst hx
    rw [hs1 v] at hv1
    exact weight_eq (SymplecticTransfer.residueCard_pos₃ v) hv.1 ha1 (by positivity) hv1.2 (norm_nonneg _) hv.2
  · refine ⟨0, ?_⟩
    intro a ω ha h1 hRA hyp
    obtain ⟨χ, rfl⟩ := ModularityOverCMFields.NonintegralJNoCM.rk1 ω h1
    exact absurd ⟨a, χ, ha, hRA, hyp⟩ hex
