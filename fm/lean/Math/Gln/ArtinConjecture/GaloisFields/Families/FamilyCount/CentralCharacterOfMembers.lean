import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.Equivalence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

theorem membersShareCentralCharacter_holds : ArtinGalois.AutomorphicHeckeAnalysis.MembersShareCentralCharacter := by
  intro pr k _ _ hk Tw e t f f' ω ω' hm hm' hc hc'
  have hsat : ∀ᶠ u in Filter.cofinite, ∃ a, RamanujanSelberg.Sat u f.φ a ∧ RamanujanSelberg.Sat u f'.φ a := by
    filter_upwards [Tw.S.finite_toSet.eventually_cofinite_notMem] with u hu
    exact ⟨t ⟨u, hu⟩, hm.2.2.1 ⟨u, hu⟩, hm'.2.2.1 ⟨u, hu⟩⟩
  have hn : f.n = f'.n := (member_n hm).trans (member_n hm').symm
  obtain ⟨n1, p1, φ1, c1⟩ := f
  obtain ⟨n2, p2, φ2, c2⟩ := f'
  simp only at hn hsat hc hc'
  subst hn
  obtain ⟨g0, h0⟩ := Function.ne_iff.1 c1.ne
  obtain ⟨g1, h1⟩ := Function.ne_iff.1 c2.ne
  have h0' : φ1 g0 ≠ 0 := h0
  have h1' : φ2 g1 ≠ 0 := h1
  funext z
  have hz0 : φ1 (RamanujanSelberg.blockScalarDiagonal n1 z * g0) = ω z * φ1 g0 := hc z g0
  have hz1 : φ2 (RamanujanSelberg.blockScalarDiagonal n1 z * g1) = ω' z * φ2 g1 := hc' z g1
  have e1 : ω z = ArtinGaloisProofs.F8B_cen.cc φ1 g0 z := by
    rw [ArtinGaloisProofs.F8B_cen.cc, hz0, mul_div_cancel_right₀ _ h0']
  have e2 : ω' z = ArtinGaloisProofs.F8B_cen.cc φ2 g1 z := by
    rw [ArtinGaloisProofs.F8B_cen.cc, hz1, mul_div_cancel_right₀ _ h1']
  rw [e1, e2]
  exact ArtinGaloisProofs.F8B_cen.cc_eq c1 c2 h0' h1' hsat z

end ArtinGaloisProofs.FamilyCount
