import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.ConjugateParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.RegularAlgebraic
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped NumberField Classical
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.F8B_rat

theorem self_mem_formSpace_of_isCuspForm {K : Type} [Field K] [NumberField K] {n : ℕ} {χ : RamanujanSelberg.G K n → ℂ} (hc : RamanujanSelberg.IsCuspForm χ)
    (hs : ArtinGalois.Aut.Sph χ) : χ ∈ ArtinGalois.Aut.SatakeSpan χ :=
  Submodule.subset_span ⟨hs, hc, Eventually.of_forall fun _ _ h => h⟩

end ArtinGaloisProofs.F8B_rat

theorem ArtinGalois.Fam.n_InRat_holds : ArtinGalois.Fam.N_InRat := by
  unfold ArtinGalois.Fam.N_InRat ArtinGalois.Fam.InRat
  intro hA hP hL hS B D φ hφ hpar τ
  have hTC : IsTotallyComplex D.K := ArtinGaloisProofs.l1c.isTotallyComplex_of_le₁₀ D.hEK
  have hN : 0 < D.N := by show 0 < B.p; rw [B.hp]; omega
  obtain ⟨-, -, ψ, hψS, hψC, hψ⟩ := hS D.K D.N φ hN hφ
  obtain ⟨π, hU, hLk⟩ := RamanujanSelberg.down D.K ⟨D.N, hN, ψ, hψC.1⟩
  have hloc : ∀ v a, RamanujanSelberg.Sat v ψ a → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = a := fun v a h =>
    (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds D.K D.N ψ π v hLk).1 a h
  obtain ⟨e, hE⟩ := RamanujanSelberg.exists_adelicModelComparison D.K D.N
  have h1 := ArtinGaloisProofs.FormToCuspidalRepresentation.mem_cuspidal_of_mem_spanOfForm e hE hN π hU ψ (by
    filter_upwards [hψC.2] with v ⟨a, ha⟩
    rw [(hloc v a ha).2]
    exact ha)
  have hsp : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan ψ := ArtinGaloisProofs.StepInfinitesimalCharacter.sp_eq hφ.2 hψC.2 (by
    filter_upwards [hφ.2] with v ⟨a0, ha0⟩ a
    have hψ0 := hψ v a0 ⟨φ, ArtinGaloisProofs.F8B_rat.self_mem_formSpace_of_isCuspForm hφ.1 hφ.2, hφ.1.ne, ha0⟩
    constructor
    · intro ha
      exact hψ v a ⟨φ, ArtinGaloisProofs.F8B_rat.self_mem_formSpace_of_isCuspForm hφ.1 hφ.2, hφ.1.ne, ha⟩
    · intro ha
      rwa [ArtinGaloisProofs.FormToCuspidalRepresentation.sat_uniq hψC.1.ne ha hψ0])
  have hRA : π.IsRegularAlgebraic := ArtinGaloisProofs.F8B_rat.regularAlgebraic_of_integral_exponents B.b D.N B.hp π (fun w hw P hP => by
    refine ArtinGaloisProofs.StepInfinitesimalCharacter.eq_parC_of_parC e hE h1 w hw P ?_
    unfold ArtinGalois.Aut.HasComplexLocalParameter at hP ⊢
    rwa [← hsp]) hpar
  obtain ⟨f, hfn, hfra, hfs⟩ := ArtinGaloisProofs.l1c.cusp_form hN π hU hRA
  have hfS : ArtinGalois.Aut.Sph f.φ := by
    filter_upwards [hψC.2] with v ⟨a, ha⟩
    exact ⟨_, hfs v (hloc v a ha).1⟩
  have hfsat : ∀ w a, ArtinGalois.Fam.SatAt w φ a → RamanujanSelberg.Sat w f.φ a := fun w a h => by
    obtain ⟨s1, s2⟩ := hloc w a (hψ w a h)
    have h3 := hfs w s1
    rwa [show AutomorphicTensorProduct.sat (π.loc w) = a from s2] at h3
  obtain ⟨f', hn', hf'S, hf'⟩ := ArtinGaloisProofs.F8B_rat.main' D hA hP hL f hfn hfS hfra τ
  obtain ⟨n', pos', φ', hc'⟩ := f'
  dsimp only at hn' hf'S hf'
  subst hn'
  exact ⟨φ', ⟨hc', hf'S⟩, fun w a h => ⟨a.map τ, ⟨φ', ArtinGaloisProofs.F8B_rat.self_mem_formSpace_of_isCuspForm hc' hf'S, hc'.ne, hf' w a (hfsat w a h)⟩,
    fun j => (ArtinGaloisProofs.l1c.esymm_map τ a j).symm⟩⟩
