import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicForms.TranslationConjugateLevel
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.ClosednessLevelReduction
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem main : ArtinGalois.HarmonicFormComparison.HarmClK → ArtinGalois.HarmonicFormComparison.HarmCl := by
  intro hK hP B D j wt V _ _ σ ρi hwt hext U Uw S f A hn hL hSph hreg hsat hne d hd i hi ω h hω
  obtain ⟨g, U', Uw', hg1, mU, hL', hint, hge⟩ := lev_conj D σ A hL
  have h1 : ∀ u ∈ U', g⁻¹ * u * g ∈ U := fun u hu => (mU u).1 hu
  have h2 : ∀ u ∈ U, g⁻¹⁻¹ * u * g⁻¹ ∈ U' := fun u hu => by
    rw [mU]
    simpa [mul_assoc] using hu
  let d' : ∀ n, Om D j ρi U' n → Om D j ρi U' (n + 1) := fun n v =>
    ⟨FiniteAdeleTranslate D g (n + 1) ((d n ⟨FiniteAdeleTranslate D g⁻¹ n (v : Alt D V n), right_translate_mem_Om D j ρi g⁻¹ h2 n _ v.2⟩ : Om D j ρi U (n + 1)) : Alt D V (n + 1)),
      right_translate_mem_Om D j ρi g h1 (n + 1) _ (d n _).2⟩
  have hd' : IsChevalleyEilenbergOnForms D j ρi U' d' := fun n v X x ℓ => by
    show ℓ (FiniteAdeleTranslate D g (n + 1) _ X x) = _
    rw [finiteAdeleTranslate_apply, hd n _ X (x * adelicOfFinitePart D g) ℓ]
    show diagonalChevalleyEilenbergValue D j ρi n (FiniteAdeleTranslate D g⁻¹ n (v : Alt D V n)) X ℓ (x * adelicOfFinitePart D g) = _
    rw [diagonalChevalleyEilenbergValue_finiteAdeleTranslate, mul_assoc, finA_mul, mul_inv_cancel, finA_one, mul_one]
  obtain ⟨i₀, hi₀⟩ := hne
  have key := hK hP D j wt σ ρi hwt hext U' Uw' S f A hn hL' hint hSph hreg hsat ⟨i₀, hge i₀ hi₀⟩ d' hd' i hi
    (FiniteAdeleTranslate D g i ω) (right_translate_mem_Om D j ρi g h1 i ω h) (finiteAdeleTranslate_mem_coch D j ρi g h1 S hL.2.1 hg1 _ i ω hω)
  have e : (⟨FiniteAdeleTranslate D g⁻¹ i (FiniteAdeleTranslate D g i ω), right_translate_mem_Om D j ρi g⁻¹ h2 i _ (right_translate_mem_Om D j ρi g h1 i ω h)⟩ : Om D j ρi U i) =
      ⟨ω, h⟩ := Subtype.ext (by
    ext X x
    show ω X (x * adelicOfFinitePart D g⁻¹ * adelicOfFinitePart D g) = ω X x
    rw [mul_finA_inv_mul_finA])
  refine Subtype.ext ?_
  ext X x
  have k1 := congrArg (fun v : Om D j ρi U' (i + 1) => (v : Alt D V (i + 1)) X (x * adelicOfFinitePart D g⁻¹)) key
  simp only [d', e, finiteAdeleTranslate_apply, mul_finA_inv_mul_finA] at k1
  exact k1

end ArtinGaloisProofs.ClosednessLevelReduction

theorem ArtinGalois.HarmonicFormComparison.harmClRed_holds : ArtinGalois.HarmonicFormComparison.HarmClRed := by
  unfold ArtinGalois.HarmonicFormComparison.HarmClRed
  exact ArtinGaloisProofs.ClosednessLevelReduction.main
