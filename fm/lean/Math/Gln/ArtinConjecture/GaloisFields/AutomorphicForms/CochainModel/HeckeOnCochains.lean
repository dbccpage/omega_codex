import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.HeckeStability
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigensystemFiniteness.FixedVectors
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainHeckeSum
open ArtinGalois.Aut

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem right_stability {φ ψ : RamanujanSelberg.G F n → ℂ} (hψ : ψ ∈ SatakeSpan φ) (h : RamanujanSelberg.G F n) : (fun g => ψ (g * h)) ∈ SatakeSpan φ := by
  have hle : SatakeSpan φ ≤ (SatakeSpan φ).comap (LinearMap.funLeft ℂ ℂ (fun g : RamanujanSelberg.G F n => g * h)) := by
    refine Submodule.span_le.mpr ?_
    rintro χ ⟨hs, hc, he⟩
    refine Submodule.subset_span ⟨hs, ArtinGaloisProofs.B3fin.cusp_right hc h, ?_⟩
    filter_upwards [he, ArtinGaloisProofs.B3fin.sat_right (φ := χ) h] with u h1 h2 a ha
    exact h2 a (h1 a ha)
  exact hle hψ

section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B)

theorem heckeCochain_eq_sum_orbit {V : Type} [AddCommGroup V] [Module ℂ V] {U : Subgroup (FiniteAdelicGL₁₁ D)}
    {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))} {S : Set (RamanujanSelberg.Pl D.K)}
    (hL : Lev D U Uw S) (t : FiniteAdelicGL₁₁ D) {i : ℕ} {ω ω' : Alt D V i} (hk : IsHeckeImageCochain D U t ω ω') (X : Fin i → ComplexLieAlgebraCoordinates D)
    (x : RamanujanSelberg.G D.K D.N) :
    ω' X x = ∑ h ∈ (ArtinGaloisProofs.GlobalHeckeOperator.orbit_finite D hL t).toFinset, ω X (x * adelicOfFinitePart D (Quotient.out h)) := by
  rw [hk X x]
  exact finsum_mem_eq_finite_toFinset_sum _ (ArtinGaloisProofs.GlobalHeckeOperator.orbit_finite D hL t)

theorem mem_cochainModel_of_heckeRel (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) {U : Subgroup (FiniteAdelicGL₁₁ D)}
    {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))} {S : Set (RamanujanSelberg.Pl D.K)}
    (hL : Lev D U Uw S) (φ : RamanujanSelberg.G D.K D.N → ℂ) (t : FiniteAdelicGL₁₁ D) {i : ℕ} {ω ω' : Alt D V i}
    (hω : ω ∈ HorizontalCochains D j ρi U φ i) (hω' : ω' ∈ Om D j ρi U i) (hk : IsHeckeImageCochain D U t ω ω') :
    ω' ∈ HorizontalCochains D j ρi U φ i := by
  obtain ⟨⟨-, h2, -, -⟩, hz⟩ := hω
  obtain ⟨g1, -, g3, g4⟩ := hω'
  refine ⟨⟨g1, fun X ℓ => ?_, g3, g4⟩, fun X m c hX => ?_⟩
  · have e : (fun x => ℓ (ω' X x)) = ∑ h ∈ (ArtinGaloisProofs.GlobalHeckeOperator.orbit_finite D hL t).toFinset,
        fun x => ℓ (ω X (x * adelicOfFinitePart D (Quotient.out h))) := by
      funext x
      rw [heckeCochain_eq_sum_orbit D hL t hk X x, map_sum, Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun h _ => right_stability (h2 X ℓ) (adelicOfFinitePart D (Quotient.out h))
  · funext x
    rw [heckeCochain_eq_sum_orbit D hL t hk X x, hz X m c hX]
    simp

end
end ArtinGaloisProofs.CochainHeckeSum

theorem ArtinGalois.HarmonicFormComparison.cochH_holds : ArtinGalois.HarmonicFormComparison.CochainsHeckeStable := by
  unfold ArtinGalois.HarmonicFormComparison.CochainsHeckeStable
  intro B D j wt V _ _ σ ρi _ _ U Uw S f hn hL _ t _ i ω ω' hω hω' hk
  exact ArtinGaloisProofs.CochainHeckeSum.mem_cochainModel_of_heckeRel D j ρi hL _ t hω hω' hk
