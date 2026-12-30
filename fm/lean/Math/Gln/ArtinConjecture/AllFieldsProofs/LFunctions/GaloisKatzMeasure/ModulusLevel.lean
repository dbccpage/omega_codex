import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
namespace ArtinAllFieldsLemmas.ModulusLevel
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

theorem exists_ext (K : IntermediateField ℚ Qb) (σ : K →+* ℂ) : ∃ g : GQ, ∀ x : K, σ x = Qb.toC (g x) := by
  let : Algebra K ℂ := σ.toAlgebra
  have : Algebra.IsAlgebraic K Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let χ : Qb →ₐ[K] ℂ := IsAlgClosed.lift
  let : Algebra Qb ℂ := Qb.toC.toAlgebra
  refine ⟨(χ.toRingHom.toRatAlgHom).restrictNormal' Qb, fun x => ?_⟩
  exact (χ.commutes x).symm.trans
    ((χ.toRingHom.toRatAlgHom).restrictNormal_commutes Qb (x : Qb)).symm

theorem finite_levelOf (K : IntermediateField ℚ Qb) [NumberField K] {S : Set QPlace}
    (h : (QPlace.char '' S).Finite) : (ArtinAllFieldsProofs.Z.G.levelOf K S).Finite := by
  refine (h.biUnion (t := fun c => {w : ArtinAllFieldsProofs.Z.FinitePlaceType K | c.Prime ∧ (c : 𝓞 K) ∈ w.asIdeal}) fun c _ => ?_).subset ?_
  · by_cases hc : c.Prime
    · refine (Ideal.finite_factors (I := Ideal.span {(c : 𝓞 K)}) ?_).subset fun w hw =>
        Ideal.dvd_span_singleton.2 hw.2
      simpa [Ideal.span_singleton_eq_bot] using hc.ne_zero
    · exact Set.finite_empty.subset fun w hw => hc hw.1
  · rintro w ⟨v, hv, e⟩
    refine Set.mem_iUnion₂.2 ⟨v.char, Set.mem_image_of_mem _ hv, v.char_prime, ?_⟩
    rw [← e, Ideal.mem_comap, map_natCast]
    exact v.char_mem

theorem induced_mem (B : Base p) (K : IntermediateField ℚ Qb) [NumberField K] {S : Set QPlace}
    (hS : B.IsModulus false K.fixingSubgroup S (B.P false)) {σ : K →+* ℂ} {w : ArtinAllFieldsProofs.Z.FinitePlaceType K}
    (h : ArtinSoluble.Z.K.Induces B.ι σ w) : w ∈ ArtinAllFieldsProofs.Z.G.levelOf K S := by
  obtain ⟨g, hg⟩ := exists_ext K σ
  refine ⟨B.inducedPlace g, ?_, ?_⟩
  · by_cases he : g ∈ B.E
    · refine hS.sub ?_
      rw [Base.P, B.placesOf_eq]
      exact ⟨g, by simp [Base.type, he], rfl⟩
    · refine (hS.ConjugatePlaces_subset ?_).1
      rw [Base.P, B.placesOf_eq]
      exact ⟨g, by simp [Base.type, he], rfl⟩
  · ext x
    rw [Ideal.mem_comap, h x, hg]
    refine (B.ind_inducedPlace g _).trans ?_
    rw [← UniformSpace.Completion.norm_coe, B.coe_emb]
    rfl

end ArtinAllFieldsLemmas.ModulusLevel

open ArtinSoluble ArtinSoluble.Z in
theorem ArtinAllFieldsProofs.Z.G.modulusIsLevelAllPrimes_holds : ArtinAllFieldsProofs.Z.G.ModulusIsLevelAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.ModulusIsLevelAllPrimes
  intro p _ B _ K _ h S hS
  let := ArtinAllFieldsProofs.Z.G.algOf B h
  exact
    { finite := ArtinAllFieldsLemmas.ModulusLevel.finite_levelOf K hS.finS.finite
      P_sub := fun w ⟨_, _, hw⟩ => ArtinAllFieldsLemmas.ModulusLevel.induced_mem B K hS hw
      ConjugatePlaces_subset := fun w ⟨_, _, hw⟩ => ArtinAllFieldsLemmas.ModulusLevel.induced_mem B K hS hw }
