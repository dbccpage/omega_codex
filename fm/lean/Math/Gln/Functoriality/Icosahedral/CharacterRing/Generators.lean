import Gln.Functoriality.Icosahedral.CharacterRing.Products
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace IcosahedralArtin.A.AutomorphicCharacterGenerators
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers (HasFiniteLevel₅ Chf MatchesAlmostEverywhere₂)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂)
open IcosahedralArtin.A.AutomorphicCharacterRing (Gd Z0 character_apply_eq_trace rank_eq matches_zero)

variable {F : Fld} [NumberField F]

def scalarRepresentation (χ : Gal F →* ℂˣ) : Gal F →* Mat 1 ℂ :=
  (Matrix.scalar (Fin 1) : ℂ →+* Mat 1 ℂ).toMonoidHom.comp ((Units.coeHom ℂ).comp χ)

omit [NumberField F] in
theorem scalarRepresentation_eq_one (χ : Gal F →* ℂˣ) (x : Gal F) (hx : χ x = 1) : scalarRepresentation χ x = 1 := by
  simp [scalarRepresentation, hx]

omit [NumberField F] in
theorem ch_scal1_eq_ext0 (χ : Gal F →* ℂˣ) : WeilDeligneTheory.ch (scalarRepresentation χ) = WeilDeligneTheory.subgroupExtendByZero₃ fun g => (χ g : ℂ) := by
  funext x
  unfold WeilDeligneTheory.ch WeilDeligneTheory.subgroupExtendByZero₃
  split_ifs
  · simp [scalarRepresentation]
  · rfl

omit [NumberField F] in
theorem finiteLevel_scalarRepresentation (χ : Gal F →* ℂˣ) (h : HasFiniteLevel₅ χ) : HasFiniteLevel₅ (scalarRepresentation χ) := by
  obtain ⟨N, fN, hN⟩ := h
  exact ⟨N, fN, fun g hg => scalarRepresentation_eq_one χ g (hN g hg)⟩

omit [NumberField F] in
theorem solvable_scalarRepresentation (χ : Gal F →* ℂˣ) : SolubleTowers.Sol (scalarRepresentation χ) := by
  unfold SolubleTowers.Sol
  refine Group.isSolvable_of_comm fun a b => ?_
  induction a using QuotientGroup.induction_on with
  | H x =>
    induction b using QuotientGroup.induction_on with
    | H y =>
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, MonoidHom.mem_ker]
      apply scalarRepresentation_eq_one
      rw [map_mul, map_inv, map_mul, map_mul, mul_comm (χ y), inv_mul_cancel]

theorem exists_good_character (hA : SolubleTowers.MtA) (hArt : SolubleTowers.ArtinReciprocityForCharacters) (hI0 : SolubleTowers.ArtinInfinityTypeOfMatching) (adm : SolubleTowers.Adm F) (χ : Gal F →* ℂˣ) (hχ : HasFiniteLevel₅ χ) :
    ∃ X : Isob F, Gd (WeilDeligneTheory.subgroupExtendByZero₃ fun g => (χ g : ℂ)) X := by
  obtain ⟨η, art, fo⟩ := (hArt F).1 χ hχ
  obtain ⟨-, -, -, -, -, -, -, -, c9, -⟩ := hA F 0 0 0 0 matches_zero
  obtain ⟨uh, mη, -⟩ := c9 χ η hχ art
  have mc : MatchesAlmostEverywhere₂ (CMBaseChange.heckeCharIsobaric η) (WeilDeligneTheory.ch (scalarRepresentation χ)) := by rw [ch_scal1_eq_ext0]; exact mη
  refine ⟨CMBaseChange.heckeCharIsobaric η, ⟨1, scalarRepresentation χ, finiteLevel_scalarRepresentation χ hχ, fun g => ?_⟩, mη, fun φ => ?_⟩
  · rw [← ch_scal1_eq_ext0]; exact character_apply_eq_trace _ g
  · rw [hI0 F 1 (scalarRepresentation χ) (CMBaseChange.heckeCharIsobaric η) (finiteLevel_scalarRepresentation χ hχ) mc (Or.inl ⟨adm, solvable_scalarRepresentation χ⟩) φ, rank_eq hA _ _ mc]

theorem exists_good_irreducible_two (hA : SolubleTowers.MtA) (hI0 : SolubleTowers.ArtinInfinityTypeOfMatching) (hArtA : SolubleTowers.N.StrongArtinAdmissible) (hZ : InfinitesimalCharacterZero₂) (h2 : All2) (tr : IsTotallyRealOrCM₂ F) (adm : SolubleTowers.Adm F)
    (ρ : Gal F →* Mat 2 ℂ) (fl : HasFiniteLevel₅ ρ) (irr : Irred ρ) : ∃ X : Isob F, Gd (WeilDeligneTheory.ch ρ) X := by
  have c : Chf F (WeilDeligneTheory.ch ρ) := ⟨2, ρ, fl, fun g => character_apply_eq_trace ρ g⟩
  by_cases hs : SolubleTowers.Sol ρ
  · obtain ⟨π, hπ⟩ := hArtA F 2 ρ adm fl irr hs
    exact ⟨{π}, c, hπ, fun φ => by rw [hI0 F 2 ρ {π} fl hπ (Or.inl ⟨adm, hs⟩) φ, rank_eq hA ρ _ hπ]⟩
  · obtain ⟨π, hπ⟩ := h2 F ρ ⟨fl, irr, hs⟩ tr
    exact ⟨{π}, c, hπ, fun φ => by rw [hZ F ρ π tr fl hπ φ, rank_eq hA ρ _ hπ]⟩

end IcosahedralArtin.A.AutomorphicCharacterGenerators
