import Gln.Functoriality.AdmissibleClasses.StrongArtin.Statement
import Gln.Functoriality.Icosahedral.CharacterRing.Generators
import Gln.Functoriality.Icosahedral.InfinitesimalCharacterZero
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleClasses.P.V
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers (HasFiniteLevel₅ Chf MatchesAlmostEverywhere₂)
open IcosahedralArtin.A.AutomorphicCharacterRing (character_apply_eq_trace matches_zero characterDifference_zero)
open IcosahedralArtin.A.AutomorphicCharacterGenerators (scalarRepresentation ch_scal1_eq_ext0 finiteLevel_scalarRepresentation)
open IcosahedralArtin.B.InfinitesimalCharacterZero (pz_replicate_zero qz_replicate_zero rz)
variable {𝒜 : Fld → Prop}
theorem infN (k : Fld) [NumberField k] (N : ℕ) (ρ : Gal k →* Mat N ℂ) (π : CF k) (fl : HasFiniteLevel₅ ρ) (m : MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ)) (φ : k →+* ℂ) :
    isobaricInfinitesimalCharacter {π} φ = Multiset.replicate N 0 := by
  have h := IcosahedralArtin.ArtinArchimedeanExactness.artinExactAtInfinity_all k N ρ {π} fl m
  show ({π} : Isob k).bind (fun c => c.f.inf φ) = _
  rw [Multiset.singleton_bind]
  by_cases hr : (InfinitePlace.mk φ).IsReal
  · obtain ⟨c, -, hc, -⟩ := AutomorphicRepresentationsGL.conj_ex' k ⟨_, hr⟩
    obtain ⟨a, b, e1, -, e3⟩ := h.1 ⟨_, hr⟩ c hc
    have e4 := (Multiset.singleton_bind _ _).symm.trans e3
    rw [Cusp.inf, dif_pos hr, e4, rz, e1]
  · have hc := InfinitePlace.not_isReal_iff_isComplex.1 hr
    have e4 := (Multiset.singleton_bind _ _).symm.trans (h.2 ⟨_, hc⟩)
    rw [Cusp.inf, dif_neg hr]
    split_ifs
    · rw [e4, pz_replicate_zero]
    · rw [e4, qz_replicate_zero]
namespace ArtinMatchingFunctions
variable {F : Fld} [NumberField F]
def Gd (θ : G → ℂ) (X : Isob F) : Prop := Chf F θ ∧ MatchesAlmostEverywhere₂ X θ
theorem good_zero₂ : Gd (0 : G → ℂ) (0 : Isob F) := ⟨characterDifference_zero, matches_zero⟩
theorem good_add₂ (hA : SolubleTowers.MtA) (hV : SolubleTowers.VAg) {θ θ' : G → ℂ} {X Y : Isob F} (h : Gd θ X) (h' : Gd θ' Y) : Gd (θ + θ') (X + Y) :=
  ⟨((hV F).1 θ θ' h.1 h'.1).1, (hA F X Y θ θ' h.2).2.2.2.1 h'.2⟩
theorem exists_good_mul₃ (hA : SolubleTowers.MtA) (hV : SolubleTowers.VAg) (hT : SolubleTowers.TPw F) {θ θ' : G → ℂ} {X Y : Isob F} (h : Gd θ X) (h' : Gd θ' Y) :
    ∃ Z : Isob F, Gd (θ * θ') Z := by
  obtain ⟨c, m⟩ := h
  obtain ⟨c', m'⟩ := h'
  obtain ⟨-, r1, -, -, -, -, c7, c8, -⟩ := hA F X Y θ θ' m
  obtain ⟨B, uB, wB⟩ := hT X Y m.1 m'.1 (c7 c)
  exact ⟨B, ((hV F).1 θ θ' c c').2.1, (c8 B m' uB).1 wB⟩
def GoodFunctionDifferences (F : Fld) [NumberField F] : Set (Gal F → ℂ) :=
  {f | ∃ (θ₁ θ₂ : G → ℂ) (X₁ X₂ : Isob F), Gd θ₁ X₁ ∧ Gd θ₂ X₂ ∧ ∀ g : Gal F, f g = θ₁ g - θ₂ g}
theorem mem_goodFunctionDifferences_of_good (θ : G → ℂ) (X : Isob F) (h : Gd θ X) (f : Gal F → ℂ) (hf : ∀ g : Gal F, f g = θ g) : f ∈ GoodFunctionDifferences F :=
  ⟨θ, 0, X, 0, h, good_zero₂, fun g => by rw [hf g]; simp⟩
def SR (hA : SolubleTowers.MtA) (hV : SolubleTowers.VAg) (hT : SolubleTowers.TPw F)
    (one : ∃ (θ : G → ℂ) (X : Isob F), Gd θ X ∧ ∀ g : Gal F, θ g = 1) : Subring (Gal F → ℂ) where
  carrier := GoodFunctionDifferences F
  zero_mem' := ⟨0, 0, 0, 0, good_zero₂, good_zero₂, fun g => by simp⟩
  one_mem' := by
    obtain ⟨θ, X, h, e⟩ := one
    exact mem_goodFunctionDifferences_of_good θ X h 1 fun g => (e g).symm
  add_mem' := by
    rintro f f' ⟨a, b, A, B, ha, hb, e⟩ ⟨a', b', A', B', ha', hb', e'⟩
    refine ⟨a + a', b + b', A + A', B + B', good_add₂ hA hV ha ha', good_add₂ hA hV hb hb', fun g => ?_⟩
    simp only [Pi.add_apply, e g, e' g]; ring
  neg_mem' := by
    rintro f ⟨a, b, A, B, ha, hb, e⟩
    exact ⟨b, a, B, A, hb, ha, fun g => by simp only [Pi.neg_apply, e g]; ring⟩
  mul_mem' := by
    rintro f f' ⟨a, b, A, B, ha, hb, e⟩ ⟨a', b', A', B', ha', hb', e'⟩
    obtain ⟨P1, h1⟩ := exists_good_mul₃ hA hV hT ha ha'
    obtain ⟨P2, h2⟩ := exists_good_mul₃ hA hV hT hb hb'
    obtain ⟨P3, h3⟩ := exists_good_mul₃ hA hV hT ha hb'
    obtain ⟨P4, h4⟩ := exists_good_mul₃ hA hV hT hb ha'
    refine ⟨a * a' + b * b', a * b' + b * a', P1 + P2, P3 + P4, good_add₂ hA hV h1 h2, good_add₂ hA hV h3 h4, fun g => ?_⟩
    simp only [Pi.mul_apply, Pi.add_apply, e g, e' g]; ring
theorem exists_good_character₂ (hA : SolubleTowers.MtA) (hArt : SolubleTowers.ArtinReciprocityForCharacters) (χ : Gal F →* ℂˣ) (hχ : HasFiniteLevel₅ χ) :
    ∃ X : Isob F, Gd (WeilDeligneTheory.subgroupExtendByZero₃ fun g => (χ g : ℂ)) X := by
  obtain ⟨η, art, fo⟩ := (hArt F).1 χ hχ
  obtain ⟨-, -, -, -, -, -, -, -, c9, -⟩ := hA F 0 0 0 0 matches_zero
  obtain ⟨uh, mη, -⟩ := c9 χ η hχ art
  refine ⟨CMBaseChange.heckeCharIsobaric η, ⟨1, scalarRepresentation χ, finiteLevel_scalarRepresentation χ hχ, fun g => ?_⟩, mη⟩
  rw [← ch_scal1_eq_ext0]; exact character_apply_eq_trace _ g
theorem exists_good_irreducible_degree_two (hS : SolubleArtinMatching 𝒜) (h2 : DegreeTwoAutomorphyOverClass 𝒜) (adm : 𝒜 F) (ρ : Gal F →* Mat 2 ℂ) (fl : HasFiniteLevel₅ ρ) (irr : Irred ρ) :
    ∃ X : Isob F, Gd (WeilDeligneTheory.ch ρ) X := by
  have c : Chf F (WeilDeligneTheory.ch ρ) := ⟨2, ρ, fl, fun g => character_apply_eq_trace ρ g⟩
  by_cases hs : SolubleTowers.Sol ρ
  · obtain ⟨X, hX⟩ := hS F ρ adm fl irr hs
    exact ⟨X, c, hX⟩
  · obtain ⟨π, hπ⟩ := h2 F ρ ⟨fl, irr, hs⟩ adm
    exact ⟨{π}, c, hπ⟩
end ArtinMatchingFunctions
open ArtinMatchingFunctions in
theorem strongArtinOverClass_of_solubleArtinMatching (old : IcosahedralArtin.A.BaseChangeInputs) (new : New 𝒜) (virt : SolubleTowers.VirtualIrreducibleCuspidal) (vag : SolubleTowers.VAg) (artS : SolubleArtinMatching 𝒜) (all2 : DegreeTwoAutomorphyOverClass 𝒜) : StrongArtinOverClass 𝒜 := by
  intro F _ N r M adm fl irr hL hgen
  obtain ⟨L, fL, hL⟩ := hL
  have flM : ∀ {A : Type} [Monoid A] (χ : Gal F →* A), (∀ g ∈ M, χ g = 1) → HasFiniteLevel₅ χ :=
    fun χ h => ⟨L, fL, fun g hg => h g (hL g hg)⟩
  have one : ∃ (θ : G → ℂ) (X : Isob F), Gd θ X ∧ ∀ g : Gal F, θ g = 1 := by
    obtain ⟨X, hX⟩ := exists_good_character₂ old.mtA old.art 1 (flM _ fun _ _ => rfl)
    exact ⟨_, X, hX, fun g => by unfold WeilDeligneTheory.subgroupExtendByZero₃; rw [dif_pos g.2]; simp⟩
  have hle : IcosahedralArtin.A.Gen (Gal F) M ≤ SR old.mtA vag (new.tpw F adm) one := by
    refine Subring.closure_le.2 ?_
    rintro f (⟨χ, hχ, rfl⟩ | ⟨ρ, irρ, hρ, rfl⟩)
    · obtain ⟨X, hX⟩ := exists_good_character₂ old.mtA old.art χ (flM χ hχ)
      exact mem_goodFunctionDifferences_of_good _ X hX _ fun g => by unfold WeilDeligneTheory.subgroupExtendByZero₃; rw [dif_pos g.2]
    · obtain ⟨X, hX⟩ := exists_good_irreducible_degree_two artS all2 adm ρ (flM ρ hρ) irρ
      exact mem_goodFunctionDifferences_of_good _ X hX _ fun g => (character_apply_eq_trace ρ g).symm
  have hm : (fun g => (r g).trace) ∈ GoodFunctionDifferences F := hle hgen
  obtain ⟨θ₁, θ₂, X₁, X₂, h1, h2, e⟩ := hm
  have eg : ∀ g ∈ Gal F, WeilDeligneTheory.ch r g = θ₁ g - θ₂ g := fun g hg => (character_apply_eq_trace r ⟨g, hg⟩).trans (e ⟨g, hg⟩)
  exact virt F (WeilDeligneTheory.ch r) ⟨N, r, fl, irr, fun g => character_apply_eq_trace r g⟩ ⟨X₁, X₂, θ₁, θ₂, h1.1, h2.1, h1.2, h2.2, eg⟩
end AdmissibleClasses.P.V
