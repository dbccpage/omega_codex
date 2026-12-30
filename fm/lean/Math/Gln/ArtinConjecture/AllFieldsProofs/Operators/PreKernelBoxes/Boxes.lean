import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix NumberField
namespace ArtinAllFieldsProofs.TestSetAtoms
open ArtinAllFields ArtinAllFields.EF.Op ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model)
open ArtinSoluble.L.Op (Quad)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)

theorem box_inter (Y Y' : Set (Mat K N N)) (U U' : ∀ v, Set (GL (Fin N) (𝒦 v))) :
    𝔰.box Y U ∩ 𝔰.box Y' U' = 𝔰.box (Y ∩ Y') (fun v => U v ∩ U' v) := by
  ext y
  simp only [Stage.box, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hY, hU⟩, hY', hU'⟩
    refine ⟨⟨hY, hY'⟩, fun v => ?_⟩
    obtain ⟨g, hg, e⟩ := hU v
    obtain ⟨g', hg', e'⟩ := hU' v
    have : g = g' := Units.ext (e.symm.trans e')
    exact ⟨g, ⟨hg, this ▸ hg'⟩, e⟩
  · rintro ⟨⟨hY, hY'⟩, hU⟩
    exact ⟨⟨hY, fun v => (hU v).imp fun g h => ⟨h.1.1, h.2⟩⟩, hY', fun v => (hU v).imp fun g h => ⟨h.1.2, h.2⟩⟩

theorem box_mono {Y Y' : Set (Mat K N N)} {U U' : ∀ v, Set (GL (Fin N) (𝒦 v))} (hY : Y ⊆ Y') (hU : ∀ v, U v ⊆ U' v) :
    𝔰.box Y U ⊆ 𝔰.box Y' U' :=
  fun y h => ⟨hY h.1, fun v => (h.2 v).imp fun g h' => ⟨hU v h'.1, h'.2⟩⟩

end ArtinAllFieldsProofs.TestSetAtoms
