import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison.ComparisonMap
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} (ok : y.Ok) {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x) {𝒜 : ℕ → Set (Pos D.K)} {B : Blk N M D.K}

attribute [local irreducible] patch patchOp

namespace Num

variable (y B) in
def ordBlk : Tower M D.K R := fun i => one.obj (ps D.X B.V fun k => ∏ᶠ v ∈ B.V, (D.stageCharacter₂ y i (B.idx v k)).comp (part {v}))

include ok

theorem blkWild_ord (le : B.V ⊆ wild p _) : Nonempty ((D.blkWild y B).obj (D.ordBlk y B) ≅ D.ordWild y) :=
  ⟨Pi.isoMk fun i => (ChartFlagComparison.wild_ord D.X (D.isChar ok i) le).some⟩

variable (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤)
include ae h𝒜

theorem blockComplex_ordinary_iso (le : B.V ⊆ wild p _) : ∃ e : (D.bcx x 𝒜 y B).obj (D.ordBlk y B) ≅ D.patchedFlagComplex x 𝒜 y,
    Carries e.hom (fun T => (D.blockPatchedOperator x 𝒜 T y B).app _) fun T => D.patchedOperatorEnd x 𝒜 T y := PatchedKunneth.blockComplex_iso_ordinaryComplex D ok x le (D.ordBlk y B) rfl h𝒜

theorem blockComplex_isogeny (le : B.V ⊆ wild p _) {π π' : Tower M D.K R} (h : IsTower B.V π) (h' : IsTower B.V π') {f : π ⟶ π'} {u : StageRingProduct R}
    (q : ∀ᶠ i in StageUltrafilter₃, IsIsogenyQuasiIsoUpToScalar (u i) (f i)) : ∃ k : ℕ, Isog (x u ^ k) ((D.bcx x 𝒜 y B).map f) ∧ Isog (x u ^ k) ((D.blkWild y B ⋙ D.sharp y ⋙ D.cx S x 𝒜).map f) :=
  ChartFlagComparison.blockComplex_map_isogeny D ok h𝒜 le ae h h' q

variable (nb : y.Numbered)
include nb

theorem compare_ord : ∃ (c : (D.cx S x 𝒜).obj ((D.sharp y).obj (D.ordWild y)) ⟶ D.patchedFlagComplex x 𝒜 y) (k : ℕ),
    (Carries c (fun T => (D.op x 𝒜 T).app _) fun T => D.patchedOperatorEnd x 𝒜 T y) ∧ Isog (x y.disc ^ k) c := by
  obtain ⟨B, z⟩ : ∃ B : Blk N 0 D.K, B.V = ∅ := ⟨⟨∅, fun _ => 0, by simp⟩, rfl⟩
  have le : B.V ⊆ wild p _ := z.le.trans (Set.empty_subset _)
  have t : IsTower B.V (D.ordBlk y B) := ChartFlagComparison.isTower_empty D ok z _
  obtain ⟨c, k, h⟩ := ChartFlagComparison.compare D ok h𝒜 le ae nb
  obtain ⟨e⟩ := D.blkWild_ord ok le
  have key (L : Tower 0 D.K R ⥤ Tower N D.K R) (L' : Tower N D.K R ⥤ Tower N D.K R) (Φ : Tower N D.K R ⥤ ArtinAllFields.OperatorCalculus.Cx A) (τ : D.Ops N S R → End Φ) (π V) (e : L.obj π ≅ V) :
      ∃ l : Φ.obj (L'.obj V) ≅ (L ⋙ L' ⋙ Φ).obj π, Carries l.hom (fun T => (τ T).app _) fun T => (τ T).app (L'.obj (L.obj π)) :=
    ⟨Φ.mapIso (L'.mapIso e.symm), fun T => ((τ T).naturality _).symm⟩
  obtain ⟨l, hl⟩ := key _ (D.sharp y) (D.cx S x 𝒜) (D.op x 𝒜) _ _ e
  exact ChartFlagComparison.transport (h (D.ordBlk y B)).1 ⟨k, (h _).2 t⟩ l (D.blockComplex_ordinary_iso ok ae h𝒜 le) hl

theorem compare (le : B.V ⊆ wild p _) : ∃ c : D.blkWild y B ⋙ D.sharp y ⋙ D.cx S x 𝒜 ⟶ D.bcx x 𝒜 y B, ∀ π,
    (Carries (c.app π) (fun T : D.Ops N S R => (D.op x 𝒜 T).app ((D.sharp y).obj ((D.blkWild y B).obj π))) fun T => (D.blockPatchedOperator x 𝒜 T y B).app π) ∧ (IsTower B.V π → ∃ k : ℕ, Isog (x y.disc ^ k) (c.app π)) := by
  obtain ⟨c, k, h⟩ := ChartFlagComparison.compare D ok h𝒜 le ae nb
  exact ⟨c, fun π => ⟨(h π).1, fun t => ⟨k, (h π).2 t⟩⟩⟩

theorem betti_and_perf_ocx : (∃ r, Betti (x y.disc) (D.patchedFlagComplex x 𝒜 y) r) ∧ Perf (p * x y.disc) (D.patchedFlagComplex x 𝒜 y) := by
  obtain ⟨c, k, -, i⟩ := D.compare_ord ok ae h𝒜 nb
  have f : D.IsFin y 1 _ := .ord
  refine ⟨(f.betti ok ae h𝒜).imp fun _ h => ChartFlagComparison.betti_dvd (ChartFlagComparison.betti_isog i h) (by rw [Nat.cast_one, one_mul]), ?_⟩
  exact Exists.imp (fun _ => ChartFlagComparison.betti_isog i) (f.perf ok ae h𝒜)

theorem perf_bcx_of_isSlope (le : B.V ⊆ wild p _) {π : Tower M D.K R} (h : IsTower B.V π) {c : ℕ} (sl : IsSlope p B.V (p ^ c) π) :
    Perf (p * x y.disc) ((D.bcx x 𝒜 y B).obj π) := by
  obtain ⟨f, k, i⟩ := ChartFlagComparison.compare D ok h𝒜 le ae nb
  obtain ⟨r, b⟩ := (IsFin.blk (y := y) B π c le h sl).perf ok ae h𝒜
  exact ⟨r, ChartFlagComparison.betti_isog ((i π).2 h) (by rw [Functor.comp_obj, Functor.comp_obj]; exact b)⟩

end ArtinAllFields.EF.Sh.Num
