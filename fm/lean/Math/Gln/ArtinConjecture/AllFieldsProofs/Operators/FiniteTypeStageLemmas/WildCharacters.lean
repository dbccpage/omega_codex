import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.WildCharacterLocallyConstant
open CategoryTheory ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx

theorem isLocallyConstant_wild_characters₂ {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev}
    {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {y : Datum N (StageRingProduct R) S} (ok : y.Ok) (i : StageIndex₂) :
    ∀ k, IsLocallyConstant (D.stageCharacter₂ y i k ∘ part (wild p D.K)) := fun k => by
  simpa only [Function.comp_def, ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 (D.isLev S i.2).wild] using
    ((D.isChar ok i).smooth k).comp_continuous (Lc.continuous_part (T := wild p D.K))

theorem factor {R : Type} [CommRing R] [IsNoetherianRing R] {G : Type} [Group G] [TopologicalSpace G]
    {W W' : Rep.{0} R G} (κ : W ⟶ W') (loc : ∀ᶠ g in nhds (1 : G), W'.ρ g = 1) {r m : ℕ} (hm : ((m : ℕ) : R) = 0)
    (s : W →ₗ[R] Fin r → R) (t : (Fin r → R) →ₗ[R] W') (e : W →ₗ[R] W') (hκ : κ.hom.toLinearMap = t ∘ₗ s + m • e) :
    ∃ (W'' : Rep.{0} R G) (a : W ⟶ W'') (b : W'' ⟶ W'), a ≫ b = κ ∧ IsSmoothRep W'' ∧ Module.Finite R W'' := by
  let L : Submodule R W' := LinearMap.range κ.hom.toLinearMap
  have hL : ∀ g, L ≤ L.comap (W'.ρ g) := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨W.ρ g x, Representation.IntertwiningMap.isIntertwining _ _ κ.hom g x⟩
  have fg : L.FG := by
    have : κ.hom.toLinearMap = t ∘ₗ s := by
      rw [hκ, ← Nat.cast_smul_eq_nsmul R, hm, zero_smul, add_zero]
    change (LinearMap.range κ.hom.toLinearMap).FG
    rw [this, LinearMap.range_comp]
    exact (IsNoetherian.noetherian _).map t
  refine ⟨Rep.of (W'.ρ.subrepresentation L hL),
    Rep.ofHom ⟨κ.hom.toLinearMap.rangeRestrict, fun g => LinearMap.ext fun x => Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ κ.hom g x)⟩,
    Rep.ofHom ⟨L.subtype, fun g => LinearMap.ext fun x => rfl⟩, ?_, ?_, ?_⟩
  · ext x
    rfl
  · intro v
    filter_upwards [loc] with g hg
    exact Subtype.ext (by simp [Representation.subrepresentation, hg])
  · exact Module.Finite.iff_fg.2 fg
