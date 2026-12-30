import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.ArtinianMinimalModel
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.OrdinaryFibreFieldIndependence
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.OrdinaryClosedFibre
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.OrdinaryStageTerms
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

theorem terms (ok : y.Ok) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃,
    (∀ n, Module.Free (R i.1) (((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj ((D.charted y).obj (D.ordWild y) i)).X n)) ∧
      ∀ n > (0 : ℤ), Subsingleton (((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj ((D.charted y).obj (D.ordWild y) i)).X n) := by
  filter_upwards [D.isChart ok] with i hc
  have st : IsSt p (R i.1) := ok.ring i.1
  have lev : IsLev p (D.lev S i.2) := D.isLev S _
  have fin : (wild p D.K).Finite := lev.finite.subset lev.wild
  have ps_mod : IsMod (wild p D.K) (ps D.X (wild p D.K) (D.stageCharacter₂ y i)) :=
    isMod_ps D.X fin st.nil (fun k => (FixedFieldPlaces.exists_chrs_pow_prime_pow_eq_one D ok i k).elim fun _ h => FixedFieldPlaces.smooth_part fin h)
  have chart_mod := hc.isMod (N := N) D.X.odd
  have m : IsMod (D.lev S i.2) (ps D.X (wild p D.K) (D.stageCharacter₂ y i) ⊗ D.chartMod y i) := by
    refine ps_mod.tensor chart_mod (Set.union_subset lev.wild ?_)
    rw [← D.lev_diff S i.2]
    exact sdiff_le
  let Φ := chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2)
  have ex : IsEx (D.lev S i.2) Φ := ExactFreeChains.isEx_id D.X
  let V := (D.charted y).obj (D.ordWild y) i
  have z : ∀ a ≠ 0, Limits.IsZero (V.X a) := fun a ha =>
    (tensorRight (D.chartMod y i)).map_isZero (HomologicalComplex.isZero_single_obj_X _ 0 _ a ha)
  let e₀ : V.X 0 ≅ ps D.X (wild p D.K) (D.stageCharacter₂ y i) ⊗ D.chartMod y i :=
    (tensorRight (D.chartMod y i)).mapIso (HomologicalComplex.singleObjXSelf _ 0 _)
  let e : (tot Φ).obj V ≅ Φ.obj (ps D.X (wild p D.K) (D.stageCharacter₂ y i) ⊗ D.chartMod y i) :=
    (Tot.atZero Φ z).symm ≪≫ Φ.mapIso e₀
  let eX (n : ℤ) : ((tot Φ).obj V).X n ≃ₗ[R i.1] (Φ.obj (ps D.X (wild p D.K) (D.stageCharacter₂ y i) ⊗ D.chartMod y i)).X n :=
    ((HomologicalComplex.eval _ _ n).mapIso e).toLinearEquiv
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · have := ex.free _ m n
    exact Module.Free.of_equiv (eX n).symm
  · have := ex.nonpos (ps D.X (wild p D.K) (D.stageCharacter₂ y i) ⊗ D.chartMod y i) n hn
    exact (eX n).toEquiv.subsingleton

end ArtinAllFieldsProofs.OrdinaryStageTerms
