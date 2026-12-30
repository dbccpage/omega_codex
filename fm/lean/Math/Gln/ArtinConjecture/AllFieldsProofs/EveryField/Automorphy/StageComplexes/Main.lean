import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.StageComplexes.Statements
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.HidaEigenvalues
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.AlgebraicModule ThetaMeasures.EfAuto.CharacteristicZeroChains
namespace ArtinAllFieldsProofs.EfAuto.StageDecomposition
open ArtinAllFields.Cx ArtinSoluble in
theorem fixedTameHeckeIndex_notMem_wild {p : ℕ} [Fact p.Prime] {D : Setting p} (𝔫 : Sh.Num D.K) (S : D.K.Lev) (i : FixedTameHeckeIndex S) :
    Sh.FieldType₂.under 𝔫.fld i.1.1 ∉ wild p (UnderlyingNumberField 𝔫) := fun h =>
  i.1.2 (S.mem_primes.2 (S.isLevel.pPlaces_subset
    ((Sh.FixedFieldPlaces.stagePlace_mem_wild_iff 𝔫 (D.K.prime (Place.ofQ p i.1.1)) 0).1.1 (by rw [Sh.Num.pl, 𝔫.gen_const]; exact h))))

theorem s2StageJ_holds : S2StageJ := by
  intro hc hb hd hi p _ D 𝔫 S R _ J hJ W sm fin u k hn
  have lev : ArtinAllFields.Cx.IsLev p (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) := Sh.WeightEigenvalues.isLev_wild
  obtain ⟨e, he⟩ := hb p D 𝔫 S R J hJ W sm fin
  let π := Sh.indSub (graphC p (UnderlyingNumberField 𝔫) D.N R J) W
  let 𝒞 := ArtinAllFields.Cx.coef (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) (ArtinAllFields.Cx.cong p (UnderlyingNumberField 𝔫) D.N) π
  have key : ∀ 𝒮, 𝒮 = 𝒞 →
      IsNullHomotopicAt (FreeAlgebra.lift R (fun i : FixedTameHeckeIndex S => ArtinAllFields.Cx.hecke (Sh.FieldType₂.under 𝔫.fld i.1.1) i.2 (𝔫.X.sys 𝒮 ∅)) u) k →
      IsNullHomotopicAt (FreeAlgebra.lift R (fun i : FixedTameHeckeIndex S => ArtinAllFields.Cx.hecke (Sh.FieldType₂.under 𝔫.fld i.1.1) i.2 (𝔫.X.sys 𝒞 ∅)) u) k := by
    rintro _ rfl h; exact h
  have hn' := key _ (hc p (UnderlyingNumberField 𝔫) D.N R J lev hJ W sm fin).symm hn
  have hh : ∀ i : FixedTameHeckeIndex S, ArtinAllFields.Ch.IsHom 0 (ArtinAllFields.Cx.hecke (Sh.FieldType₂.under 𝔫.fld i.1.1) i.2 (𝔫.X.sys 𝒞 ∅)) := fun i =>
    (𝔫.X.isMap_hecke lev (fixedTameHeckeIndex_notMem_wild 𝔫 S i) (fun _ h => h.elim) i.2).isHom 𝔫.X.valid_sys 𝔫.X.valid_sys
  refine hi R _ _ e.symm (FixedTameHeckeIndex S) _ _ (fun i => ?_) u (-k) (hd R _ _ (FixedTameHeckeIndex S) _ hh u k hn')
  rw [← he i]
  simp

end ArtinAllFieldsProofs.EfAuto.StageDecomposition
