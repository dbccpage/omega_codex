import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianFiniteFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiFinite.FiniteFlatSurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianIntegralOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullRelativeDimensionOfFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Flatness.FibrewiseCriterion
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace UnitaryAlgebraSetting
def IsogenyFiniteHomSurjectiveFlat : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (g : ℕ) (X Y : AbS R g) (φ : Hom X Y),
  IsFinite (Hom.m φ) → Surjective (Hom.m φ) ∧ Flat (Hom.m φ)
end UnitaryAlgebraSetting

theorem UnitaryAlgebraSetting.isogOf_of_finiteHomSurjectiveFlat (hSF : UnitaryAlgebraSetting.IsogenyFiniteHomSurjectiveFlat) : IsogOf := by
  intro R _ _ g X Y φ ψ n hn h
  have hn' : Hom.m φ ≫ Hom.m ψ = X.L.schemeNsmul n := by
    rw [← Hom.comp_m, h, Hom.m_nsmul_id]
  have hfinn := (RelativeGroupLaw.isFinite_and_flat_schemeNsmul X.L X.bundle X.comm n hn).1
  have := X.bundle.proper
  have : IsSeparated (Hom.m ψ ≫ X.f) := by rw [Hom.over]; have := Y.bundle.proper; infer_instance
  have : IsSeparated (Hom.m ψ) := IsSeparated.of_comp (Hom.m ψ) X.f
  have : IsFinite (Hom.m φ ≫ Hom.m ψ) := by rw [hn']; exact hfinn
  have hfin : IsFinite (Hom.m φ) := IsFinite.of_comp _ (Hom.m ψ)
  obtain ⟨hs, hf⟩ := hSF R g X Y φ hfin
  have hI : IsIsog φ := ⟨hfin, hf, hs⟩
  refine ⟨hI, ?_⟩
  obtain ⟨χ, -, hu⟩ := factor_holds R g g g X Y Y φ (n • φ) hI
    (fun T _ _ x hx => by rw [Hom.app_nsmul, hx, nsmul_zero])
  have e1 : Hom.comp (Hom.comp φ ψ) φ = n • φ := by rw [Hom.comp_assoc, h, Hom.comp_nsmul_id]
  exact (hu _ e1).trans (hu _ (Hom.nsmul_id_comp n φ)).symm
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace UnitaryAlgebraSetting
theorem surjective_and_flat_of_isFinite_hom_field_for_isogeny {K : Type} [Field K] {g : ℕ} (X Y : AbS K g) (φ : Hom X Y) [IsFinite (Hom.m φ)] :
    Surjective (Hom.m φ) ∧ Flat (Hom.m φ) := by
  have : IsIntegral X.A := X.bundle.isIntegral_of_field
  have : IsIntegral Y.A := Y.bundle.isIntegral_of_field
  have := X.bundle.proper
  have := Y.bundle.proper
  have := X.bundle.smooth
  have := Y.bundle.smooth
  have := X.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g X.dim
  have := Y.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g Y.dim
  obtain ⟨-, h1, h2⟩ := isFinite_and_flat_and_surjective_of_locallyQuasiFinite_of_smoothOfRelativeDimension
    X.f Y.f g (Hom.m φ) (Hom.over φ)
  exact ⟨h2, h1⟩
theorem exists_point_of_isPullback {P X Y Z : SmallScheme₄} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (x : X) (y : Y) (e : f x = g y) : ∃ z : P, fst z = x := by
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x y e
  refine ⟨h.isoPullback.inv z, ?_⟩
  show (h.isoPullback.inv ≫ fst) z = x
  rw [h.isoPullback_inv_fst]; exact hz
end UnitaryAlgebraSetting
namespace UnitaryAlgebraSetting
theorem isogeny_fibre_baseChange_key {R : Type} [CommRing R] {g : ℕ} (X Y : AbS R g) (φ : Hom X Y) (s : Sp R) :
    ∃ (φ0 : R →+* (Sp R).residueField s) (X' : AbS ((Sp R).residueField s) g)
      (Y' : AbS ((Sp R).residueField s) g) (gX : X'.A ⟶ X.A)
      (gY : Y'.A ⟶ Y.A) (φ' : Hom X' Y'), spm φ0 = (Sp R).fromSpecResidueField s ∧
      IsBC φ0 X X' gX ∧ IsBC φ0 Y Y' gY ∧ Hom.m φ' ≫ gY = gX ≫ Hom.m φ ∧
      IsPullback gX (Hom.m φ') (Hom.m φ) gY := by
  let φ0 : R →+* (Sp R).residueField s := (Spec.preimage ((Sp R).fromSpecResidueField s)).hom
  have hι : spm φ0 = (Sp R).fromSpecResidueField s := by
    show Spec.map (CommRingCat.ofHom (Spec.preimage _).hom) = _
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  obtain ⟨X', gX, hX⟩ := bcEx_holds R _ φ0 g X
  obtain ⟨Y', gY, hY⟩ := bcEx_holds R _ φ0 g Y
  obtain ⟨b, hb⟩ := bcHom_holds R _ φ0 g g X X' gX Y Y' gY hX hY
  refine ⟨φ0, X', Y', gX, gY, b φ, hι, hX, hY, (hb φ).1, ?_⟩
  refine IsPullback.of_bot ?_ (hb φ).1.symm hY.pb
  rw [Hom.over, Hom.over]; exact hX.pb

theorem isogenyFiniteHomSurjectiveFlat_holds : IsogenyFiniteHomSurjectiveFlat := by
  intro R _ _ g X Y φ hfin
  have hSurj : Surjective (Hom.m φ) := ⟨fun y => by
    obtain ⟨φ0, X', Y', gX, gY, φ', hι, hX, hY, hc, hpb⟩ := isogeny_fibre_baseChange_key X Y φ (Y.f y)
    obtain ⟨y', hy'⟩ := exists_point_of_isPullback hY.pb y (IsLocalRing.closedPoint ((Sp R).residueField (Y.f y)))
      (by rw [hι]; exact (Scheme.fromSpecResidueField_apply (Y.f y) _).symm)
    have : IsFinite (Hom.m φ') := MorphismProperty.of_isPullback hpb hfin
    obtain ⟨x', hx'⟩ := (surjective_and_flat_of_isFinite_hom_field_for_isogeny X' Y' φ').1.surj y'
    refine ⟨gX x', ?_⟩
    show (gX ≫ Hom.m φ) x' = y
    rw [← hc]; show gY (Hom.m φ' x') = y
    rw [hx', hy']⟩
  have := X.bundle.smooth
  have := Y.bundle.smooth
  refine ⟨hSurj, flat_of_locallyOfFinitePresentation_of_forall_flat_pullback_snd_fibre X.f Y.f (Hom.m φ)
    (Hom.over φ) fun s => ?_⟩
  obtain ⟨φ0, X', Y', gX, gY, φ', hι, hX, hY, hc, hpb⟩ := isogeny_fibre_baseChange_key X Y φ s
  have : IsFinite (Hom.m φ') := MorphismProperty.of_isPullback hpb hfin
  have hfl' := (surjective_and_flat_of_isFinite_hom_field_for_isogeny X' Y' φ').2
  have hF : IsPullback (Y.f.fiberι s) (Y.f.fiberToSpecResidueField s) Y.f ((Sp R).fromSpecResidueField s) :=
    IsPullback.of_hasPullback _ _
  have hY' : IsPullback gY Y'.f Y.f ((Sp R).fromSpecResidueField s) := by
    have h := hY.pb; rwa [hι] at h
  let e := hF.isoIsPullback _ _ hY'
  have he : e.hom ≫ gY = Y.f.fiberι s := hF.isoIsPullback_hom_fst _ _ hY'
  let top := hpb.lift (pullback.fst (Hom.m φ) (Y.f.fiberι s)) (pullback.snd _ _ ≫ e.hom)
    (by rw [Category.assoc, he, pullback.condition])
  have big : IsPullback (top ≫ gX) (pullback.snd (Hom.m φ) (Y.f.fiberι s)) (Hom.m φ) (e.hom ≫ gY) := by
    rw [hpb.lift_fst, he]; exact IsPullback.of_hasPullback _ _
  have sq := IsPullback.of_right big (hpb.lift_snd _ _ _) hpb
  exact MorphismProperty.of_isPullback sq hfl'
end UnitaryAlgebraSetting

theorem isogOf_holds : IsogOf := UnitaryAlgebraSetting.isogOf_of_finiteHomSurjectiveFlat UnitaryAlgebraSetting.isogenyFiniteHomSurjectiveFlat_holds
end UnitaryShimuraModels
end
end
