import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.StageComplexes.Statements
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsInduction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.Transport
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.HidaEigenvalues
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.AlgebraicModule ThetaMeasures.EfAuto.CharacteristicZeroChains
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.StageDecomposition

theorem s2Bridge_notWild {p : ℕ} [Fact p.Prime] {D : Setting p} (𝔫 : Sh.Num D.K) (S : D.K.Lev) (i : FixedTameHeckeIndex S) :
    Sh.FieldType₂.under 𝔫.fld i.1.1 ∉ ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫) := fun h =>
  i.1.2 (S.prime_mem_primes.2 (S.isLevel.2 (ArtinAllFields.StageFunctoriality.ofQ_wild.2 ((Sh.FieldType₂.under_wild _ _).1 h))))

section
open ArtinAllFields.Cx Limits
variable {p N : ℕ} [Fact p.Prime] {K R H : Type} [Group H] [Field K] [NumberField K] [CommRing R]
  (X : ArtinAllFields.Cx.Side p K) (T : Set (ArtinAllFields.Cx.Pl K)) {𝔅 : Set (ArtinAllFields.Cx.GA K N × H × R)}

theorem s2Bridge_one {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasZeroObject 𝒞] (Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R) [Φ.Additive] (τ : Φ ⟶ Φ) (M : 𝒞)
    {Y : ArtinAllFields.OperatorCalculus.Cx R} (E : Φ.obj M ≅ Y) (g : Y ⟶ Y) (c : τ.app M ≫ E.hom = E.hom ≫ g) :
    (((Sh.totOne Φ).app M).symm ≪≫ E).inv ≫ (Sh.totMap τ).app _ ≫ (((Sh.totOne Φ).app M).symm ≪≫ E).hom = g := by
  have t := Sh.totOne_totMap τ M
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
  rw [reassoc_of% t, Iso.hom_inv_id_app_assoc, c, Iso.inv_hom_id_assoc]

theorem s2Bridge_ind (off : ∀ b, (part Tᶜ b, 1, 1) ∈ 𝔅) (V : Rep.{0} R H) (lev : IsLev p T) :
    ∃ e : (Sh.tot (Sh.chains X T (Sh.idRel N R T) (∅ : Set (Pos K)))).obj (Sh.one.obj ((Sh.ind 𝔅).obj V)) ≅
        Sh.functionChainComplex X T (Sh.indSub 𝔅 V) ∅,
      ∀ (v : Pl K) (i : ℕ), v ∉ T →
        e.inv ≫ (Sh.totMap ((Sh.Oper.hecke X T v i).nat (Sh.idRel N R T) ∅)).app (Sh.one.obj ((Sh.ind 𝔅).obj V)) ≫ e.hom =
          ArtinAllFields.Ch.IsDifferentialGraded.toHom _ _ (ArtinAllFields.Cx.hecke v i (X.sys (coef T (cong p K N) (Sh.indSub 𝔅 V)) ∅)) := by
  have h := Sh.ExactFreeChains.same_ind (p := p) (S := T) (A := (∅ : Set (Pos K))) X off (.inl rfl) V
  refine ⟨((Sh.totOne (Sh.chains X T (Sh.idRel N R T) ∅)).app _).symm ≪≫ h.iso, fun v i hv => ?_⟩
  have c := h.carries (Sh.Oper.hecke X T v i)
  let C : X.Coef N R T := ⟨V, Sh.indSub 𝔅 V, ∅, Sh.ExactFreeChains.isSupp_of X (.inl rfl)⟩
  have e : (Sh.Oper.hecke X T v i).on (Sh.indSub 𝔅 V) ∅
      = ArtinAllFields.Ch.IsDifferentialGraded.toHom _ _ (ArtinAllFields.Cx.hecke v i (X.sys (coef T (cong p K N) (Sh.indSub 𝔅 V)) ∅)) := by
    rw [Sh.Oper.on, dif_pos C.supp, ← Sh.Oper.toHom_chainMap, Sh.Oper.ch_hecke_eq_hecke_sy lev hv]
  rw [← e]
  exact s2Bridge_one (Sh.chains X T (Sh.idRel N R T) ∅) ((Sh.Oper.hecke X T v i).nat (Sh.idRel N R T) ∅)
    ((Sh.ind 𝔅).obj V) h.iso _ c
end

theorem s2Bridge_holds : S2Bridge := by
  intro p _ D 𝔫 S R _ J _ W _ _
  have off : ∀ b : ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N,
      (ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫))ᶜ b, (1 : J), (1 : R)) ∈ graphC p (UnderlyingNumberField 𝔫) D.N R J := fun b =>
    ⟨by simp [ArtinAllFields.Cx.part_part]; exact Units.ext (by simp [ArtinAllFields.Cx.part, ArtinAllFields.Cx.val_mix,
      show ArtinSoluble.Z.K.idem (Set.univ : Set (ArtinAllFields.Cx.Pl (UnderlyingNumberField 𝔫))) = 1
        from ArtinSoluble.Z.K.Ad.ev_ext fun w => by simp [ArtinSoluble.Z.K.Ad.ev_idem]]), rfl⟩
  obtain ⟨e, he⟩ := s2Bridge_ind (p := p) 𝔫.X (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) off W Sh.WeightEigenvalues.isLev_wild
  exact ⟨e, fun i => he _ i.2 (s2Bridge_notWild 𝔫 S i)⟩

end ArtinAllFieldsProofs.EfAuto.StageDecomposition
