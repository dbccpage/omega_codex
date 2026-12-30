import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.EulerPolynomialDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.HeckePolynomials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.FamilyStatements
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.CentralCharacterUnits
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.FrobeniusValues
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.ArtinMapTransfer
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.ScalarConstants
namespace ArtinSoluble.L.PatchedFamilies
open Filter Topology Polynomial Main.LayerFamilies
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {v : QPlace}

namespace Small
set_option synthInstance.maxHeartbeats 200000
open NumberField LocalCorrespondence Fam.Tr
open ArtinGalois.Fam (Datum IsCentralCharacterAvatar IsForm)
variable {D : Datum J} {ar : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem inertia {w} (W : Z.Weil D.K v w) {u} (d : LF.deg u = 0) : W.θ u ∈ v.I := fun z => by
  obtain ⟨Φ, e⟩ := Z.Form.FC.exists_frob (lf w)
  have a := (Z.PadicHeckeCharacter.isFrob_iff.1 (W.frob Φ e)).2 (W.θ (Φ * u) • z)
  have b := (Z.PadicHeckeCharacter.isFrob_iff.1 (W.frob (Φ * u) (by rw [Z.Weil.deg_mul, e, d, add_zero]))).2 (W.θ (Φ * u) • z)
  simpa [mul_smul] using sub_mem a b

theorem exists_unit (L : IsLocalLanglandsData ar ε r) (hp : (J.p : AlgebraicIntegers₃) ∈ v.ideal) : ∃ (e : LocalCorrespondence.Ext (lf (pl D.F v)) (lf (pl D.K v))) (u : _)
    (y : ((pl D.F v).adicCompletionIntegers D.F)ˣ), e.Over ∧ LF.deg u = 0 ∧ e.nm (ar _ u).1 = y.1.1 ∧ ¬ IsOfFinOrder y := by
  obtain ⟨e, he⟩ : ∃ e : LocalCorrespondence.Ext (lf (pl D.F v)) (lf (pl D.K v)), e.Over := WeilDeligneDictionary.WeilDeligneExtensionRestriction.ex_ext (pl D.K v)
  have lt : ‖(J.p : (pl D.K v).adicCompletion D.K)‖ < 1 := by
    simpa only [map_natCast] using (FinitePlace.norm_lt_one_iff_mem (K := D.K) (v := pl D.K v) (x := J.p)).2 (natCast_mem_place_iff.2 hp)
  have n : ‖((J.p + 1 : ℕ) : (pl D.K v).adicCompletion D.K)‖ = 1 := by
    rw [Nat.cast_succ, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using lt.ne), norm_one, max_eq_right lt.le]
  obtain ⟨u, hu⟩ : ∃ u, (ar (lf (pl D.K v)) u).1 = (J.p + 1 : ℕ) :=
    ((L.1 (lf (pl D.K v))).1 (.mk0 _ (norm_ne_zero_iff.1 (n.trans_ne one_ne_zero)))).imp fun _ => congrArg Units.val
  have n : ‖(ar _ u).1‖ = 1 := hu ▸ n
  have one := (ArtinGaloisProofs.F8R_T.norm_iff _ _).1 (ArtinGaloisProofs.DegreeOneTowerBaseChange.norm_extension_norm_eq_one e n)
  obtain ⟨y, ey⟩ := (Valuation.valuationSubring.integers (Valued.v (R := (pl D.F v).adicCompletion D.F))).isUnit_of_one' (x := ⟨_, one.le⟩) one
  have ey : e.nm (ar _ u).1 = y.1.1 := (congrArg Subtype.val ey).symm
  refine ⟨e, u, y, he, ?_, ey, fun f => ?_⟩
  · rw [(L.1 _).2.1] at n; exact (zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (mod_cast (HeightOneSpectrum.one_lt_absNorm (pl D.K v)).ne')).1 n
  obtain ⟨m, pos, f⟩ := f.exists_pow_eq_one
  have f : e.nm (ar _ u).1 ^ m = 1 := ey ▸ congrArg (·.1.1) f
  have : CharZero (lf (pl D.F v)).K := charZero_of_injective_algebraMap (algebraMap D.F ((pl D.F v).adicCompletion D.F)).injective
  rw [hu, ← map_natCast e.f, ArtinGaloisProofs.l3b.norm_embedding_eq_pow_deg] at f; norm_cast at f
  simp [pos.ne', (ArtinGaloisProofs.l3b.deg_pos (h := D.hFK) e he).ne', J.fp.out.ne_zero] at f

theorem fin_torsion {A : Type} [CommGroup A] {a : A} (f : IsOfFinOrder (a : A ⧸ CommGroup.torsion A)) : IsOfFinOrder a :=
  (QuotientGroup.eq_one_iff a).1 f.eq_one'

theorem isOfFinOrder_of_mk_atPlace {w : D.P} {y} (f : IsOfFinOrder (QuotientGroup.mk (ArtinGalois.Fam.atv w y) : ArtinGalois.Fam.WeightGroup D)) : IsOfFinOrder y := by
  simpa only [ArtinGalois.Fam.atv, Pi.mulSingle_eq_same] using (fin_torsion (a := ArtinGalois.Fam.atv w y) f).apply w

theorem fin_j (hF : Main.FamilyTheorems) {A : ArtinGalois.Fam.F0 D} {j} (h : A.IsWeightToAxisArtinMap j) {w} (f : IsOfFinOrder (j w)) : IsOfFinOrder w :=
  ((hF.f10_0 _ _ A).2 j h).1.isOfFinOrder_iff.1 f

theorem slice_of {b} (Sl : ArtinGalois.Fam.Slice G.axis b) (w : ArtinGalois.Fam.WeightGroup G.D) :
    Sl.s (G.fam.toW (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) _ (Iwasawa.of c.O (w, 1)))) = algebraMap (G.A.IW b.c') Sl.Λ (Iwasawa.of _ (G.axis.j w)) := by
  have e : Iwasawa.mapCoeff _ (ArtinGalois.Fam.oW c) (Iwasawa.of c.O (w, (1 : ArtinGalois.Fam.Dg G.D))) = Iwasawa.of c.WW (w, 1) := Iwasawa.mapCoeff_of ..
  refine ((congrArg Sl.s ((CompletedScalarExtension.toW_algebraMap _).trans (congrArg G.fam.sW e))).trans (Sl.sG w 1)).trans ?_
  simp only [MonoidHom.map_one, Units.val_one, RingHom.map_one, mul_one]

theorem fin_slice {b} (Sl : ArtinGalois.Fam.Slice G.axis b) {w : G.A.Wax} (f : IsOfFinOrder (algebraMap (G.A.IW b.c') Sl.Λ (Iwasawa.of _ w))) : IsOfFinOrder w :=
  (Iwasawa.of_injective (p := J.p) (A := b.c'.WW) (G := G.A.Wax)).isOfFinOrder_iff.1
    ((Function.Injective.isOfFinOrder_iff (f := (algebraMap (G.A.IW b.c') Sl.Λ).toMonoidHom) Sl.inj).1 f)

set_option maxHeartbeats 800000 in
theorem infinite (hF : Main.FamilyTheorems) (hp : (J.p : AlgebraicIntegers₃) ∈ v.ideal) (h : IsHida G v) (W : Z.Weil G.D.K v (pl _ v)) {b} (Sl : ArtinGalois.Fam.Slice G.axis b)
    {ζ} (hζ : G.fam.IsCen ζ) : ∃ u g, LF.deg u = 0 ∧ ¬ IsOfFinOrder (Sl.s (G.fam.toW (ζ g))) ∧ g.1 = ofAbsGaloisRat J.p (W.θ u) := by
  obtain ⟨ar, ε, r, L⟩ : ∃ a ε r, IsLocalLanglandsData a ε r := (LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2.2.1
  have m : pl G.D.F v ∈ G.D.P := by simpa only [IsHida, Datum.LiesAbovePlaceSet₂, place_lies_over_iff G.D.hFK, exists_eq_right] using h
  have ex := exists_unit (D := G.D) (v := v) L hp
  refine ex.elim fun e k => k.elim fun u k => k.elim fun y k => ?_
  have he := k.1; have d := k.2.1; have nm := k.2.2.1; have inf := k.2.2.2
  have mem : ofAbsGaloisRat J.p (W.θ u) ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D := by
    change toAbsoluteGalois _ _ ∈ G.D.K.fixingSubgroup; rw [toAbsGaloisRat_ofAbsGaloisRat]; exact (W.mem u).2
  refine ⟨u, ⟨_, mem⟩, d, fun f => inf ?_, rfl⟩
  have k := ((hF.f8_2b _ _ _ _ _ G.fam).2 ζ hζ).2 (fun w _ => (hF.f10_1 _ _ _ _ _ G.seed).1.2 w) ar ε r L (pl G.D.K v) W.i u (W.θ u) ⟨_, mem⟩
  have k := (k (natCast_mem_place_iff.2 hp) W.isOver d (W.img u) rfl).2 ⟨_, m⟩ e y he nm
  rw [k, slice_of] at f
  have f := fin_slice Sl f
  have := isOfFinOrder_of_mk_atPlace (fin_j hF G.axis.hj f)
  split_ifs at this; exacts [this, this.of_inv]
end Small

end ArtinSoluble.L.PatchedFamilies
