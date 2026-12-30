import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Genericity
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.EulerAxisPoint
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.OrdinaryEulerFactor
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.SphericalEulerFactor
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.RamifiedCharacter
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.PatchedFamilies
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p}

open Filter Topology Main.LayerFamilies
open Fam.Partner (moreF)
open ArtinGalois.Fam (WeightDiamondIwasawaAlgebra WeightGroup Dg Slice)
namespace Gen
section
open Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O V Λ W D A : Type} [CommRing O] [CommRing V] [CommRing Λ] [CommGroup W] [CommGroup D] [CommGroup A]
  [TopologicalSpace W] [TopologicalSpace D] [TopologicalSpace A]

variable (p) [IsFiniteZpModule p W] [IsFiniteZpModule p D] [IsFiniteZpModule p A] [PComplete p O] [PComplete p V]
include p

end

theorem zpFinite (G : Main.Ground Δ c) : IsFiniteZpModule J.p (WeightGroup G.D) := let ⟨_, ⟨e⟩⟩ := (moreF.weights J G.D c).1; .of_equiv e

theorem axis_kill (s : WeightDiamondIwasawaAlgebra G.D c) : G.axis.α (algebraMap (WeightDiamondIwasawaAlgebra G.D c) _ (kill s)) = algebraMap c.O _ (Iwasawa.aug c.O _ s) := by
  obtain ⟨⟨_, _, -, -, u, -⟩, -⟩ := moreF.rings J c
  have := (CompletedScalarExtension.pComplete moreF c).1
  have := zpFinite G
  exact (G.axis.αS _).trans (iwasawaAlgebraMap_kill J.p (fun h => (Z.WittSubring.norm_p (p := J.p)).ne (by
    rw [← (u _).1 h, ← PadicComplex.norm_extends]; exact congrArg _ (map_natCast (algebraMap (PadicAlgCl J.p) ℂ_[J.p]) _).symm)) _ _ s)

theorem slice_weight (hF : Main.FamilyTheorems) {b} (Sl : Slice G.axis b) : ∃ (I : Type) (_ : CommRing I) (_ : IsIntegrallyClosed I) (ι : I →+* Sl.Λ),
    Function.Injective ι ∧ ∃ (j : WeightDiamondIwasawaAlgebra G.D c →+* I) (r : I →+* I), wt Sl = ι.comp j ∧ (∀ a, r (r a) = r a) ∧ r.comp j = j.comp kill := by
  obtain ⟨⟨_, _, -, -, -, -, _, _, _, -⟩, -⟩ := moreF.rings J b.c'
  have := (CompletedScalarExtension.pComplete moreF c).1
  have := (CompletedScalarExtension.pComplete moreF b.c').2
  have := zpFinite G
  obtain ⟨_, -, ⟨_, -⟩, loc, -, -, -, hp, -⟩ := hF.f11_2a _ _ _ _ _ _ _ G.axis G.seed b Sl
  obtain ⟨δ, h⟩ := wt_G Sl
  exact ⟨G.A.IW b.c', inferInstance, Iwasawa.instIsIntegrallyClosed (p := J.p), algebraMap _ _, Sl.inj, exists_weight J.p _ _ _ G.axis.j δ
    (fun u => Sl.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ hp u)) (fun g u => not_unit g (loc.1 _ (by rwa [wt_eq] at u))) (wt_O Sl) h⟩

open Polynomial in
theorem at_place (hF : Main.FamilyTheorems) (M : Model G B) {v : QPlace} (hv : v.char = J.p) {k P} (E : IsEuler G B v k P) :
    ∃ h : G.fam.TT, h ≠ 0 ∧ ∀ b (Sl : Slice G.axis b), ∀ f > 0, ∃ d ≠ 0, ∀ χ y π (x : Sl.Λ →+* Ultra ℂ_[J.p]), HasAppr G χ y π →
      G.fam.Ext y (x.comp Sl.s) → (IsHida G v → ∀ᶠ n in NatHyperfilter, ¬ (π n).Unr v) → y h ≠ 0 → x d ≠ 0 → IsGenericAtPlace B π v P.natDegree f := by
  have := CompletedScalarExtension.finite hF moreF G
  have p0 : (J.p : ℂ_[J.p]) ≠ 0 := NeZero.ne _
  have q0 := pow_ne_zero k p0
  let i := algebraMap (PadicAlgCl J.p) ℂ_[J.p]
  refine (Rat.ratios (S := WeightDiamondIwasawaAlgebra G.D c) p0 Z.WittSubring.norm_p (algebraMap _ (Ultra ℂ_[J.p])) E.zero E.lead.choose_spec kill
    (i.comp ((Subring.subtype _).comp (Iwasawa.aug c.O _).toRingHom)) fun A fin => ?_).imp fun h => And.imp_right fun H b Sl f pos => ?_
  · obtain ⟨χ, e, π, ap, lin, ram, d, α, ne, eq, pw⟩ := exists_axis_point hF M hv fin
    refine ⟨i.comp (e.comp G.axis.α), fun s => congrArg i ((congrArg e (axis_kill s)).trans (lin _)), d, _, fun j => mul_ne_zero (ne j) q0,
      Polynomial.ext fun n => ?_, by simpa only [mul_div_mul_right _ _ q0] using pw⟩
    rw [coeff_map, coeff_scale]
    exact tendsto_nhds_unique ((E.val _ _ _ ap ram).2 n) (tendsto_nhds_of_eventually_eq (eq.mono fun _ e => by rw [e]))
  obtain ⟨I, _, _, ι, inj, j, r, eq, idem, comm⟩ := slice_weight hF Sl
  have := (hF.f11_2a _ _ _ _ _ _ _ G.axis G.seed b Sl).2.1
  have := ι.charZero
  have := inj.isDomain ι
  obtain ⟨d, d0, H⟩ := H I j r idem comm f pos
  refine ⟨ι d, (map_ne_zero_iff _ inj).2 d0, fun χ y π x ap ext ram yh xd => ?_⟩
  obtain ⟨α, ne, sp, pw⟩ := H (i.comp y) (x.comp ι)
    (fun t => (PadicComplex.norm_extends _ _).trans_le ((Fam.Tr.moduleFinite_and_norm_le_one hF moreF ap.choose_spec.1.1).2 t))
    (fun s => (congrArg x (RingHom.congr_fun eq s)).symm.trans ((congrArg x (wt_eq Sl s)).trans (ext.1 _))) ((_root_.map_ne_zero i).2 yh) xd
  obtain ⟨deg, lim⟩ := E.val _ _ _ ap ram
  have top : i.comp y P.leadingCoeff ≠ 0 := ne_zero_of_dvd_ne_zero (by rw [map_pow, map_natCast]; exact pow_ne_zero _ p0) (_root_.map_dvd _ E.lead.choose_spec)
  refine ⟨fun j => .mk0 _ (div_ne_zero (ne j) q0), ?_, fun n => ?_, fun a b n t e => pw n t ?_⟩
  · filter_upwards [deg, (lim P.natDegree).eventually_ne top] with m a b using natDegree_eq_of_le_of_coeff_ne_zero a (left_ne_zero_of_mul b)
  · simp only [Units.val_mk0, div_eq_mul_inv, coeff_scale, ← sp, coeff_map]
    exact ((lim n).mul_const _).congr fun m => by rw [inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ q0)]
  · rw [← div_div_div_cancel_right₀ q0, div_pow, div_eq_iff (pow_ne_zero _ (div_ne_zero (ne b) q0)), mul_comm]; exact e

theorem toW_ne_zero (hF : Main.FamilyTheorems) {𝔊 : ArtinGalois.Fam.Loci G.D c} (f : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 G.φ0) {h} (ne : h ≠ 0) : f.toW h ≠ 0 := fun z => by
  obtain ⟨H, C, rfl, h0, -⟩ := hF.up.spec J G.D c 𝔊 f.ok.1 f.can
  obtain ⟨χ, x, Fs, ap, n⟩ := ((moreF.fake J G.D c H C f.can h0).2 _ f).2.2.2.2.2.2.2.2.2.1 h ne
  obtain ⟨X, e, -⟩ := (hF.f8_0 _ _ _ _ _ f).2.2.2.2.1 χ x ap.1
  exact n ((map_eq_zero _).1 ((e.1 h).symm.trans ((congrArg X z).trans X.map_zero)))

end Gen

theorem exists_generic (hF : Main.FamilyTheorems) (M : Model G B) : ∃ h : G.fam.HeckeRingScalarExtension, h ≠ 0 ∧ ∀ b (Sl : ArtinGalois.Fam.Slice G.axis b), Sl.s h ≠ 0 →
    ∀ X : Z.Family B.toZ M.S.K Sl.Λ, G.IsPushedForwardFamily (S := M.S) X Sl.s {x | Sl.IsFiniteOrderSlicePoint x} → ∀ f > 0, ∃ d ≠ 0, ∀ x ∈ X.pts, x d ≠ 0 →
      ∀ C, Fam.IsLim B M.setting.basic M.S.K (X.π x) X.S₀ C → Fam.Generic B M.setting.basic M.S.K (X.π x) f := by
  obtain ⟨I, _, r, ch, cov⟩ := Gen.exists_reps (J := J) G.D.K
  have (i : I) : ∃ k P, IsEuler G B (r i) k P ∧ (P.natDegree = J.p ∨ P.natDegree + 1 = J.p ∧ IsHida G (r i)) := by
    by_cases h : IsHida G (r i)
    · obtain ⟨k, P, e, d⟩ := exists_euler_ord hF M (ch i) h; exact ⟨k, P, e, .inr ⟨d, h⟩⟩
    · obtain ⟨k, P, e, d⟩ := exists_euler_sph hF M (ch i) h; exact ⟨k, P, e, .inl d⟩
  choose k P E deg using this
  choose h h0 H using fun i => Gen.at_place hF M (ch i) (E i)
  refine ⟨G.fam.toW (∏ i, h i), Gen.toW_ne_zero hF _ (Finset.prod_ne_zero_iff.2 fun i _ => h0 i), fun b Sl sh X hX f pos => ?_⟩
  choose d d0 H using fun i => H i b Sl f pos
  choose! e e0 R using fun i (h : IsHida G (r i)) =>
    exists_ramified hF M (v := fun _ => r i) (Fam.FamilyFunctionalEquation.char_iff.2 (.of_forall fun _ => ch i)) (.of_forall fun _ => h) Sl hX pos
  classical
  refine ⟨_ * ((∏ i, d i) * ∏ i with IsHida G (r i), e i), mul_ne_zero sh (by simpa [Finset.prod_eq_zero_iff, d0] using e0), fun x hx xd O lim v hv => ?_⟩
  simp only [x.map_mul, map_prod x, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and, forall_const] at xd
  obtain ⟨χ, y, Fs, ap, ext, is⟩ := hX.forms x hx
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 ((Fam.FamilyFunctionalEquation.char_iff.1 hv).mono fun m => cov (v m))
  have same : ∀ᶠ m in NatHyperfilter, (X.π x m).pl (r i) = (X.π x m).pl (v m) := by
    filter_upwards [hi, is] with m e ⟨_, _, _, _, _, _, q⟩
    rw [q]; exact e.symm
  have eq : ∀ᶠ m in NatHyperfilter, (X.π x m).H B.ι (r i) = (X.π x m).H B.ι (v m) := same.mono fun m e => by simp only [Z.Form.H, e]
  have R (q) := R i q x hx (xd.2.2 i q) O lim
  obtain ⟨α, dg, l, pw⟩ := H i χ y _ x ⟨Fs, ap, is⟩ ext (R · |>.1)
    (fun z => xd.1 ((ext.1 _).trans (by rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i) z, map_zero]))) (xd.2.1 i)
  refine ⟨_, α, (dg.and eq).mono fun _ h => h.2 ▸ h.1, fun n => (l n).congr' (eq.mono fun _ e => congrArg (·.coeff n) e), pw, ?_⟩
  rw [M.setting.N_eq]
  refine (deg i).imp_right (And.imp_right fun q => ?_)
  obtain ⟨g, m, ne⟩ := (R q).2
  obtain ⟨s, hs⟩ := (same.mono fun m e => (C.Zeta.place_eq_iff_exists_smul (X.π x m).K).1 e).choice
  have a : ∃ a : M.S.K.toSubgroup, a.1 • Place.ofSeq J.p (fun _ => r i) = Place.ofSeq J.p v :=
    ⟨⟨_, (lim.field s).2 (hs.mono fun _ h => h.1)⟩, (Place.ofSeq_smul ..).trans (Place.ofSeq_congr (hs.mono fun _ h => h.2))⟩
  obtain ⟨a, ha⟩ := a
  exact ⟨a * g * a⁻¹, by rw [← ha]; simpa [Place.mem_I_smul, mul_assoc] using m, by simpa using ne⟩

end ArtinSoluble.L.PatchedFamilies
