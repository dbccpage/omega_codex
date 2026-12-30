import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.WittVectorChart
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.Chart
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.Points
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Multivectors.Germ
open ArtinGalois.Fam hiding NatHyperfilter₂
open ArtinGaloisProofs.F9_germ Iwasawa Filter Polynomial
open DworkFamily.St (Ql)
open Fam.Partner (moreF)
open Main.LayerFamilies (pl place_surjective₃ natCast_mem_place_iff)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝔊 : Loci D c} {𝓕 : FamilyThroughAnchor 𝔊 φ0} {R : Type} [CommRing R] {g : 𝓕.TT →+* R}

variable (hF : Main.FamilyTheorems)
include hF

variable (𝓕) in
theorem exists_wittScalar_cover {i : (Fam.Tr.coef c).WW ≃+* c.WW} (hi : ∀ w, (i w).1 = w.1) {h : 𝓕.TT} (h0 : h ≠ 0) :
    ∃ (m : ℕ) (wt : MvPowerSeries (Fin m) (Fam.Tr.coef c).WW →+* 𝓕.HeckeRingScalarExtension), IsCover wt {y | 𝓕.ClW y ∧ y (𝓕.toW h) ≠ 0} ∧
      (∀ w, wt (.C w) = 𝓕.sW (algebraMap _ _ (i w))) ∧ ∀ j, ∃ g, wt (1 + .X j) = 𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) _ (of c.O g)) := by
  obtain ⟨_, _⟩ := Main.LayerFamilies.CompletedScalarExtension.pComplete moreF c
  have := zW moreF.weights D c
  have fin := (hecke_finite_and_exists_approximant_ne_zero 𝓕 hF).1
  have prod {V : Type} [CommGroup V] [TopologicalSpace V] {m} (e : V ≃ₜ* Multiplicative (Fin m → ℤ_[J.p])) :
      Nonempty (V × Dg D ≃ₜ* Multiplicative (Fin (m + D.r) → ℤ_[J.p])) :=
    ⟨.trans (.mk' (e.toHomeomorph.prodCongr (.refl (Dg D))) fun _ _ => Prod.ext (map_mul e ..) rfl)
      (.symm (.mk' (Fin.appendHomeomorph (X := ℤ_[J.p]) m D.r).symm fun _ _ => rfl))⟩
  obtain ⟨m, ⟨b⟩⟩ := (moreF.weights J D c).1
  obtain ⟨b⟩ := prod b
  have : IsDomain (WeightDiamondIwasawaAlgebra D c) := 𝓕.inj.isDomain
  have : IsDomain (MvPowerSeries (Fin (m + D.r)) c.WW) := NoZeroDivisors.to_isDomain _
  have : IsDomain (SrW D c) := (coords c.WW b).toMulEquiv.isDomain
  have inj : Function.Injective 𝓕.sW := CA.includeRight_injective_of_finite (O := WeightDiamondIwasawaAlgebra D c) (T := 𝓕.TT) (W := SrW D c)
    (fun x y e => 𝓕.inj (IsFractionRing.injective 𝓕.A (FractionRing 𝓕.A) (congrArg Subtype.val e)))
    (mapCoeff_injective (f := oW c) fun x y h => Subring.subtype_injective _ ((cstQ J.p).injective (by simp only [← Main.LayerFamilies.CompletedScalarExtension.subtype_oW_eq_cstQ, h])))
  have := exists_cover i b 𝓕.sW (CA.includeRight_finite (O := WeightDiamondIwasawaAlgebra D c) (T := 𝓕.TT) (W := SrW D c)) inj
  obtain ⟨wt, f, inj, wC, wX⟩ := this
  have wX (j) := (wX j).trans (wittChartMap_of 𝓕 _)
  obtain ⟨a, n, good⟩ := exists_good hF.up moreF.fake 𝓕
  refine ⟨_, wt, ⟨f, inj, 𝓕.toW (h * algebraMap _ _ a), fun z => ?_, fun y lin roots ne => ?_⟩, wC, fun j => ⟨_, wX j⟩⟩
  · obtain ⟨x, hx, -⟩ := (data 𝓕 hF).uniq
    obtain ⟨χ, x, _, ap, n⟩ := (hecke_finite_and_exists_approximant_ne_zero 𝓕 hF).2 _ (mul_ne_zero h0 (ne_zero_of_map (f := x) ((RingHom.congr_fun hx a).trans_ne n)))
    obtain ⟨y, e, -⟩ := (hF.f8_0 J _ c _ _ 𝓕).2.2.2.2.1 χ _ ap.1
    exact n ((map_eq_zero (cstQ J.p)).1 ((e.1 _).symm.trans ((congrArg y z).trans y.map_zero)))
  have lin : ∀ w : c.WW, y (𝓕.sW (algebraMap _ _ w)) = w.1 := i.surjective.forall.2 fun w => (congrArg y (wC w)).symm.trans ((lin w).trans (hi w).symm)
  have linO (o : c.O) : y.comp 𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) _ (algebraMap _ _ o)) = cstQ J.p o :=
    (congrArg y ((Algebra.TensorProduct.tmul_one_eq_one_tmul (R := WeightDiamondIwasawaAlgebra D c) _).trans (congrArg 𝓕.sW (mapCoeff_algebraMap (oW c) o)))).trans (lin _)
  have := exists_point (O := c.O) (T := 𝓕.TT) fin b (cstQ J.p) (y.comp 𝓕.toW) (fun o => ⟨_, (linO o).symm⟩)
    fun j => (roots j).imp fun n => (congrArg (y · ^ J.p ^ n) (wX j)).symm.trans
  obtain ⟨x, e, roots⟩ := this
  have := Main.LayerFamilies.exists_chars (O := c.O) b (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) _)) roots
  obtain ⟨μ, δ, fμ, fδ, ev, U, hU⟩ := this
  have := (moreF.weights J D c).2.2.2.1 μ δ fμ fδ
  obtain ⟨χ, rfl, rfl, -⟩ := this
  have ne := (e _).symm.trans_ne ne
  rw [_root_.map_ne_zero, map_mul, mul_ne_zero_iff] at ne
  exact ⟨⟨χ, x, ⟨good (x.comp (algebraMap _ _)) ne.2, fμ, fun o => (cstQ J.p).injective ((e _).symm.trans (linO o)), ev,
    fun _ => ⟨U, fun z h => by rw [hU z h, norm_zero]; positivity⟩⟩, e, lin⟩, (e h).trans_ne ((_root_.map_ne_zero _).2 ne.1)⟩

namespace Chart
variable (U : Chart 𝓕)

theorem overW : ∃ j : 𝓕.HeckeRingScalarExtension →+* U.fam.HeckeRingScalarExtension, j.Finite ∧ ((∀ t, j (𝓕.toW t) = U.fam.toW (U.q t)) ∧
    ∀ w : c.WW, j (𝓕.sW (algebraMap _ _ w)) = U.fam.sW (algebraMap _ _ w)) ∧ ∀ (R : Type) [CommRing R] (κ : 𝓕.HeckeRingScalarExtension →+* R) (f : U.fam.TT →+* R),
      (∀ t, κ (𝓕.toW t) = f (U.q t)) → ∃ ι : U.fam.HeckeRingScalarExtension →+* R, ι.comp j = κ ∧ ∀ t, ι (U.fam.toW t) = f t := by
  obtain ⟨_, _⟩ := Main.LayerFamilies.CompletedScalarExtension.pComplete moreF c
  have := zW moreF.weights D c
  have := zW moreF.weights U.D₂ c
  have := (exists_chart_over_wittVectors (V := SrW D c) (V₂ := SrW U.D₂ c) (hecke_finite_and_exists_approximant_ne_zero U.fam hF).1 U.is (push c.WW U.ν).toRingHom (push_surjective U.sur) (push_surjective U.sur)
    fun s => (Main.LayerFamilies.push_coeff (oW c) U.ν.1 U.ν.2 s).trans (congrArg (mapCoeff _ (oW c)) (Main.LayerFamilies.iwasawaAlgebraMap_id U.ν.1 U.ν.2 s))).2
  obtain ⟨j, fin, a, b, lift⟩ := this
  refine ⟨j, fin, ⟨a, fun w => (b _).trans (congrArg U.fam.sW ((push c.WW U.ν).commutes w))⟩, fun R _ κ f e => lift R κ f e
    (Germ.ker_le J.p (ν := U.ν) (f := κ.comp 𝓕.sW) fun g h => (congrArg κ (wittChartMap_of 𝓕 g)).trans ((e _).trans ((congrArg f (U.is.comm _)).trans ?_)))⟩
  have : push c.O U.ν (of c.O g) = 1 := by rw [push_of, h, MonoidHom.map_one]
  exact (congrArg (f.comp (algebraMap (WeightDiamondIwasawaAlgebra U.D₂ c) _)) this).trans (RingHom.map_one _)

variable {B : Z.Base J.p} {L : LimitField J.p} {Y : Z.Family B L 𝓕.HeckeRingScalarExtension} {Y₂ : Z.Family B L U.fam.HeckeRingScalarExtension} (hX : Y₂.IsClassicalPointFamily U.fam)
include hX

theorem conj (hY : Y.IsClassicalPointFamily 𝓕) {j : 𝓕.HeckeRingScalarExtension →+* U.fam.HeckeRingScalarExtension}
    (hj : (∀ t, j (𝓕.toW t) = U.fam.toW (U.q t)) ∧ ∀ w : c.WW, j (𝓕.sW (algebraMap _ _ w)) = U.fam.sW (algebraMap _ _ w))
    {y} (m : U.fam.ClW y ∧ y (U.fam.toW (U.q (algebraMap _ _ U.h))) ≠ 0) : y.comp j ∈ Y.pts ∧ ∀ᶠ m in NatHyperfilter, (Y₂.π y m).IsConj 1 (Y.π (y.comp j) m) := by
  obtain ⟨χ, x, Gs, e, a, is⟩ := hX.forms y (hX.pts.ge m.1)
  have n := (_root_.map_ne_zero _).1 ((e.1 _).symm.trans_ne m.2)
  have ex : 𝓕.Ext (x.comp U.q) (y.comp j) := ⟨fun t => (congrArg y (hj.1 t)).trans (e.1 _), fun w => (congrArg y (hj.2 w)).trans (e.2 w)⟩
  have m : y.comp j ∈ Y.pts := hY.pts.ge ((U.cl a.1 n).imp fun _ h => ⟨_, h.1, ex⟩)
  obtain ⟨ψ, x', Fs, e', b, is'⟩ := hY.forms _ m
  obtain rfl : x' = x.comp U.q := RingHom.ext fun t => (cstQ J.p).injective ((e'.1 t).symm.trans (ex.1 t))
  obtain ⟨_, Hs, b, bc⟩ := U.appr _ _ _ b n
  refine ⟨m, ?_⟩
  filter_upwards [is, is', bc, Main.LayerFamilies.appr_unique hF moreF b a (bc.mono fun _ h => h.2.2.2.1) (is.mono fun _ h => (Main.LayerFamilies.euler_sat moreF h).2.1)] with m is is' bc u
  obtain ⟨G, -, e⟩ := Main.LayerFamilies.euler_sat moreF is
  obtain ⟨G', -, e'⟩ := Main.LayerFamilies.euler_sat moreF is'
  exact ⟨fun g => by rw [G, G', U.K_eq]; simp, (u.and (same U.K_eq bc).2).mono fun v ⟨u, a, s, t⟩ => by rw [one_smul, e' v a s, e v a (u a t)]⟩

theorem eulerW (hg : IsGerm 𝓕 g) {f : _ →+* R} (e : f.comp U.q = g) {v : QPlace} (hv : ↑J.p ∈ v.ideal) :
    (∀ y ∈ Y₂.pts, ∀ᶠ m in NatHyperfilter, ∀ u, pl U.D₂.K u = pl _ v → (Y₂.π y m).Unr u) ∧ ∀ Q, EulerAt 𝓕 g (pl _ v) Q → ∀ u : ℕ → QPlace,
      (∀ᶠ m in NatHyperfilter, pl U.D₂.K (u m) = pl _ v) → ∀ i, ∃ (n : ℕ) (a : _), n ≠ 0 ∧ f a = n * Q.coeff i ∧
        (B.Fits → ∀ y ∈ Y₂.pts, Ultra.HasLim (fun m => n * ((Y₂.π y m).H B.ι (u m)).coeff i) (y (U.fam.toW a))) := by
  obtain ⟨n, P, Q, n0, eQ, hQ, k⟩ := U.exists_euler hF hg e hv
  refine ⟨fun y m => ?_, fun Q' h u hu i => ⟨n, P.coeff i, n0, by rw [← coeff_map, eQ, U.euler_unique hF hg h hQ]; rfl, fun fits y m => ?_⟩⟩ <;>
    obtain ⟨χ, x, Fs, e, a, is⟩ := hX.forms y m <;> obtain ⟨a, s, l⟩ := k χ x Fs a (is.mono fun _ h => (Main.LayerFamilies.euler_sat moreF h).2.1)
  · filter_upwards [s, is] with m s is u e using (Main.LayerFamilies.Pol.of_sat moreF is (e ▸ s)).1
  have l := (l i).const_mul (n : Ql J.p)
  rw [coeff_smul, smul_eq_mul, mul_inv_cancel_left₀ (by simpa), coeff_map] at l
  rw [e.1]
  refine (Ultra.hasLim_const_iff.2 (((continuous_algebraMap _ ℂ_[J.p]).tendsto _).comp l)).congr ?_
  filter_upwards [s, is, hu] with m s is e
  have hι (z) : B.ι z = algebraMap (Ql J.p) _ (J.iC.symm z) := .trans (by simp) (fits.ι _)
  rw [Function.comp, map_mul, map_natCast, Z.Form.H, (Fam.Tr.euler_satAt moreF is).2.2 _ _ (e ▸ s), ← coeff_map]
  simp [hp, Z.ofRoots, Polynomial.map_multiset_prod, hι]

omit hF hX in
theorem nil (ho : 𝓕.χ0.IsOrigin) (hg : IsGerm 𝓕 g) {f : _ →+* R} (e : f.comp U.q = g) : ∀ d, IsNilpotent (f (algebraMap (WeightDiamondIwasawaAlgebra U.D₂ c) _ (of c.O d)) - 1) :=
  U.sur.forall.2 fun d => by
    have := hg.nil (algebraMap (WeightDiamondIwasawaAlgebra D c) _ (of c.O d) - 1) (by rw [RingHom.map_sub, isPt_base moreF.weights 𝓕.hx0 ho]; simp)
    rw [RingHom.map_sub, RingHom.map_sub, RingHom.map_one, RingHom.map_one, ← e] at this
    rw [← push_of]
    exact (congrArg (fun t => IsNilpotent (f t - 1)) (U.is.comm _)).mp this

end Chart
end ArtinSoluble.L.Multivectors.Germ
