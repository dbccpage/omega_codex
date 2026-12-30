import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.ExtensionOfScalars
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.HeckeCharacters
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.InducedEulerFactor
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Places
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.KatzSeries.Reciprocity
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
open scoped Classical
variable {D : D.Fields B.p} {F : Z.Flip Bz} {𝒞 : Z.Coeffs Bz} (hF : FamilyTheorems) (hM : AuxiliaryFamilyStatements) {L : D.TotallyRealLayer} (fits : G.Fits D.toSetting)

theorem coe_ind (le : G.D.K ≤ G'.D.K) (ψ : GQ → Qp B.p) {g} (hg : g ∈ Gal G'.D.K) :
    algebraMap _ ℂ_[B.p] (if g ∈ grpM G then ψ g else 0) = Set.indicator (Gal (G'.D.K ⊔ G'.A.M)) (fun g => (ψ g : ℂ_[B.p])) g := by
  rw [apply_ite (algebraMap _ _), map_zero]; exact if_congr (mem_M_iff le hg).symm rfl rfl

include hM in
theorem hasLog_baseChange {D : R.Setting B.p} (fits : G.Fits D) (hB : Bz.Fits) (le : G.D.K ≤ G'.D.K) {η : G.A.Wax →* (Qp B.p)ˣ} {n : ℕ} (hη : ∀ g, η g ^ B.p ^ n = 1) (fin : IsOfFinOrder η) {f} (hf : G.A.IsPi η f)
    (r : D.GK →* Matrix (ZMod B.p) (ZMod B.p) (Qp B.p)) (hr : ∀ g, r g 0 0 = if toAbsoluteGalois B.p g ∈ grpM G then psiEta η (toAbsoluteGalois B.p g) else 0) :
    ∀ᶠ v in Z.almostAll, ∃ a, RamanujanSelberg.Sat (pl _ v) f a ∧ ∀ φ, v.IsFrob φ →
      HasLog ((Z.ofRoots (a.map (· ^ (Z.resDeg (Gal G'.D.K) v / Z.resDeg (Gal G.D.K) v)))).map Bz.ι) fun n =>
        ∑ b, Set.indicator (Gal (G'.D.K ⊔ G'.A.M)) (fun g => (psiEta η g : ℂ_[B.p])) ((G'.A.t b)⁻¹ * (φ ^ Z.resDeg (Gal G'.D.K) v) ^ n * G'.A.t b) := by
  let π : D.GK →* GQ := (toAbsoluteGalois B.p).toMonoidHom.comp (Subgroup.subtype _)
  have lift : ∀ g ∈ Gal G.D.K, ∃ x, π x = g := fun g h => ⟨⟨ofAbsGaloisRat B.p g, (fits.K _).2 (by rwa [toAbsGaloisRat_ofAbsGaloisRat])⟩, toAbsGaloisRat_ofAbsGaloisRat ..⟩
  have cj := fun (G' : Ground Δ c) (le : G.D.K ≤ G'.D.K) => CrystallineBoundaryPoints.exists_conj r π (grpM G) _ (psiEta_char hη).mul 0 hr G'.A.t
    (fun x y h => G'.A.cos.2.1 x y ((mem_M_iff le (mul_mem (inv_mem (G'.A.cos.1 x)) (G'.A.cos.1 y))).2 h))
    fun x => (lift _ (FrobeniusInertiaGalois₂.Gal_anti le (G'.A.cos.1 x))).imp fun _ e => ⟨1, one_mem _, by rw [e, mul_one]⟩
  have qp := fun P Q => (Matrix.mul_eq_one_comm_of_equiv (R := Qp B.p) (A := P) (B := Q) (ZMod.finEquiv B.p).toEquiv).1
  have pol : ∀ g, G.A.Pol η (π g) = (r g).charpolyRev := fun g => by
    obtain ⟨P, Q, pq, h⟩ := cj G le_rfl
    have u : IsUnit (P * r g * Q) := .of_mul_eq_one (P * r g⁻¹ * Q) (by
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ Q P, qp _ _ pq, Matrix.mul_one, Matrix.mul_assoc P, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one, pq])
    have k : ∀ A {_ : Decidable (IsUnit A)}, P * r g * Q = A → (if h : IsUnit A then h.unit else 1).val = P * r g * Q := by rintro _ _ rfl; rw [dif_pos u]; rfl
    refine (congrArg Matrix.charpolyRev (k _ (Matrix.ext fun i j => (h g i j).trans
      (if_congr .rfl (by simp [psiEta, psi, ArtinGalois.Fam.F0.psiEta]) rfl)))).trans ?_
    have := Matrix.charpoly_mul_comm' (P * r g) Q
    rw [← Matrix.mul_assoc, qp _ _ pq, one_mul, ZMod.card, Fintype.card_fin] at this
    rw [← Matrix.reverse_charpoly, mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) this, Matrix.reverse_charpoly]
  have key := (hM.seed B G.D G.A η f G.seed.1 G.seed.2.1 fin hf).2.1
  obtain ⟨cu, ⟨sp, -⟩, -⟩ := hf
  filter_upwards [tendsto_place_cofinite _ sp, eventually_unr ((FrobeniusInertiaGalois₂.isOpen_Gal G'.D.K).mem_nhds (Gal G'.D.K).one_mem),
    (eventually_ne_atTop B.p).comap QPlace.char] with v ⟨a, ha⟩ hI' hp
  have hI : v.I ≤ G.D.K.fixingSubgroup := fun i h => FrobeniusInertiaGalois₂.Gal_anti le (hI' i h)
  refine ⟨a, ha, fun φ hφ => ?_⟩
  have m : φ ^ Z.resDeg (Gal G.D.K) v ∈ Gal G.D.K := (frob_mem hφ hI _).2 dvd_rfl
  obtain ⟨g, hg⟩ := lift _ m
  have e := key _ v.ideal _ a (fun k => hp (QPlace.char_eq_of_mem B.fp.out (natCast_mem_place_iff.1 k))) ⟨inferInstance, rfl⟩
    ⟨inv_mem m, by rw [qN_eq_absNorm_pl, absNorm_place, ← inv_pow]; exact frob_pow (v := v) (q := v.char) (g := φ⁻¹) hφ _⟩ (satAt cu sp ha)
  rw [inv_inv, ← hg, pol, show ArtinGalois.Fam.hp B a = Z.ofRoots (a.map B.iC.symm) by simp [ArtinGalois.Fam.hp, Z.ofRoots]] at e
  have dv : Z.resDeg (Gal G.D.K) v * (Z.resDeg (Gal G'.D.K) v / Z.resDeg (Gal G.D.K) v) = _ := Nat.mul_div_cancel' (Z.resDeg_dvd (FrobeniusInertiaGalois₂.Gal_anti le) v)
  have d0 : Z.resDeg (Gal G'.D.K) v / Z.resDeg (Gal G.D.K) v ≠ 0 := deg_ne (ovDeg le v)
  generalize Z.resDeg (Gal G'.D.K) v / Z.resDeg (Gal G.D.K) v = d at dv d0
  have hg : π (g ^ d) = φ ^ Z.resDeg (Gal G'.D.K) v := by rw [map_pow, hg, ← pow_mul, dv]
  refine (congrArg₂ HasLog ?_ (funext fun n => ?_)).mp
    ((hasLog_iff (s := fun n => ((r g ^ d).map (algebraMap _ ℂ_[B.p]) ^ n).trace)).2 ⟨Newton.coeff_zero _, Newton.newton _⟩)
  · rw [T.KatzSeriesTwists.rev_map, rev_pow e d0]
    have : ∀ z, algebraMap _ ℂ_[B.p] (B.iC.symm z) = Bz.ι z := fun z => (hB.ι _).symm.trans (by simp)
    simp only [Z.ofRoots, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
      map_C, map_X, map_pow, Polynomial.map_pow, this]
  · obtain ⟨P, Q, pq, h⟩ := cj G' le
    rw [← Matrix.map_pow, ← AddMonoidHom.map_trace, ← map_pow, ← map_pow, ← one_mul (r _), ← qp _ _ pq, ← Matrix.trace_mul_cycle, Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.diag, h, map_pow, hg]
    exact coe_ind le _ (t_mem G' (pow_mem ((frob_mem hφ hI' _).2 dvd_rfl) n) b b)

variable {Y : ArtinSoluble.D.Data D} (k : Link G Y.toFam)

structure Link.Axis : Prop where
  origin : ∀ t, Y.origin (k.e t) = k.eO (CrystallineBoundaryPoints.origin G t)
  pt : ∀ (f : Iwasawa Y.O D.W →ₐ[Y.O] Qp B.p) (n : ℕ), (∀ g, f (Iwasawa.of _ g) ^ B.p ^ n = 1) → ∃ η e, G.A.EvI (c := c) η e ∧ (∀ g, η g ^ B.p ^ n = 1) ∧
    (∀ t, e (G.axis.α t) = f (Y.axis (k.e t))) ∧ ∀ g, f (Y.ind g 0 0) = if toAbsoluteGalois B.p g ∈ grpM G then psiEta η (toAbsoluteGalois B.p g) else 0

open Iwasawa

theorem exists_chars {p m : ℕ} [Fact p.Prime] {O V W : Type} [CommRing O] [PComplete p O] [CommGroup V] [CommGroup W] [TopologicalSpace V] [TopologicalSpace W]
    (b : V × W ≃ₜ* Multiplicative (Fin m → ℤ_[p])) (f : Iwasawa O (V × W) →+* Qp p)
    (h : ∀ i, ∃ n : ℕ, f (of O (b.symm (.ofAdd (Pi.single i 1)))) ^ p ^ n = 1) : ∃ (μ : V →* (Qp p)ˣ) (δ : W →* (Qp p)ˣ),
      IsOfFinOrder μ ∧ IsOfFinOrder δ ∧ (∀ g, f (of O g) = (μ g.1 : Qp p) * δ g.2) ∧ ∃ U, ∀ x, proj U x = 0 → f x = 0 := by
  have : IsFiniteZpModule p (V × W) := .of_equiv b
  have : ContinuousMul (V × W) := Topology.IsInducing.continuousMul b b.toHomeomorph.isInducing
  choose n hn using h
  obtain ⟨N, hN⟩ := Finite.exists_le n
  obtain ⟨F, F1, F2⟩ : ∃ F : Iwasawa O (V × W) →+* Qp p, (∀ a, F (algebraMap O _ a) = f (algebraMap O _ a)) ∧ ∀ g, F (of O g) = f (of O g) ^ p ^ N :=
    ⟨f.comp (push O ⟨powMonoidHom (p ^ N), continuous_pow _⟩).toRingHom, by simp, fun g => (congrArg f (push_of _ g)).trans (by rw [← map_pow, ← map_pow]; rfl)⟩
  have k : ∀ i, F (of O (b.symm (.ofAdd (Pi.single i 1)))) = 1 := fun i => by rw [F2, ← pow_mul_pow_sub p (hN i), pow_mul, hn, one_pow]
  have e := ringHom_ext_basis b ⊥ (F := F) (F' := f.comp ((algebraMap O _).comp (aug O _).toRingHom)) (fun i => sub_eq_zero.2 (k i)) (by simp [F1]) (by simp [k])
  have e : ∀ g, f (of O g) ^ p ^ N = 1 := fun g => by simp [← F2, e]
  let θ := (f.toMonoidHom.comp (of O)).toHomUnits
  refine ⟨θ.comp (.inl ..), θ.comp (.inr ..), ?_, ?_, fun g => ?_, ⟨_, IsFiniteZpModule.isOpen_range_pow (p := p) (G := V × W) N⟩, fun x hx => ?_⟩
  iterate 2 exact isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ N, NeZero.pos _, MonoidHom.ext fun _ => Units.ext (e _)⟩
  · change _ = f (of O (g.1, 1)) * f (of O (1, g.2)); rw [← map_mul, ← map_mul, Prod.fst_mul_snd]
  · refine ((ker_proj (p := p) _).trans_le (c := RingHom.ker f) (Ideal.span_le.2 ?_)) hx
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; simp [e]

include hF hM in
theorem good_locus {D : Datum B} {𝔊 : ArtinGalois.Fam.Loci D c} {φ} (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ) : ∃ d, 𝓕.x0 d ≠ 0 ∧ ∀ (χ : ArtinGalois.Fam.Arith D) (x : 𝓕.TT →+* Qp B.p),
    x (algebraMap _ _ d) ≠ 0 → IsOfFinOrder χ.μ → ArtinGalois.Fam.EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) _)) → ∃ Fs, 𝓕.Appr χ x Fs := by
  obtain ⟨H, C, rfl, h, -⟩ := hF.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨⟨-, -, -, -, _, -, ⟨J, -, -, hJ, -⟩, -, u, -⟩, -, -, -, g0, -⟩ := (hM.fake B D c H C 𝓕.can h).2 φ 𝓕
  obtain ⟨d, dJ, d0⟩ := (hJ _ 𝓕.x0).1 g0
  refine ⟨d, d0, fun χ x n fin ev => ?_⟩
  have cl : 𝓕.Cl χ x := ⟨(hJ _ (x.comp (algebraMap 𝓕.A _))).2 ⟨d, dJ, n⟩, fin, ev⟩
  exact (u χ (x.comp (algebraMap 𝓕.A _)) cl).1.imp fun Fs a => ⟨cl, a.1, a.2.mono fun _ => And.right⟩

open scoped Classical in
theorem model_axis (M : G.Model Bz) (f : Iwasawa M.Y.O M.S.W →+* Qp B.p) (hO : ∀ o, f (algebraMap _ _ o) = CrystallineBoundaryPoints.toQ M o) (n : ℕ) (h : ∀ g, f (of _ g) ^ B.p ^ n = 1) :
    ∃ η e, G.A.EvI (c := c) η e ∧ (∀ g, η g ^ B.p ^ n = 1) ∧ (∀ t, e (G.axis.α t) = f (M.Y.axis (M.e.symm t))) ∧
      ∀ g, f (M.Y.ind g 0 0) = if toAbsoluteGalois B.p g ∈ grpM G then psiEta η (toAbsoluteGalois B.p g) else 0 := by
  let i : G.A.Wax →ₜ* M.S.W := ⟨⟨⟨fun x => .ofAdd fun i => x.toAdd (Fin.cast M.fits.d i), rfl⟩, fun _ _ => rfl⟩,
    continuous_ofAdd.comp (continuous_pi fun _ => (continuous_apply _).comp continuous_toAdd)⟩
  have inv : i.comp M.toAxisHom = .id _ := DFunLike.ext _ _ fun x => Multiplicative.toAdd.injective (funext (M.toWax_apply x))
  refine ⟨((f.toMonoidHom.comp (of _)).comp i.toMonoidHom).toHomUnits, f.comp ((mapCoeff _ M.eO.symm.toRingHom).comp (push _ i).toRingHom),
    ⟨fun o => by simp [hO, CrystallineBoundaryPoints.toQ], fun g => by simp⟩, fun g => Units.ext (h _), M.e.surjective.forall.2 fun t => congrArg f ?_, fun g => ?_⟩
  · change mapCoeff _ _ (push _ i _) = _
    rw [← M.axis, push_push, inv, push_id, mapCoeff_mapCoeff, M.eO.symm_toRingHom_comp_toRingHom, mapCoeff_id, M.e.symm_apply_apply]
  have m := (M.fits.K g).1 g.2
  have r : toAbsoluteGalois B.p g ∈ grpM G ↔ M.S.rot g = 0 := by
    rw [← mem_M_iff le_rfl m, mem_sup, G.A.hM, M.fits.rot _ (M.S.K_le_F g.2)]
    exact ⟨(·.2.2), (⟨m, FrobeniusInertiaGalois₂.Gal_anti G.D.hFK m, ·⟩)⟩
  change f (if 0 = M.S.act g 0 then algebraMap _ _ (M.Y.ψ 0 g).val * of _ (M.S.ξ 0 g) else 0) = _
  rw [apply_ite f]
  refine if_ctx_congr (by rw [r, R.Setting.act, mul_zero, add_zero, eq_comm]) (fun k => ?_) fun _ => f.map_zero
  rw [f.map_mul, hO, (CrystallineBoundaryPoints.psi_eq M g (r.1 k)).1, psiEta, psi, G.initialFamilyOf.1,
    show M.S.ξ 0 g = i (G.A.xi (toAbsoluteGalois B.p g)) from Multiplicative.toAdd.injective (funext (M.fits.ξ g g.2 (r.1 k)))]
  rfl

theorem exists_link (M : G.Model Bz) {τ r} {H : BoundaryDataConstruction.Hyp Δ.d10 M.S Bz τ} {hr : BoundaryDataConstruction.IsReg Δ.d10 r} (Y : ArtinSoluble.D.Data (H.fields hr)) {fin n b}
    (e : Y.toRings = CrystallineBoundaryPoints.rings M H hr fin (n := n) b) : ∃ k : Link G Y.toFam, k.Axis ∧ IsWeightDiamondCoordinates G Y.toRings k.e ∧
      ∀ v w, Place.ofSeq B.p v ∉ M.S.pR → (∀ n, Lies (v n).ideal (w n)) → (Y.H (Place.ofSeq B.p v)).map k.e.symm.toRingHom = G.fam.FamilyHeckePolynomial w := by
  obtain @⟨⟨R⟩⟩ := Y
  obtain rfl : R = _ := e
  let _ := (CrystallineBoundaryPoints.toQ M).toAlgebra
  exact ⟨⟨M.e.symm, M.eW.symm, M.eO.symm,
    fun t => M.eW.symm_apply_eq.2 ((M.extendedEquiv_algebraMap _).trans (congrArg G.fam.toW (M.e.apply_symm_apply t))).symm,
    fun o => congrArg (fun o => CrystallineBoundaryPoints.ofS M (algebraMap c.O _ o)) (M.eO.apply_symm_apply o).symm, fun o => congrArg Subtype.val (M.eO.apply_symm_apply o)⟩,
    ⟨fun t => M.eO.eq_symm_apply.2 ((CrystallineBoundaryPoints.origin_e M _).symm.trans (congrArg (CrystallineBoundaryPoints.origin G) (M.e.apply_symm_apply t))),
      fun f => model_axis M f.toRingHom f.commutes⟩, isWeightDiamondCoordinates_rings M H hr fin b, M.H⟩

end ArtinSoluble.Main.LayerFamilies
