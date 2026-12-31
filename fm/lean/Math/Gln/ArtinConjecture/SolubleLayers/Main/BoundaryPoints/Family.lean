import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.AxisOrigin
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Induced
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryData.Fields
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.ContinuityAndLevel
noncomputable section
namespace ArtinSoluble.Main.CrystallineBoundaryPoints
open R.Construct (mem_sup InOmega)
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti)
open ArtinGalois.Data (LieOverSamePlace Cosets AbsIrr Vax)
open D.FamilyExistence₇ (RegAt)
open IsLocalRing Iwasawa
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : Z.Base B.p} (M : G.Model Bz)

variable (Δ) in
structure Claims : Prop where
  c1 : Δ.d1.Claims
  c7 : Δ.d7.Claims
  c9 : Δ.d9.Claims
  cExists : ArtinGalois.Data.CExists Δ.d9
  axis : ArtinGalois.Data.AxisExist Δ.d9
  b2_4 : ArtinGalois.Data.PropB2_4 Δ.d9 Δ.d10

theorem Claims.inOmega (h : Claims Δ) : InOmega Δ.d10 Δ.d9.F := ⟨h.c1, h.c9, BoundaryDataConstruction.fd_F _, le_rfl, Δ.d10.hΩ.1⟩

theorem mapCoeff_onto {A A' W : Type} [CommRing A] [CommRing A'] [CommGroup W] [TopologicalSpace W] (e : A ≃+* A') :
    Function.Surjective (mapCoeff W e.toRingHom) := fun y =>
  ⟨mapCoeff _ e.symm.toRingHom y, ext_coeff fun U g => by rw [coeff_proj_mapCoeff, coeff_proj_mapCoeff]; exact e.apply_symm_apply _⟩

def toQ : M.Y.O →+* PadicHodge.Qp B.p := (ArtinGalois.Fam.Oof B c.Ep).subtype.comp M.eO.toRingHom
def ofS : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c →+* M.Y.𝕋 := M.e.symm.toRingHom.comp (algebraMap _ _)
def ofO : M.Y.O →+* M.Y.𝕋 := (ofS M).comp ((algebraMap c.O _).comp M.eO.toRingHom)

theorem toQ_injective : Function.Injective (toQ M) := Subtype.val_injective.comp M.eO.injective
theorem e_ofO_eq_algebraMap (a) : M.e (ofO M a) = algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) _ (algebraMap c.O _ (M.eO a)) := M.e.apply_symm_apply _

theorem origin_e (t) : origin G (M.e t) = M.eO (M.Y.origin t) := by
  rw [origin, RingHom.comp_apply, ← M.axis]; simp [R.Family.origin]

theorem axis_ofO_eq_algebraMap (a) : M.Y.axis (ofO M a) = algebraMap _ _ a := by
  refine mapCoeff_injective (f := M.eO.toRingHom) M.eO.injective (push_injective (p := B.p) (φ := M.toAxisHom) (fun x y h => ?_) ?_)
  · exact Multiplicative.toAdd.injective (funext fun i => by rw [← M.toWax_apply, h, M.toWax_apply])
  · rw [M.axis, e_ofO_eq_algebraMap, G.axis.αS, ArtinGalois.Fam.iwasawaAlgebraMap]
    simp

def toBar : M.Y.𝕋 →+* MvPowerSeries (Fin M.S.d) (ResidueField M.Y.O) :=
  ((coords (p := B.p) (ResidueField M.Y.O) (ContinuousMulEquiv.refl M.S.W)).toRingEquiv.toRingHom.comp (mapCoeff M.S.W (residue M.Y.O))).comp M.Y.axis

theorem ker_toBar : RingHom.ker (toBar M) = M.Y.𝔓 := RingHom.ker_equiv_comp ((mapCoeff M.S.W (residue M.Y.O)).comp M.Y.axis) _

variable (low : G.D.F = Δ.d9.F)
include low

theorem mem_K {x} : x ∈ M.S.K ↔ toAbsoluteGalois B.p x ∈ Gal Δ.d9.K := by rw [M.fits.K, G.datumOf.2.1, low]; rfl

theorem toAbsoluteGalois_mem_galois_sup {x} (h : x ∈ M.S.K) : toAbsoluteGalois B.p x ∈ Gal (Δ.d2.k ⊔ Δ.d9.F) := by
  have := (mem_K M low).1 h
  simp only [ArtinGalois.Data.I9.K, ArtinGalois.Data.Kf, mem_sup] at this ⊢; tauto

theorem hyp (h : Claims Δ) {τ} (hτ : LieOverSamePlace Δ.d2.E (Bz.inducedPlace τ).ideal Δ.d3.P) : BoundaryDataConstruction.Hyp Δ.d10 M.S Bz τ :=
  ⟨mem_K M low, by intro; rw [M.fits.F, low]; rfl, by intro; rw [M.fits.E, Δ.base.2.2.2.2]; rfl, M.fits.P, M.fits.c_L, h.c1, h.c7, h.c9, hτ⟩

open Classical in
theorem induced {A : Type} [CommRing A] (r : M.S.GK →* Matrix (ZMod B.p) (ZMod B.p) A) {H : Fld} (h1 : Δ.d2.kp ≤ H) (h2 : H ≤ Δ.d2.k ⊔ Δ.d9.F)
    (b : GQ → A) (hb : ∀ x ∈ Gal (H ⊔ Δ.d6.M), ∀ y ∈ Gal (H ⊔ Δ.d6.M), b (x * y) = b x * b y)
    (hr : ∀ g : M.S.GK, r g 0 0 = if M.S.rot g = 0 then b (toAbsoluteGalois B.p g) else 0) {s : Fin B.p → GQ} (hs : Cosets H (H ⊔ Δ.d6.M) s) :
    ∃ (P : Matrix (Fin B.p) (ZMod B.p) A) (Q : Matrix (ZMod B.p) (Fin B.p) A), P * Q = 1 ∧ ∀ (g : M.S.GK) x y, (P * r g * Q) x y =
      if (s x)⁻¹ * toAbsoluteGalois B.p g * s y ∈ Gal (H ⊔ Δ.d6.M) then b ((s x)⁻¹ * toAbsoluteGalois B.p g * s y) else 0 := by
  have m := fun g : M.S.GK => Gal_anti h2 (toAbsoluteGalois_mem_galois_sup M low g.2)
  have rot : ∀ g : M.S.GK, M.S.rot g = Δ.d6.c (toAbsoluteGalois B.p g) := fun g => by rw [M.fits.rot _ (M.S.K_le_F g.2), G.initialFamilyOf.2.2.1]
  have mM : ∀ {g}, g ∈ Gal H → (g ∈ Gal (H ⊔ Δ.d6.M) ↔ Δ.d6.c g = 0) := fun h =>
    mem_sup.trans ((and_iff_right h).trans ((Δ.d6.hM _).trans (and_iff_right (Gal_anti h1 h))))
  refine exists_conj r ((toAbsoluteGalois B.p).toMonoidHom.comp (Subgroup.subtype _)) _ b hb 0
    (fun g => (hr g).trans (if_congr (by rw [rot]; exact (mM (m g)).symm) rfl rfl)) s hs.2.1 fun x => ?_
  obtain ⟨t, ht, e⟩ := M.S.rot_surj (Δ.d6.c (s x))
  lift t to M.S.GK using M.S.Kω_le_K ht
  have k := Δ.d6.cocyc _ (Gal_anti h1 (inv_mem (m t)))
  refine ⟨t, _, (mM (mul_mem (inv_mem (m t)) (hs.1 x))).2 ?_, (mul_inv_cancel_left _ _).symm⟩
  rw [k _ (Gal_anti h1 (hs.1 x)), ← e, rot, ← k _ (Gal_anti h1 (m t)), inv_mul_cancel]
  exact (mM (one_mem _)).1 (one_mem _)

omit low in
theorem psi_eq (g : M.S.GK) (h : M.S.rot g = 0) :
    toQ M (M.Y.ψ 0 g) = (Δ.d8.ψ (toAbsoluteGalois B.p g)).val 0 0 ∧ residue _ (M.Y.ψ 0 g).val = 1 := by
  have hF := M.S.K_le_F g.2
  have m : toAbsoluteGalois B.p g ∈ Gal (G.D.kF ⊔ G.A.M) := mem_sup.2 ⟨mem_sup.2 ⟨(M.fits.E _).1 (M.S.K_le_E g.2), (M.fits.F _).1 hF⟩,
    (G.A.hM _).2 ⟨(M.fits.F _).1 hF, (M.fits.rot _ hF).symm.trans h⟩⟩
  have e : toQ M (M.Y.ψ 0 g) = (G.A.ψ (toAbsoluteGalois B.p g)).val 0 0 :=
    congrArg Subtype.val ((M.ψ g (M.S.K_le_kF g.2) h).trans (dif_pos (G.seed.2.2.1 _ m)))
  refine ⟨G.initialFamilyOf.1 ▸ e, (Ideal.Quotient.eq (y := 1)).2 fun u => ?_⟩
  obtain ⟨a, ha⟩ := u.exists_right_inv
  have := congrArg (‖toQ M ·‖) ha
  simp only [map_mul, map_sub, map_one, norm_one, norm_mul, e] at this
  exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (G.A.prop _ m) (show ‖toQ M a‖ ≤ 1 from (M.eO a).2.2)).ne this

theorem seed_conj : ∃ (P : Matrix (Fin B.p) (ZMod B.p) (PadicHodge.Qp B.p)) (Q : Matrix (ZMod B.p) (Fin B.p) (PadicHodge.Qp B.p)), P * Q = 1 ∧ Q * P = 1 ∧
    ∀ g : M.S.GK, (Δ.d8.r0 (toAbsoluteGalois B.p g)).val = P * (M.Y.seed.res (L := M.S.K.toSubgroup) M.S.K_le_kF).map (toQ M) g * Q := by
  obtain ⟨P, Q, pq, h⟩ := induced M low ((M.Y.seed.res (L := M.S.K.toSubgroup) M.S.K_le_kF).map (toQ M)) (H := Δ.d7.kk)
    ((R.Construct.field_le_largerField _).trans le_sup_right) (sup_le_sup_left (le_sup_left.trans (R.Construct.base_le Δ.d9)) _) (fun g => (Δ.d8.ψ g).val 0 0)
    (fun x hx y hy => by simp [Δ.d8.hψ.1.1 x hx y hy, Matrix.mul_apply]) (fun g => by
      change toQ M (if 0 = M.S.act g 0 then (M.Y.ψ 0 g).val else 0) = _
      by_cases k : M.S.rot g = 0
      exacts [by simp [R.Setting.act, k, psi_eq M g k], by simp [R.Setting.act, k, Ne.symm k]]) Δ.d8.cos
  generalize (M.Y.seed.res (L := M.S.K.toSubgroup) M.S.K_le_kF).map (toQ M) = r at h ⊢
  have qp := (Matrix.mul_eq_one_comm_of_equiv (ZMod.finEquiv B.p).toEquiv).1 pq
  refine ⟨P, Q, pq, qp, fun g => ?_⟩
  have u : IsUnit (P * r g * Q) := .of_mul_eq_one (P * r g⁻¹ * Q) (by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Q P, qp, Matrix.mul_one, Matrix.mul_assoc P, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one, pq])
  have k : ∀ (A : Matrix (Fin B.p) (Fin B.p) (PadicHodge.Qp B.p)) {_ : Decidable (IsUnit A)}, P * r g * Q = A →
      (if h : IsUnit A then h.unit else 1).val = P * r g * Q := by rintro _ _ rfl; rw [dif_pos u]; rfl
  exact k _ (Matrix.ext (h g))

def om : Subgroup M.S.GK := ((Gal Δ.d10.Ω).comap (toAbsoluteGalois B.p).toMonoidHom).subgroupOf _

theorem regAt' {A₀ A : Type} [CommRing A₀] [CommRing A] [IsDomain A] {ρ : Det M.S.GK (ZMod B.p) M.Y.𝕋} {f : M.Y.𝕋 →+* A} {r}
    (h : ρ.map f = .of r) {j : A₀ →+* A} (hj : Function.Injective j) {N : GQ → Matrix (Fin B.p) (Fin B.p) A₀} (hi : AbsIrr (Δ.d9.K ⊔ Δ.d10.Ω) N)
    {P : Matrix (Fin B.p) (ZMod B.p) A} {Q : Matrix (ZMod B.p) (Fin B.p) A} (pq : P * Q = 1) (hN : ∀ g : M.S.GK, (N (toAbsoluteGalois B.p g)).map j = P * r g * Q)
    {φ : M.S.GK} (hφ : (N (toAbsoluteGalois B.p φ)).charpoly.rootMultiplicity 1 = 1) : RegAt ρ (om M) φ (RingHom.ker f) := by
  obtain ⟨g, hg, hi⟩ := hi
  obtain ⟨g, rfl⟩ := (toAbsGaloisRat_surjective (p := B.p)).comp_left g
  exact regAt h hj (fun g => N (toAbsoluteGalois B.p g)) (by simp) pq hN (g := fun i => ⟨g i, (mem_K M low).2 (mem_sup.1 (hg i)).1⟩)
    (fun i => (mem_sup.1 (hg i)).2) hi (by simp) hφ

theorem exists_regular (h : Claims Δ) (hR : M.Reciprocity) {ρ} (hρ : R.IsRho M.Y ρ) : ∃ r, BoundaryDataConstruction.IsReg Δ.d10 r ∧
    RegAt ρ (om M) (Lines.inK _ (ofAbsGaloisRat B.p r * ofAbsGaloisRat B.p r)) (RingHom.ker M.Y.origin) ∧ RegAt ρ (om M) (Lines.inK _ (ofAbsGaloisRat B.p r * ofAbsGaloisRat B.p r)) M.Y.𝔓 := by
  have H := h.inOmega
  obtain ⟨a, hW, ha⟩ : ∃ a, ArtinGalois.Data.IsAbelianProPQuotient₂ (Δ.d2.k ⊔ Δ.d9.F ⊔ Δ.d6.M) Δ.d7.frakKCompositumM G.A.c0 Δ.d8.Pv M.S.d a ∧
      ∀ g : M.S.GK, M.S.rot g = 0 → M.S.ξ 0 g = .ofAdd (a (toAbsoluteGalois B.p g)) := by
    refine ⟨fun g i => G.A.a g (Fin.cast M.fits.d i), ?_, fun g k => funext (M.fits.ξ g g.2 k)⟩
    obtain ⟨-, -, -, c4, -, c6, c7⟩ := G.initialFamilyOf
    have e : Gal (Δ.d2.k ⊔ Δ.d9.F ⊔ Δ.d6.M) = Gal (G.D.kF ⊔ G.A.M) := Subgroup.ext fun g => by
      have : g ∈ Gal Δ.d9.F → (g ∈ Gal Δ.d2.k ↔ g ∈ Gal Δ.d2.E) := fun k => (R.Construct.mem_k (H.gal_le_gal_subfield k)).trans R.Construct.quadChar_eq_one
      simp only [ArtinGalois.Fam.Datum.kF, c4, low, Δ.base.2.2.2.2, mem_sup]; clear * - this; tauto
    rw [le_antisymm (BoundaryDataConstruction.le_of_gal e.ge) (BoundaryDataConstruction.le_of_gal e.le), ← c6, ← c7]
    have k : ∀ d (e : d = G.A.dW), ArtinGalois.Data.IsAbelianProPQuotient₂ (G.D.kF ⊔ G.A.M) G.A.Gv G.A.c0 G.A.Pv d fun g i => G.A.a g (Fin.cast e i) := by
      rintro _ rfl; exact G.A.isW
    exact k _ _
  obtain ⟨r, t, hr, ht, i0, i1, s0, s1⟩ := BoundaryDataConstruction.exists_reg H h.cExists h.axis h.b2_4 (H.ground.mem_FM_of_isComplexConjugation G.A.hc0) (H.ground.cx _ G.A.hc0).2.2.1 hW
  have e : r ^ 2 = toAbsoluteGalois B.p (Lines.inK M.S.K.toSubgroup (ofAbsGaloisRat B.p r * ofAbsGaloisRat B.p r)) := by
    obtain ⟨τ, -, e⟩ := exists_ind Bz Δ.d3.hP
    have m : ofAbsGaloisRat B.p r * ofAbsGaloisRat B.p r ∈ M.S.K.toSubgroup := ((hyp M low h (τ := τ) (by rw [e]; rfl)).fields hr).g₀_good.1
    rw [Lines.inK, dif_pos m]; simp [pow_two]
  rw [e] at s0 s1
  refine ⟨r, hr, ?_, ?_⟩
  · obtain ⟨P, Q, pq, -, k⟩ := seed_conj M low
    rw [← RingHom.ker_comp_of_injective _ (toQ_injective M)]
    exact regAt' M low (by rw [← Det.map_map, hρ.map_origin hR.imports, Det.map_of]; rfl) (j := .id _) Function.injective_id i0 pq k s0
  · let ι := ZMod.castHom (dvd_refl B.p) (ResidueField M.Y.O)
    let F := (coords (p := B.p) (ResidueField M.Y.O) (ContinuousMulEquiv.refl M.S.W)).toRingEquiv.toRingHom.comp (mapCoeff M.S.W (residue M.Y.O))
    have : IsDomain (MvPowerSeries (Fin M.S.d) (ResidueField M.Y.O)) := NoZeroDivisors.to_isDomain _
    obtain ⟨P, Q, pq, k⟩ := induced M low (M.Y.ind.map F) (((R.Construct.field_le_largerField _).trans H.kkp_le_field).trans le_sup_right) le_rfl
      (fun g => MvPowerSeries.map ι (ArtinGalois.Data.universalCharacterModP a g)) (fun x hx y hy => by simp [universalCharacterModP_eq, hW.hom x hx y hy]) (fun g => by
        change F (if 0 = M.S.act g 0 then algebraMap _ _ (M.Y.ψ 0 g).val * of M.Y.O (M.S.ξ 0 g) else 0) = _
        by_cases k : M.S.rot g = 0
        · rw [universalCharacterModP_eq, ← ha g k, M.S.coe_θ₀, ← coords_mapCoeff]
          simp [R.Setting.act, k, F, psi_eq M g k]
        · simp [R.Setting.act, k, Ne.symm k]) ht
    rw [← ker_toBar]
    refine regAt' M low (r := M.Y.ind.map F) (by rw [toBar, ← Det.map_map, (hR.r01.a ρ hρ).axis, Det.map_of]; rfl) (j := MvPowerSeries.map ι)
      (fun x y e => MvPowerSeries.ext fun n => ι.injective (congrArg (MvPowerSeries.coeff n) e)) i1 pq (fun g => Matrix.ext fun x y => ?_) s1
    rw [k, Matrix.map_apply, Vax, apply_ite (MvPowerSeries.map ι), map_zero]; rfl

omit low
variable {τ r : GQ} (H : BoundaryDataConstruction.Hyp Δ.d10 M.S Bz τ) (hr : BoundaryDataConstruction.IsReg Δ.d10 r) (fin : Module.Finite (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) G.fam.TT)
  {n : ℕ} (b : ArtinGalois.Fam.WeightGroup G.D × ArtinGalois.Fam.Dg G.D ≃ₜ* Multiplicative (Fin n → ℤ_[B.p]))

def toS : MvPowerSeries (Fin n) M.Y.O →+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c := (mapCoeff _ M.eO.toRingHom).comp (coords M.Y.O b).symm.toRingEquiv.toRingHom

theorem toS_bijective : Function.Bijective (toS M b) :=
  Function.Bijective.comp (g := mapCoeff _ M.eO.toRingHom) ⟨mapCoeff_injective M.eO.injective, mapCoeff_onto M.eO⟩ (coords M.Y.O b).symm.bijective

@[reducible] def rings : D.Rings (H.fields hr) :=
  letI := (ofO M).toAlgebra
  letI := (toQ M).toAlgebra
  { toFamily := M.Y
    O_injective := toQ_injective M
    O_range := ⟨c.Ep, c.fin, (M.eO.surjective.range_comp Subtype.val).trans Subtype.range_coe⟩
    axis_O := axis_ofO_eq_algebraMap M
    isLocalHom_axis :=
      have : IsLocalHom ((aug M.Y.O M.S.W).toRingHom.comp M.Y.axis) := .of_surjective _ fun a => ⟨ofO M a, by simp [axis_ofO_eq_algebraMap]⟩
      isLocalHom_of_comp _ (aug M.Y.O M.S.W).toRingHom
    n := n
    wt := ⟨(ofS M).comp (toS M b), fun a => congrArg (ofS M)
      ((congrArg (mapCoeff _ M.eO.toRingHom) ((coords M.Y.O b).symm.commutes a)).trans (mapCoeff_algebraMap _ a))⟩
    wt_finite := ((RingHom.Finite.of_surjective M.e.symm.toRingHom M.e.symm.surjective).comp (RingHom.finite_algebraMap.2 fin)).comp
      (.of_surjective _ (toS_bijective M b).2)
    wt_injective := fun x y e => (toS_bijective M b).1 (G.fam.inj (IsFractionRing.injective G.fam.A (FractionRing G.fam.A)
      (congrArg Subtype.val (M.e.symm.injective e)))) }

include low in
theorem exists_fam (h : Claims Δ) (hR : M.Reciprocity) : ∃ (r : _) (hr : BoundaryDataConstruction.IsReg Δ.d10 r) (Z : D.Fam (H.fields hr)),
    Z.toRings = rings M H hr fin b ∧ ∀ ρ, R.IsRho Z.toFamily ρ → ρ.map (algebraMap _ _) = .of Z.ρ := by
  obtain ⟨ρ, hρ, -⟩ := hR.r01.existsUnique
  obtain ⟨r, hr, h0, h1⟩ := exists_regular M low h hR hρ
  have : IsDomain (MvPowerSeries (Fin M.S.d) (ResidueField M.Y.O)) := NoZeroDivisors.to_isDomain _
  have hP : M.Y.𝔓.IsPrime := ker_toBar M ▸ RingHom.ker_isPrime _
  exact ⟨r, hr, D.FamilyExistence₇.exists_fam (hP := hP) (rings M H hr fin b) hR.r01 hρ h0 h1⟩

end ArtinSoluble.Main.CrystallineBoundaryPoints
