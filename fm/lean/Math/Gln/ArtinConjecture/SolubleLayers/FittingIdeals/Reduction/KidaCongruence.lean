import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.FreeLevels
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
noncomputable section
namespace ArtinSoluble.R.Red
open Iwasawa Setting
variable {p : ℕ} [Fact p.Prime] {D : Setting p} (X : Slice D) {S₁ S S' : Set (Place p)} {U U' : LimitField p}
  {L : D.Layer} {w : Place p}

variable (S₁) in
abbrev IwasawaAlgebraOfT : Type := Iwasawa X.Λbar (D.T S₁)

variable (S₁) in
abbrev TwistedRepOverT : MatRep D.GK (ZMod p) (IwasawaAlgebraOfT X S₁) := D.Vtw X.toSliceRing (D.toT S₁)

scoped instance : CA.IsCNL X.Λbar :=
  CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk X.𝔓) Ideal.Quotient.mk_surjective

scoped instance [IsFiniteZpModule p (D.T S₁)] : CA.IsCNL (IwasawaAlgebraOfT X S₁) := {}

def ev (hU : U ≤ D.K) (h : S₁ ⊆ S) : Iwasawa X.Λ (Cl U.toSubgroup S) →+* IwasawaAlgebraOfT X S₁ :=
  (mapCoeff _ (Ideal.Quotient.mk X.𝔓)).comp (push X.Λ (D.toTorus hU h)).toRingHom

theorem VT_apply_eq_of_mul_algebraMap (g : D.GK) (i j) : TwistedRepOverT X S₁ g i j = of X.Λbar (D.toT S₁ g) * algebraMap _ _ (X.V g i j) := by
  by_cases h : i = D.act g j <;> simp [Vtw, V_apply, θtw, h]

theorem toTorus_toCl (hU : U ≤ D.K) (h : S₁ ⊆ S) (g : U.toSubgroup) :
    D.toTorus hU h (toCl _ S g) = D.toT S₁ ⟨g, hU g.2⟩ := by
  change D.classGroupToMinusQuotient S₁ (Cl.map (K := D.K.toSubgroup) (L := U.toSubgroup) hU h (toCl _ S g)) = _
  rw [← cl_coe, Cl.map_cl _ _ g.2, cl_of_mem (hU g.2)]; rfl

theorem ev_push (hU : U ≤ D.K) (h : S₁ ⊆ S) (hU' : U'.toSubgroup ≤ U.toSubgroup) (h' : S ⊆ S') (x) :
    ev X hU h (push X.Λ (Cl.map hU' h') x) = ev X (U := U') (le_trans hU' hU) (h.trans h') x := by
  simp only [ev, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, toTorus, ← push_push,
    System.push_push_map]

theorem isRep_VT_of_pPlaces_subset [IsFiniteZpModule p (D.T S₁)] (hp : pPlaces p ⊆ S₁) : (TwistedRepOverT X S₁).IsRep (IwasawaAlgebraOfT X S₁) S₁ :=
  Vtw_isRep _ hp fun _ ⟨_, hw, hg⟩ => toTor_inertia hw hg

theorem isLocallyConstant_toGal (L : D.Layer) : IsLocallyConstant L.toGal :=
  (IsLocallyConstant.iff_exists_open _).2 fun h => ⟨_, L.U.isOpen.preimage (f := fun x : D.GK => (h : 𝔾 p)⁻¹ * x)
    (by fun_prop), by simp, fun _ hx => (L.toGal_eq.2 hx).symm⟩

theorem coe_branch (L : D.Layer) (R : Type) [CommRing R] (b : Bool) (g : D.GK) :
    (D.branch R b g : R) = (L.branchGal b (L.toGal g) : ℤ) := by cases b <;> simp [Layer.branchGal]

theorem unram_top : UnramOutside D.K D.Kω S := fun w _ _ hg => D.K1_le_Kω (D.K1_unram w ⟨hg.1, D.K_le_F hg.2⟩)

theorem isRep_branch {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {ρ : MatRep D.GK (ZMod p) R}
    (h : ρ.IsRep A S) (b : Bool) : (ρ.twist (D.branch R b)).IsRep A S := by
  refine h.twist ?_ fun g ⟨w, hw, hg⟩ => Units.ext ?_
  · simp only [coe_branch (⊤ : D.Layer)]
    exact .of_isLocallyConstant ((isLocallyConstant_toGal ⊤).comp fun a => (((⊤ : D.Layer).branchGal b a : ℤ) : R))
  · rw [coe_branch ⊤, (⊤ : D.Layer).toGal_eq_one.2 (unram_top w hw ⟨hg, g.2⟩)]; simp

theorem twistBy_eq {G : Type} [CommGroup G] [TopologicalSpace G] (π : D.GK →ₜ* G) (b : Bool) :
    (X.V.twist (D.branch _ b)).twistBy π = (D.Vtw X.toSliceRing π).twist (D.branch _ b) := by
  ext g i j
  by_cases h : i = D.act g j <;> simp [MatRep.twistBy_apply, Vtw, V_apply, θtw, h, mul_left_comm]

theorem univ_isRep [IsFiniteZpModule p (Cl D.K.toSubgroup S)] (hp : pPlaces p ⊆ S) (b : Bool) :
    (D.univ X.V b S).IsRep (Iwasawa X.Λbar (Cl D.K.toSubgroup S)) S := by
  rw [univ, twistBy_eq]
  exact isRep_branch (Vtw_isRep _ hp fun g ⟨_, hw, hg⟩ => by rw [← cl_coe]; exact cl_eq_one_of_mem_I hw hg) b

theorem univ_map_apply {R : Type} [CommRing R] (f : Iwasawa X.Λbar (Cl D.K.toSubgroup S) →+* R) (b g i j) :
    (D.univ X.V b S).map f g i j = D.branch R b g * (f (of X.Λbar (toCl _ S g)) * f (algebraMap _ _ (X.V g i j))) := by
  rw [MatRep.map_apply, Matrix.map_apply, MatRep.twistBy_apply, MatRep.twist_apply, Matrix.smul_apply, smul_eq_mul,
    RingHom.map_mul, RingHom.map_mul, RingHom.map_mul, map_branch, map_branch, mul_left_comm]

theorem res_res {R : Type} [CommRing R] {K L M : Subgroup (𝔾 p)} (ρ : MatRep K (ZMod p) R) (h : L ≤ K) (h' : M ≤ L) :
    (ρ.res h).res h' = ρ.res (h'.trans h) := rfl

variable {X}

theorem mk_sqrtEps (g : D.GK) : Ideal.Quotient.mk X.𝔓 (algebraMap ℤ_[p] X.Λ (D.sqrtEps g)) = 1 := by
  have : (D.sqrtEps g : ℤ_[p]) - 1 ∈ RingHom.ker PadicInt.toZMod := by simp [D.sqrtEps_spec.2.1]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
  obtain ⟨c, hc⟩ := this
  rw [sub_eq_iff_eq_add.1 hc]; simp

theorem ev_euler (hX : X.Laws) (t : Bool) (hL : L.Safe) (h : S₁ ⊆ S) (hw : w ∉ X.level L) {φ : L.U.toSubgroup}
    (hφ : w.IsFrob L.U φ) :
    ev X L.le_K h ((X.layerMeasureSystem t L).euler S w φ) = (1 - TwistedRepOverT X S₁ ⟨φ, L.le_K φ.2⟩).det := by
  have e : (ev X L.le_K h).comp (algebraMap X.Λ _) = (algebraMap X.Λbar _).comp (Ideal.Quotient.mk X.𝔓) := by
    ext a; simp [ev]
  have H : ((X.layerMeasureSystem t L).H w).map (Ideal.Quotient.mk X.𝔓) = (X.V ⟨φ, L.le_K φ.2⟩).charpolyRev := by
    rw [← hX.HL_axis L hL w (fun h => hw (X.subset_level L h)) (fun h => by
      by_contra c; exact hw (by simp [Slice.level, c, pR, h])) _ hφ]
    simp only [Slice.layerMeasureSystem, eulerPoly, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, map_mul, mk_sqrtEps]
    simp
  rw [System.apply_euler, e, ← Polynomial.map_map, H, Polynomial.eval_map, Matrix.charpolyRev,
    ← Polynomial.coe_eval₂RingHom, RingHom.map_det]
  congr 1; rw [map_sub, map_one]; congr 1; ext i j
  rw [VT_apply_eq_of_mul_algebraMap, mul_comm]; simp [ev, toTorus_toCl]

theorem map_push_VT (h : S₁ ⊆ S) : (TwistedRepOverT X S).map (push X.Λbar (Tor.map _ D.c h)).toRingHom = TwistedRepOverT X S₁ := by
  ext g i j; simp [VT_apply_eq_of_mul_algebraMap]

theorem det_ne_zero (hp : pPlaces p ⊆ S₁) (hU : U ≤ D.K) (hw : D.Good w) {φ : D.GK} (hφ : w.IsFrob U φ) :
    (1 - TwistedRepOverT X S₁ φ).det ≠ 0 := by
  intro h
  apply ((harmless_iff hU hw.1 hφ).1 ((harmless_bot (X := X.toSliceRing)).2 hw)).det_notMem (one_pow 2)
  have := congrArg (push X.Λbar (Tor.map _ D.c hp)).toRingHom h
  rw [RingHom.map_det, map_sub, map_one, RingHom.mapMatrix_apply, ← MatRep.map_apply, map_push_VT, map_zero] at this
  rwa [one_smul]

theorem exists_level (L : D.Layer) (h : IsLevel D.K S₁) : ∃ S, S₁ ⊆ S ∧ IsLevel D.K S ∧ (∀ w ∈ S \ S₁, D.Good w) ∧
    UnramOutside D.K L.U S ∧ (D.CStable S₁ → D.CStable S) := by
  obtain ⟨T, hT, hu⟩ := L.U.exists_level
  refine ⟨S₁ ∪ {w ∈ T | D.Good w}, Set.subset_union_left, h.union ⟨fun g hg w hw =>
    ⟨hT.stable g trivial w hw.1, (D.good_smul (D.K_le_F hg)).2 hw.2⟩, hT.finite.subset (Set.image_mono fun _ h => h.1)⟩,
    fun w hw => (hw.1.resolve_left hw.2).2, fun w hw => ?_, fun hc w hw => hw.imp (hc w) fun hw =>
      ⟨hT.stable _ trivial w hw.1, (D.good_smul D.c_mem_F).2 hw.2⟩⟩
  by_cases hg : D.Good w
  · exact inf_le_left.trans (hu w fun h => hw (.inr ⟨h, hg⟩))
  · exact L.unram w (fun k => hw (.inl (h.pPlaces_subset k))) hg

theorem bal (t : Bool) (hU : U ≤ D.K) (hS : IsLevel D.K S) : IsBalanced (D.side t) U S (S \ (D.side t).P) :=
  .xi (by simpa using hU.trans D.K_le_E) (hS.mono hU)

variable [IsFiniteZpModule p (D.T S₁)]

theorem span_ev_Θ (hX : X.Laws) (t b : Bool) (hS : D.IsModulus S) (h : S₁ ⊆ S) :
    ((TwistedRepOverT X S₁).twist (D.branch _ b)).selmerDetIdeal (IwasawaAlgebraOfT X S₁) S (S \ (D.side t).P) = Ideal.span {ev X le_rfl h (X.Θ t b S)} := by
  have := System.zpFinite hS.toIsLevel
  let f := (push X.Λbar (D.toTorus le_rfl h)).toRingHom
  have : IsLocalHom f := ⟨(isLocalHom_push _).1⟩
  have hρ := univ_isRep X hS.pPlaces_subset b
  have e : (D.univ X.V b S).map f = (TwistedRepOverT X S₁).twist (D.branch _ b) := by
    ext g i j
    rw [univ_map_apply, MatRep.twist_apply, Matrix.smul_apply, VT_apply_eq_of_mul_algebraMap]
    simp only [f, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_of, toTorus_toCl, AlgHom.commutes, smul_eq_mul]
  rw [← e, hρ.selmerDetIdeal_map (bal t le_rfl hS.toIsLevel) f f (fun _ => rfl), ← hρ.span_selDet (bal t le_rfl hS.toIsLevel)]
  obtain ⟨u, hu⟩ := hX.truth t b S hS
  rw [← MatRep.SelmerDeterminant, ← hu, Ideal.span_singleton_mul_right_unit u.isUnit, Ideal.map_span, Set.image_singleton]
  simp [f, ev, push_mapCoeff]

theorem relIndex_Kω : D.Kω.toSubgroup.relIndex D.K = 2 := by
  refine Subgroup.index_eq_two_iff.2 ⟨D.σK, fun b => ?_⟩
  have h : ∀ g : D.GK, g ∈ D.Kω.toSubgroup.subgroupOf D.K ↔ D.ω g = 1 := fun g => D.mem_Kω.trans (and_iff_right g.2)
  rw [h, h]
  rcases Int.units_eq_one_or (D.ω b) with e | e <;> simp [e]

theorem span_ev_top (hX : X.Laws) (t : Bool) (hp : pPlaces p ⊆ S₁) (hm : D.IsModulus S) (h : S₁ ⊆ S) :
    ((TwistedRepOverT X S₁).res (L := (⊤ : D.Layer).U.toSubgroup) (⊤ : D.Layer).le_K).selmerDetIdeal (IwasawaAlgebraOfT X S₁) S (S \ (D.side t).P) =
      Ideal.span {ev X (⊤ : D.Layer).le_K h (X.ΘL t ⊤ S)} := by
  have z := (hX.Z2 t S hm).map (ev X le_rfl h)
  rw [ev_push, map_mul] at z
  rw [Ideal.span_singleton_eq_span_singleton.2 z, ← Ideal.span_singleton_mul_span_singleton, ← span_ev_Θ hX t _ hm,
    ← span_ev_Θ hX t _ hm, show (TwistedRepOverT X S₁).twist (D.branch _ false) = TwistedRepOverT X S₁ by ext; simp]
  refine Selmer.selIdeal_res_quadratic (L := (⊤ : D.Layer).U) D.p_ne_two (bal t le_rfl hm.toIsLevel) _ unram_top ((isRep_VT_of_pPlaces_subset X hp).mono h) relIndex_Kω
    (fun g hg => Units.ext (by simp [(D.mem_Kω.1 hg).2])) fun g hg => Units.ext ?_
  simp [(Int.units_eq_one_or (D.ω g)).resolve_left fun e => hg (D.mem_Kω.2 ⟨g.2, e⟩)]

theorem span_ev_unram (hX : X.Laws) (t : Bool) (hL : L.Safe) (hp : pPlaces p ⊆ S₁) (hm : D.IsModulus S) (h : S₁ ⊆ S)
    (hu : UnramOutside (⊤ : D.Layer).U L.U S) :
    ((TwistedRepOverT X S₁).res (L := L.U.toSubgroup) L.le_K).selmerDetIdeal (IwasawaAlgebraOfT X S₁) S (S \ (D.side t).P) =
      Ideal.span {ev X L.le_K h (X.ΘL t L S)} := by
  have z := map_dvd (ev X (⊤ : D.Layer).le_K h) (hX.Z3 t L ⊤ le_top hL S (hm.toIsLevel.mono D.Kω_le_K) hm.R_subset hu)
  rw [map_natCast, CharP.cast_eq_zero, zero_dvd_iff, map_sub, sub_eq_zero, ev_push, map_pow] at z
  have k := Selmer.selIdeal_res_pExt D.p_ne_two (bal t (⊤ : D.Layer).le_K hm.toIsLevel) (Layer.isGalPExt (le_top : L ≤ ⊤)) hu
    (((isRep_VT_of_pPlaces_subset X hp).mono h).res (L := (⊤ : D.Layer).U.toSubgroup) (⊤ : D.Layer).le_K) (CharP.cast_eq_zero _ _)
  rw [res_res, span_ev_top hX t hp hm h] at k
  rw [z, ← Ideal.span_singleton_pow, k]

theorem span_ev_ΘL (hX : X.Laws) (t : Bool) (hL : L.Safe) (h1 : D.IsModulus S₁) :
    ((TwistedRepOverT X S₁).res (L := L.U.toSubgroup) L.le_K).selmerDetIdeal (IwasawaAlgebraOfT X S₁) S₁ (S₁ \ (D.side t).P) =
      Ideal.span {ev X L.le_K subset_rfl (X.ΘL t L S₁)} := by
  obtain ⟨S, h, hS, good, hu, -⟩ := exists_level L h1.toIsLevel
  have hpR : D.pR ⊆ S₁ := Set.union_subset h1.pPlaces_subset h1.R_subset
  have hρ := isRep_VT_of_pPlaces_subset X h1.pPlaces_subset
  have big := span_ev_unram hX t hL h1.pPlaces_subset ⟨hS, h1.R_subset.trans h⟩ h
    fun w hw g hg => hu w hw ⟨hg.1, D.Kω_le_K hg.2⟩
  have hT : IsPrimeSet L.U (S \ S₁) := (hS.toIsPrimeSet.diff h1.stable).mono L.le_K
  obtain ⟨n, v, hv⟩ := hT.exists_reps
  choose φ hφ using fun i => (v i).exists_isFrob L.U
  let ψ : Fin n → L.U.toSubgroup := fun i => ⟨φ i, (hφ i).mem⟩
  have nr := (hX.Z1_layer t L hL).mono (h1.toIsLevel.mono L.le_K) hpR
  have z := congrArg (ev X L.le_K subset_rfl) (nr.lower_meas (hS.mono L.le_K) h)
  rw [ev_push, map_mul, nr.eul_eq_prod hT.stable hv hφ fun i => (hv.mem i).2, map_prod, Slice.layerMeasureSystem_meas,
    Finset.prod_congr rfl fun i _ => ev_euler hX t hL subset_rfl (fun k => (hv.mem i).2 (hpR (X.level_subset L k)))
      (φ := ψ i) (hφ i)] at z
  have hρL := hρ.res (L := L.U.toSubgroup) L.le_K
  have g := Selmer.span_Xi_level D.p_ne_two (bal t L.le_K hS).le (h1.toIsLevel.mono L.le_K) (hS.mono L.le_K) h hρL hv (φ := ψ) hφ
  rw [(hρL.mono h).span_selDet (bal t L.le_K hS), big, z, Ideal.span_singleton_eq_span_singleton] at g
  rw [← hρL.span_selDet (bal t L.le_K h1.toIsLevel), Ideal.span_singleton_eq_span_singleton]
  exact (g.of_mul_left (.refl _) (Finset.prod_ne_zero_iff.2 fun i _ =>
    det_ne_zero h1.pPlaces_subset L.le_K (good _ (hv.mem i)) (hφ i))).symm

end ArtinSoluble.R.Red
