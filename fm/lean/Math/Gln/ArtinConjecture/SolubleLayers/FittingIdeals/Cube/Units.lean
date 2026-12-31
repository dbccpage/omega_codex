import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.LayersAtPoint
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.EulerFactors
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Congruences
namespace ArtinSoluble.R.Cube
open Setting System Iwasawa

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} {t : Bool} {L B : D.Layer}
  {Q : Finset D.Probe} {y : D.Pt X.toSliceRing} {S : Set (Place p)} {C : Type} [CommRing C] [CharP C p]

theorem euler_eq_det (hX : X.Laws) (sL : L.Safe) (hS : pPlaces p ⊆ S) (e : Iwasawa X.Λ D.Γ →+* C) (j : X.Λbar →+* C)
    (hj : ∀ a, e (algebraMap X.Λ _ a) = j (Ideal.Quotient.mk _ a)) {w : Place p} (hw : w ∉ X.level L) (φ : D.GK)
    (hφ : w.IsFrob L.U φ) : e.comp (push X.Λ (D.toTorus L.le_K hS)).toRingHom ((X.layerMeasureSystem t L).euler S w φ) =
      (1 - e (of X.Λ (D.toΓ φ)) • j.mapMatrix (X.V φ)).det := by
  have h1 : (e.comp (push X.Λ (D.toTorus L.le_K hS)).toRingHom).comp (algebraMap X.Λ _) = j.comp (Ideal.Quotient.mk _) :=
    RingHom.ext fun a => by simp [hj]
  have h2 : ∀ g, Ideal.Quotient.mk X.𝔓 (algebraMap ℤ_[p] X.Λ (D.sqrtEps g)) = 1 := fun g => by
    have : (D.sqrtEps g : ℤ_[p]) - 1 ∈ RingHom.ker PadicInt.toZMod := by simp [D.sqrtEps_spec.2.1 g]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
    simpa [sub_eq_zero] using map_dvd ((Ideal.Quotient.mk X.𝔓).comp (algebraMap ℤ_[p] X.Λ)) this
  have h3 : ((X.layerMeasureSystem t L).H w).map (Ideal.Quotient.mk X.𝔓) = (X.V φ).charpolyRev := by
    rw [← hX.HL_axis L sL w (fun h => hw (X.subset_level L h))
      (fun h => by_contra fun c => hw (by rw [Slice.level, if_neg c]; exact .inr h)) φ hφ]
    simp only [Slice.layerMeasureSystem, eulerPoly, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      branch_false, MonoidHom.one_apply, Units.val_one, mul_one, h2, map_one, one_mul, Polynomial.comp_X]
  have h4 : e.comp (push X.Λ (D.toTorus L.le_K hS)).toRingHom (of X.Λ (cl L.U S φ)) = e (of X.Λ (D.toΓ φ)) := by
    have : D.toTorus L.le_K hS (cl L.U S φ) = D.toΓ φ :=
      congrArg (D.classGroupToMinusQuotient _) ((Cl.map_cl L.le_K hS hφ.mem).trans (cl_coe φ))
    simp [this]
  rw [apply_euler, h1, ← Polynomial.map_map, h3, h4, Polynomial.eval_map, Matrix.charpolyRev,
    ← Polynomial.coe_eval₂RingHom, RingHom.map_det, map_sub, map_one]
  generalize X.V φ = M
  congr 2; ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]

theorem isUnit_kurihara [IsDomain C] (hX : X.Laws) (hle : L ≤ B) (sL : L.Safe) (hQ : L.Splits Q) (hS : pPlaces p ⊆ S)
    (hSR : S ⊆ D.pR) (lB : X.level B ⊆ S) (lL : X.level L ⊆ S) (e : Iwasawa X.Λ D.Γ →+* C) (j : X.Λbar →+* C)
    (hj : ∀ a, e (algebraMap X.Λ _ a) = j (Ideal.Quotient.mk _ a))
    {f f'} (ef : f = e.comp (push X.Λ (D.toTorus B.le_K hS)).toRingHom)
    (ef' : f' = e.comp (push X.Λ (D.toTorus L.le_K hS)).toRingHom)
    (tB : (X.layerMeasureSystem t B).Through S (fun z : B.Places Q => B.marked z.1 z.2) f)
    (tL : (X.layerMeasureSystem t L).Through S (fun z : L.Places Q => L.marked z.1 z.2) f')
    {Al : Set (Place p)} (sA : IsStable B.U Al) (uA : UnramOutside B.U L.U Al)
    (h1 : ∀ w ∈ Al, w ∉ S → ∀ φ, w.IsFrob B.U φ → IsUnit (f ((X.layerMeasureSystem t B).euler S w φ)))
    (h0 : ∀ w, D.Good w → w ∉ S → ∀ φ, w.IsFrob B.U φ → f ((X.layerMeasureSystem t B).euler S w φ) ≠ 0)
    {J : Finset (B.Places Q)} {J' : Finset (L.Places Q)} (hJ' : ∀ z, z ∈ J' ↔ (z.1, Layer.res hle z.2) ∈ J)
    (hJ : IsUnit ((X.layerMeasureSystem t B).kurihara S (fun z : B.Places Q => B.marked z.1 z.2) f J)) :
    IsUnit ((X.layerMeasureSystem t L).kurihara S (fun z : L.Places Q => L.marked z.1 z.2) f' J') := by
  have le : L.U.toSubgroup ≤ B.U.toSubgroup := hle
  have gs : ∀ g ∈ D.K, ∀ w, D.Good w → D.Good (g • w) := fun g hg => (plenty_good (D := D)).smul g (D.setting_le_conjugationFixedField hg)
  obtain ⟨T, hT, RT, uT, gT⟩ : ∃ T, IsLevel B.U T ∧ D.pR ⊆ T ∧ UnramOutside B.U L.U T ∧
      ∀ w ∈ T, w ∉ pPlaces p → D.Good w := by
    obtain ⟨T, hT, uT⟩ := L.U.exists_level
    refine ⟨D.pR ∪ {w ∈ T | D.Good w}, (D.isGoodModulus_basePlaces.toIsLevel.mono B.le_K).union
      ⟨fun g hg w hw => ⟨hT.stable g trivial w hw.1, gs g (B.le_K hg) w hw.2⟩,
        hT.finite.subset (Set.image_mono fun _ h => h.1)⟩, Set.subset_union_left, fun w hw g hg => ?_,
      fun w hw h => hw.elim (fun a => D.isGoodModulus_basePlaces.good w a h) (·.2)⟩
    by_cases h : w ∈ T
    exacts [L.unram w (fun a => hw (.inl (.inl a))) (fun a => hw (.inr ⟨h, a⟩)) ⟨hg.1, B.le_K hg.2⟩, uT w h hg.1]
  have k := hSR.trans RT
  have nT : ∀ (L : D.Layer) (z : L.Places Q), (L.marked z.1 z.2).w ∉ T := fun L z h => z.1.1.not_good (by
    simpa [Layer.marked] using gs _ (L.lift z.2)⁻¹.2 _ (gT _ h (by simpa [Layer.marked] using z.1.1.notMem_pPlaces)))
  have eq : (f.comp (lower B.U X.Λ k).toRingHom).comp (push X.Λ (Cl.map le le_rfl)).toRingHom =
      f'.comp (lower L.U X.Λ k).toRingHom := RingHom.ext fun r => by
    have : ∀ (L : D.Layer) r, push X.Λ (D.toTorus L.le_K hS) r =
        push X.Λ (D.classGroupToMinusQuotient _) (push X.Λ (Cl.map (K := D.K.toSubgroup) (L := L.U.toSubgroup) L.le_K hS) r) :=
      fun L r => (push_push _ _ _).symm
    simp only [ef, ef', RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, this, push_push_map]
  have un : ∀ L : D.Layer, L.Splits Q → ⋃ z : L.Places Q, (L.marked z.1 z.2).w.prime L.U = primesUnderProbes Q := fun L h =>
    le_antisymm (Set.iUnion_subset fun z => prime_subset ((primesUnderProbes_isPrimeSet Q).stable.mono
      (L.le_K.trans D.setting_le_conjugationFixedField)) (h.isReps.mem z)) fun w hw => Set.mem_iUnion.2 (h.isReps.surj w hw)
  obtain ⟨c, hc, -⟩ := (tB.level hT k (nT B)).kida (n := L.U.toSubgroup.relIndex B.U) (θ' := X.layerMeasureSystem t L)
    (Q' := fun z : L.Places Q => L.marked z.1 z.2) le (by rw [eq]; exact tL.level (hT.mono le) k (nT L))
    (fun z => (z.1, Layer.res hle z.2))
    (fun z => ⟨(L.lift z.2 * (B.lift (Layer.res hle z.2))⁻¹ : D.GK), B.toGal_eq_one.1 (by
      rw [map_mul, map_inv, B.toGal_lift, ← Layer.res_toGal hle, L.toGal_lift, mul_inv_cancel]), by
      simp [Layer.marked, mul_smul]⟩)
    ((un L hQ).trans (un B (hQ.mono hle)).symm)
    (by
      have : ∀ L : D.Layer, Fintype.card L.Gal = L.U.toSubgroup.relIndex D.K := fun L => Fintype.card_eq_nat_card
      rw [Fintype.card_prod, Fintype.card_prod, this, this, ← Subgroup.relIndex_mul_relIndex _ _ D.K.toSubgroup le B.le_K]
      ring)
    (CharP.cast_eq_zero C p)
    fun T' a b => hX.Z3 t L B hle sL T' a (fun w h => b (RT (.inr h))) fun w hw => uT w fun h => hw (b h)
  have key := hc J J' hJ'
  rw [eq, tB.kurihara_level hT k (nT B), tL.kurihara_level (hT.mono le) k (nT L)] at key
  have hZ := hT.toIsPrimeSet.diff tB.normRel.level.stable
  have hZ1 := hZ.diff sA
  have hZ2 := hZ.diff hZ1.stable
  have pw := eul_pow (Layer.isGalPExt hle) tB.normRel tL.normRel f f' hZ1 (fun w h => h.1.2) (fun w h => uA w h.2)
    fun w hw φ n a b => by
      lift φ to D.GK using B.le_K a.mem
      rw [ef, ef', euler_eq_det hX (sL.mono hle) hS e j hj (fun h => hw.1.2 (lB h)) φ a, ← Subgroup.coe_pow,
        euler_eq_det hX sL hS e j hj (fun h => hw.1.2 (lL h)) _ b, ← det_one_sub_pow]
      simp only [map_pow, smul_pow]
  have ne : f ((X.layerMeasureSystem t B).eul S ((T \ S) \ Al)) ≠ 0 := nonZeroDivisors.ne_zero <|
    (X.layerMeasureSystem t B).eul_mem ((nonZeroDivisors C).comap f) fun w hw φ hφ =>
      mem_nonZeroDivisors_of_ne_zero (h0 w (gT w hw.1.1 fun h => hw.1.2 (hS h)) hw.1.2 φ hφ)
  have u := (X.layerMeasureSystem t B).isUnit_eul (Z := (T \ S) \ ((T \ S) \ Al)) f fun w hw =>
    h1 w (by_contra fun h => hw.2 ⟨hw.1, h⟩) hw.1.2
  rw [← Set.union_diff_cancel (Set.diff_subset (s := T \ S) (t := Al)), eul_union _ hZ1 hZ2 Set.disjoint_sdiff_right,
    eul_union _ (hZ1.mono le) (hZ2.mono le) Set.disjoint_sdiff_right, map_mul, map_mul, pw, mul_assoc, mul_pow,
    mul_assoc, mul_left_comm c] at key
  have := (u.mul hJ).pow (L.U.toSubgroup.relIndex B.U)
  rw [mul_left_cancel₀ (pow_ne_zero _ ne) key] at this
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right this)

theorem isUnit_kuriharaNumber_of_isUnit_base [X.Principal] (hX : X.Laws) (hB : X.SafeAt B Q y) (hL : L ∈ layers B Q (harmlessSet y)) (sL : L.Safe)
    {J : Finset (B.Places Q)} {J' : Finset (L.Places Q)} (hJ' : ∀ z, z ∈ J' ↔ (z.1, Layer.res hL.1 z.2) ∈ J)
    (hJ : IsUnit (X.DL t B Q y J)) : IsUnit (X.DL t L Q y J') := by
  have tB := hX.layerSystem_through_level t hB
  have tL := hX.layerSystem_through_level t ⟨sL, hL.2.1, hB.inU, hB.simple⟩
  have k : X.level L ⊆ X.level B := by
    by_cases h : B.Clean X.n
    · simp [Slice.level, h, h.anti hL.1]
    · exact (X.level_subset L).trans (by simp [Slice.level, h])
  have lv : IsLevel L.U (X.level B) := tB.normRel.level.mono hL.1
  have nS : ∀ z : L.Places Q, (L.marked z.1 z.2).w ∉ X.level B := fun z h => z.1.1.notMem D.isGoodModulus_basePlaces
    ((D.isGoodModulus_basePlaces.stable.smul_mem_iff (L.lift z.2).2).1 (X.level_subset B h))
  let j : X.Λbar →+* Localization.AtPrime y.asIdeal := (algebraMap (Iwasawa X.Λbar D.Γ) _).comp (algebraMap _ _)
  have : CharP (Localization.AtPrime y.asIdeal) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast j, CharP.cast_eq_zero, map_zero])
  have u := isUnit_kurihara hX hL.1 sL hL.2.1 (X.subset_level B) (X.level_subset B) le_rfl k
    (((X.reduction D.Γ).red y).comp (algebraMap (Iwasawa X.Λ D.Γ) _)) j
    (fun a => by rw [RingHom.comp_apply, Reduction.red_algebraMap, SliceRing.reduction_π, mapCoeff_algebraMap]; rfl)
    (f := ((X.reduction D.Γ).red y).comp (X.twistO B.le_K (X.subset_level B) y)) rfl ?_
    (tB.map _) ((tL.level lv k nS).map ((X.reduction D.Γ).red y))
    ((allowed hB.inU).stable.mono (B.le_K.trans D.setting_le_conjugationFixedField)) hL.2.2
    (fun w a b φ c => (hX.isUnit_euler_twistO t hB.safe _ b (a.resolve_left fun h => b (X.subset_level B h)) c).map
      ((X.reduction D.Γ).red y))
    (fun w a b φ c h => ?_) hJ' (by rw [tB.kurihara_map]; exact hJ.map _)
  · rw [(tL.level lv k nS).kurihara_map, isUnit_map_iff, tL.kurihara_level lv k nS] at u
    exact isUnit_of_mul_isUnit_right u
  · have : ∀ S (hS : pPlaces p ⊆ S) r, push X.Λ (D.toTorus L.le_K hS) r =
        push X.Λ (D.classGroupToMinusQuotient _) (push X.Λ (Cl.map (K := D.K.toSubgroup) (L := L.U.toSubgroup) L.le_K hS) r) :=
      fun _ _ r => (push_push _ _ _).symm
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, this, push_push_map]
  · have := hX.isUnit_euler_twistO (y := ⊥) t hB.safe (X.subset_level B) b (harmless_bot.2 a) c
    rw [RingHom.comp_apply, Reduction.isUnit_algebraMap_iff] at this
    rw [RingHom.comp_apply, RingHom.comp_apply, Reduction.red_algebraMap,
      IsLocalization.to_map_eq_zero_iff _ y.asIdeal.primeCompl_le_nonZeroDivisors] at h
    exact this (h ▸ zero_mem _)

end ArtinSoluble.R.Cube
