import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.GaloisIsometry

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField ProPGrothendieck.CurveTowers.S ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.CurveTowers.U.W
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.U.M Multiplicative
open ProPGrothendieck.CurveTowers.T.B (Lw InertialCentralizer)
open ProPGrothendieck.CurveTowers.A.P (cu)
theorem valuation_comap_lt_one_iff₇ {F : Type} [Field F] (σ : F ≃+* F) (V : ValuationSubring F) (z : F) : (V.comap σ.toRingHom).valuation z < 1 ↔ V.valuation (σ z) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₈, valuation_lt_one_iff_eq_zero_or_inv_notMem₈, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]; rfl
variable {p : ℕ} [hp : Fact p.Prime] {Y : A.P.Su p} {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q}
theorem conj_mem_layer_of_mul_inv_mem (l : Lw S) {m} (n : m ∉ l.𝓜) {q} (h : q * (l.G m.succ).2⁻¹ ∈ l.U.toSubgroup) (s) : q * S.c (l.G m.succ).1 s * q⁻¹ ∈ l.K := by
  have a : cu S (l.G m.succ).1 q ∈ l.K := Subgroup.le_topologicalClosure _ ⟨_, Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure (Set.mem_range_self m.succ.succ)) ⟨_, h⟩, by
    simp only [Fin.cons_succ, if_neg n, pow_one, Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, l.cs.1, cu]
    group⟩
  refine PadicInt.denseRange_natCast.induction_on (p := fun z => q * S.c (l.G m.succ).1 (ofAdd z) * q⁻¹ ∈ l.K) (toAdd s)
    ((Subgroup.isClosed_topologicalClosure _).preimage (f := fun z : ℤ_[p] => q * S.c (l.G m.succ).1 (ofAdd z) * q⁻¹) (by fun_prop)) fun j => ?_
  have := pow_mem a j
  rwa [cu, conj_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one] at this
theorem limit_statement_of_elliptic_tower (_ : T.B.GenusOneAuxiliaryLemma) (_ : T.K.SmoothLayersFormModPower) (_ : T.K.SmallSizesGiveTotalInertia) (AB : M.LimitCurveAuxiliaryStatement) (db : EllipticAuxiliaryLemma) (_ : W.W2) (w6 : W.W6) (zk : T.B.InertialCentralizerLemma) (dr : EllipticTowerStatement) : EllipticDiscLemma := by
  intro _ β p _ Y T N md r S mk V t t' e cv ab ok eO l v ζ a α ϖ R X _ na nc _ xN yN ⟨hU, ft, g0, hR⟩ _ ⟨dp, _, _, ci, _⟩ n g z n1 n2 n3 n4
  have le : t.ker ⊓ t'.ker ≤ l.U.toSubgroup := hU ▸ ker_inf_ker_le_level a 0
  have l10 : TowerLevelSubgroup t t' a 1 ≤ l.U.toSubgroup := hU ▸ level_antitone₂ a zero_le_one
  rw [← hU] at dp ci
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  obtain ⟨o1, o2, -, -, -, o6⟩ := ok.2.2 l.U le
  obtain ⟨xL, yL⟩ := coordinates_mem_fixed ok le
  have al : Algebra.IsAlgebraic (fx (Qb p) T.af l.U) T.KK := ⟨fun b => (IsIntegral.map_of_comp_eq (inclusion (show fx (Qb p) T.af ⊤ ≤ fx (Qb p) T.af l.U from fun _ => mem_fixedField_of_le₄ le_top)).toRingHom (RingHom.id _) rfl
    ((tower_isGalois_fixedField_top T).to_normal.toIsAlgebraic.isAlgebraic b).isIntegral).isAlgebraic⟩
  have p0 : ϖ ≠ 0 := fun o => by simpa [o] using dp.2.2.1
  have hX : X = ϖ⁻¹ • (-e.x l.U / e.y l.U) := by rw [← dp.1, inv_smul_smul₀ p0]
  have XL : X ∈ fx (Qb p) T.af l.U := hX ▸ IntermediateField.smul_mem _ (div_mem (neg_mem xL) yL)
  have DL : ∀ b ∈ fx (Qb p) T.af l.U, e.D b ∈ fx (Qb p) T.af l.U := fun b h => tower_mem_fixedField_iff₂.2 fun d m => by rw [← ok.2.1, tower_mem_fixedField_iff₂.1 h d m]
  have D0 : e.D X ≠ 0 := fun o => by
    obtain ⟨c, h⟩ := w2_cs ok X o
    have := dp.2.1 c
    rw [h, sub_self, map_zero] at this
    exact (zero_lt_one.trans_le (le_max_left _ _)).ne this
  have d0 : e.D (e.x l.U) ≠ 0 := (w2_S ok le).2.dx ▸ mul_ne_zero two_ne_zero (w2_S ok le).1
  obtain ⟨W, dk, sz⟩ := dr p T.KK v ((e.D X)⁻¹ • e.D) _ Y.odd na nc _ _ _ X ϖ _ o2 o1 al (mul_ne_zero (inv_ne_zero D0) d0) dp (mul_mem (inv_mem (DL _ XL)) (DL _ xL)) 1 norm_one.le
  rw [map_one] at dk
  have uq := (db p T.KK v e.D _ Y.odd na nc _ _ _ X ϖ _ o2 o1 al d0 dp).2.2
  have key : ∀ σ ∈ InertialCentralizer T N ∅, σ (ϖ • X) = ϖ • X ∧ (∀ a ∈ fx (Qb p) T.af l.U, v (σ a) = v a) ∧ (σ X = X → ∀ b ∈ W.A, σ b ∈ W.A) := fun σ h => by
    obtain ⟨γ, hγ⟩ := (zk p Y T N md ∅).1 σ h
    have sc := fun c => (hγ c).1
    have iso : ∀ c, ‖γ c‖ = ‖c‖ := AbsoluteGenusZero.norm_algHom_eq_norm_algHom (γ : Qb p →ₐ[ℚ_[p]] Qb p) (AlgHom.id _ _)
    have cm : ∀ d b, T.af d (σ b) = σ (T.af d b) := fun d => DFunLike.congr_fun (h.1 _ ⟨d, rfl⟩)
    have fN : ∀ b ∈ N, σ b = b := fun b m => (_root_.mem_fixingSubgroup_iff _).1 h.2 b (.inl (.inl m))
    have fL : ∀ b, σ b ∈ fx (Qb p) T.af l.U ↔ b ∈ fx (Qb p) T.af l.U := fun b => by simp only [tower_mem_fixedField_iff₂, cm, σ.injective.eq_iff]
    have pl : ∀ {V}, IsPlaceTrivialOnConstants (Qb p) V → IsPlaceTrivialOnConstants (Qb p) (V.comap σ.toRingHom) := isPlace_comap_ringEquiv σ fun c => ⟨_, sc c⟩
    have cw : PlaceRelationOverLayer T l.U e.O (e.O.comap σ.toRingHom) := by
      have m : e.O ∈ {W | ∃ i q, W = mv T q (V i)} := ⟨0, 1, eO.trans w2_m1.symm⟩
      obtain ⟨y, y1, y2⟩ := ((AB p Y T N md r S mk).2 t t' V ab cv).2.1 (lvO ab a 1) (ker_inf_ker_le_level a 1) _ m _ m (l.x 1) fun c => by
        have := (mem_lv_iff_pow_dvd.1 ((w2_st ab (ker_inf_ker_le_level a 1) ok.1).1 c)).2
        rw [(ft _).2, l.cl.2.2.2.2.2.1, pow_one] at this
        exact PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_one this)
      obtain u | ⟨_, rfl | rfl, c⟩ := y1.2.2 _ (pl ok.1)
      · refine absurd (fun d o => u d (SetLike.ext fun b => ?_)) y2
        rw [mem_translate_iff]
        change σ _ ∈ e.O ↔ σ b ∈ e.O
        rw [← cm, ← mem_translate_iff, o]
      · exact conjugatePlaces_mono l10 c
      · exact conjugatePlaces_trans ⟨_, (l.x 1).2, rfl⟩ (conjugatePlaces_mono l10 c)
    obtain ⟨sx, sy⟩ := w6 p Y T t t' e ab ok l.U le σ (fun b => ⟨fun ⟨c, o⟩ => ⟨γ.symm c, σ.injective (by rw [sc, γ.apply_symm_apply, o])⟩, fun ⟨c, o⟩ => ⟨γ c, by rw [o, sc]⟩⟩) (fN _ xN) (fN _ yN) fL
      ((conjugate_origin_iff_notMem ok le (pl ok.1)).1 cw)
    have s1 : σ (ϖ • X) = ϖ • X := by rw [dp.1, map_div₀, map_neg, sx, sy]
    have r1 := dp.2.2.2
    have s2 : ∀ a ∈ fx (Qb p) T.af l.U, v (σ a) = v a := uq (v.comp σ.toRingHom.injective) (fun a b => (congrArg v (map_add σ a b)).trans_le (na _ _)) (fun c => (congrArg v (sc c)).trans ((nc _).trans (iso c)))
      ⟨dp.1, fun c => by
        have q : algebraMap _ _ (γ ϖ) * σ (X - algebraMap _ _ c) = algebraMap _ T.KK ϖ * (X - algebraMap _ _ (γ ϖ * γ c / ϖ)) := by
          rw [← sc, ← map_mul, mul_sub, ← Algebra.smul_def, map_sub, s1, map_mul, sc, sc, mul_sub, ← map_mul (algebraMap _ _) ϖ, mul_div_cancel₀ _ p0, Algebra.smul_def, map_mul (algebraMap _ _)]
        have := congrArg v q
        rw [map_mul, map_mul, nc, nc, iso, dp.2.1, norm_div, norm_mul, iso, iso, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 p0)] at this
        exact mul_left_cancel₀ (norm_ne_zero_iff.2 p0) this,
      (congrArg (v · * _) sx).trans dp.2.2.1, le_rfl, r1.2.1.trans_le r1.1, r1.2.2.1.trans_le (pow_le_pow_left₀ (norm_nonneg _) r1.1 2), r1.2.2.2⟩
    refine ⟨s1, s2, fun sX b m => ?_⟩
    obtain ⟨b1, b2, b3⟩ := (dk.2.2.1 b).1 m
    refine (dk.2.2.1 _).2 ⟨(fL b).2 b1, (s2 b b1).trans_le b2, fun V' o => ?_⟩
    obtain ⟨q, c, c', c1, c2, c3, c4⟩ := (sz V').1 o
    obtain ⟨c, rfl⟩ := γ.surjective c
    obtain ⟨c', rfl⟩ := γ.surjective c'
    exact b3 _ ((sz _).2 ⟨pl q, c, c', by rwa [← iso, map_sub, map_one], by simpa only [norm_mul, iso] using c2, by rwa [valuation_comap_lt_one_iff₇, map_sub, sX, sc], by rwa [valuation_comap_lt_one_iff₇, map_sub, map_inv₀, sx, sc]⟩)
  refine ⟨W, ϖ, g, z, dk, fun V' o d _ st => by_contra fun nk => ?_, n1, n2, n3, n4, fun σ h => ⟨(key σ h).1, (key σ h).2.1, fun sX => Set.Subset.antisymm ?_ fun b m => ?_⟩⟩
  · obtain ⟨q, c, c', c1, c2, -, c4⟩ := (sz V').1 o
    rw [norm_mul, AbsoluteGenusZero.norm_eq_one_of_norm_sub_one_lt_one₆ c1, mul_one] at c2
    have nO : ¬ PlaceRelationOverLayer T l.U e.O V' := fun w => by
      have := place_constant_unique q c4 (c' := 0) (by simpa using (w2_i ((conjugate_origin_iff_notMem ok le q).1 w)).2)
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 p0) (by rw [← c2, this, norm_zero])
    have st' : mv T d V' = V' := SetLike.ext ((T.af d).surjective.forall.2 fun b => w2_mv.trans (st b).symm)
    obtain ⟨i, u, rfl⟩ := cv.2 V' d q (by rintro rfl; exact nk (one_mem _)) st'
    obtain ⟨s, hs⟩ := ((cv.1 i).2 (u⁻¹ * d * u)).1 (by rw [translate_mul_eq_translate_translate, translate_mul_eq_translate_translate, st', ← translate_mul_eq_translate_translate, inv_mul_cancel, w2_m1])
    obtain ⟨m, ⟨m1, m2⟩, -⟩ := l.cs.2.1 (i, u)
    obtain rfl : i = (l.G m).1 := m1
    have cw : PlaceRelationOverLayer T l.U (mv T (l.G m).2 (V (l.G m).1)) (mv T u (V (l.G m).1)) := ⟨_, m2, by rw [← translate_mul_eq_translate_translate, inv_mul_cancel_right]⟩
    induction m using Fin.cases with
    | zero => exact nO (by rw [eO]; rw [g0] at cw ⊢; rwa [w2_m1] at cw)
    | succ m =>
      by_cases mm : m ∈ l.𝓜
      swap
      · exact nk (by simpa only [hs, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using conj_mem_layer_of_mul_inv_mem l mm m2 s)
      obtain w | ⟨w1, w2, -⟩ := ci _ (hR.ge (Or.inr ⟨m, mm, rfl⟩))
      · exact nO (w ▸ cw)
      have k := (o6 _ (translate_isPlace (cv.1 _).1 _) w1).1
      generalize e.u l.U _ = u₀ at w2 k
      rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₈, ← mem_iff_mem_of_conjugate_of_fixed cw (inv_mem (sub_mem xL (IntermediateField.algebraMap_mem _ _))), ← valuation_lt_one_iff_eq_zero_or_inv_notMem₈] at k
      generalize mv T u _ = V' at q c4 k
      suffices j : 1 - u₀ * c' = 0 from w2 (by rw [← c2, ← norm_mul, ← sub_eq_zero.1 j, norm_one])
      refine w2_z q ?_
      have x0 : e.x l.U ≠ 0 := by simpa using w2_ne ok le 0
      rw [show algebraMap (Qb p) T.KK (1 - u₀ * c') = (e.x l.U - algebraMap _ _ u₀) * algebraMap _ _ c' + e.x l.U * ((e.x l.U)⁻¹ - algebraMap _ _ c') by
        rw [map_sub, map_mul, map_one, mul_sub, mul_inv_cancel₀ x0]; ring]
      refine V'.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
      exacts [lt_of_le_of_lt (mul_le_of_le_one_right' ((V'.valuation_le_one_iff _).2 (q.2 _ (isAlgebraic_algebraMap _)))) k, lt_of_le_of_lt (mul_le_of_le_one_left' ((V'.valuation_le_one_iff _).2 (mem_place_of_valuation_sub_lt_one q k))) c4]
  · rintro _ ⟨b, m, rfl⟩
    exact (key σ h).2.2 sX b m
  · exact ⟨_, (key σ⁻¹ (inv_mem h)).2.2 (σ.symm_apply_eq.2 sX.symm) b m, σ.apply_symm_apply b⟩
end ProPGrothendieck.CurveTowers.U
