import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.HomomorphismExtensionTrace

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
theorem exists_induced_family_general_position {p : ℕ} [Fact p.Prime] {X : Fr p} {γ m} {α β : Fin γ → X.Q} {x : Fin m → X.Q} (O : OpenNormalSubgroup X.Q) (y) (ms : CuspedSurfaceGroupWeights.MarkSys p α β x) (hy : AvoidsConjugacyClasses (⋃ c, ProcyclicUniformWeights.Cyc (x c)) O.toSubgroup y)
    {μ : X.F} (hm : IsZeroExtendedHom ⊤ μ) {z} (hz : μ z ≠ 0) : ∃ (d k : ℕ) (ρ : X.Q →* Matrix (Fin (k + 3)) (Fin (k + 3)) (PS p (Fin d))) (D : _), IsIntegralFamily₂ ρ ∧ HasScalarCommutant₃ ρ ∧ IsFamilyDerivation ρ D ∧
    (∀ c, ∃ U, D (x c) = U * ρ (x c) - ρ (x c) * U) ∧ (D y).trace ≠ 0 ∧ (ρ y).trace ≠ (k + 3 : ℕ) ∧ (1 - ρ z).det ≠ 0 := by
  obtain ⟨V, l, o, i3, hl, ly, lu⟩ := genusZero_UL_holds p X γ m α β x O y ms hy
  have : V.FiniteIndex := ⟨by omega⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' i3
  let e := (Finite.equivFinOfCardEq hk).symm
  obtain ⟨g, bg⟩ : ∃ g : Fin (k + 3) → X.Q, Function.Bijective fun a => (g a : X.Q ⧸ V) := ⟨fun a => (e a).out, by simpa using e.bijective⟩
  have ne (a b) (h : (g a)⁻¹ * g b ∈ V) : a = b := bg.1 (QuotientGroup.eq.2 h)
  have cj (q) (h : q ∈ V.normalCore) (u) : u⁻¹ * q * u ∈ V := V.normalCore_le (V.normalCore_normal.conj_mem' q h u)
  choose q qn ql using fun s : Fin (k + 3) × Fin (k + 3) => show ∃ q ∈ V.normalCore, s.1 ≠ s.2 → ∃ f : X.F, IsZeroExtendedHom V f ∧ f ((g s.1)⁻¹ * q * g s.1) ≠ f ((g s.2)⁻¹ * q * g s.2) by
    by_cases c : s.1 = s.2
    · exact ⟨1, one_mem _, fun h => (h c).elim⟩
    obtain ⟨f, a, q, b, d⟩ := genusZero_FS_holds p X V _ _ (V.normalCore.isOpen_of_isClosed_of_finiteIndex (V.normalCore_isClosed (V.isClosed_of_isOpen o))) inferInstance V.normalCore_le fun h => c (ne _ _ h).symm
    exact ⟨_, V.normalCore_normal.conj_mem q b (g s.2), fun _ => ⟨f, a, by simpa [mul_assoc] using d⟩⟩
  obtain ⟨f, hf, ge⟩ := exists_hom_in_general_position (K := ℂ_[p]) (V := V) (Sum.elim (fun s : (_ × _) × Bool => (g s.1.1)⁻¹ * cond s.2 y (q s.1) * g s.1.1) fun s : _ × Bool => (g s.1)⁻¹ * cond s.2 y (z ^ V.normalCore.index) * g s.1)
    (Sum.elim (fun s => (g s.1.2)⁻¹ * cond s.2 y (q s.1) * g s.1.2) 1)
  obtain ⟨c, P, ρ, c0, fa, -, E⟩ := IK_of_AN an_holds₄ p X V f (Fin 1) _ g o hf bg
  obtain ⟨R, hR⟩ : ∃ R : X.Q → _, ∀ q, R q = P.1 * ρ q * P⁻¹.1 := ⟨_, fun _ => rfl⟩
  have hρ (q) : ρ q = P⁻¹.1 * R q * P.1 := by simp only [hR, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have Rm (u v) : R (u * v) = R u * R v := by simp only [hR, map_mul, mul_assoc, Units.inv_mul_cancel_left]
  have Rc := continuous_coeff_mul_mul (fun a b I => (fa a b I).1) P.1 P⁻¹.1
  simp only [← hR] at E Rc
  have Z (q a b) (h : (g a)⁻¹ * q * g b ∉ V) : R q a b = 0 := funext fun I => (E q a b I).trans (if_neg h)
  have r (u) (h : u ∈ V.normalCore) : (R u).IsDiag := fun a' b' h' => Z _ _ _ fun s => h' (ne _ _ (by simpa [mul_assoc] using V.mul_mem (V.inv_mem (cj _ h (g a'))) s))
  obtain ⟨b, lb⟩ : ∃ b, l ((g b)⁻¹ * y * g b) ≠ 0 := by
    obtain ⟨b, hb⟩ := bg.2 (1 : X.Q)
    exact ⟨b, by simpa [← C.ho_conj_eq_of_mem hl (show (g b)⁻¹ ∈ V by simpa using QuotientGroup.eq.1 hb) y] using ly⟩
  let D : X.Q → Matrix _ _ (PS p (Fin 1)) := fun q => of fun a b => l ((g a)⁻¹ * q * g b) • R q a b
  refine ⟨1, k, ρ, fun q => P⁻¹.1 * D q * P.1, fa, fun W w => ?_, ⟨continuous_coeff_mul_mul (fun a b I => ?_) _ _, fun u v => ?_⟩, fun j => ?_, fun t => lb ?_, fun t => lb ?_, fun t => ?_⟩
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = P.1 * W * P⁻¹.1 := ⟨_, rfl⟩
    have w' (u) : Y * R u = R u * Y := by simp only [hR, hY, mul_assoc, Units.inv_mul_cancel_left]; rw [← mul_assoc W, w, mul_assoc]
    have d : Y.IsDiag := fun a b h => by
      have := congrFun₂ (w' (q (a, b))) a b
      rw [← (r _ (qn (a, b))).diagonal_diag, mul_diagonal, diagonal_mul, mul_comm] at this
      refine by_contra fun s => ?_
      obtain ⟨f', s1, s2⟩ := ql (a, b) h
      have := mul_right_cancel₀ s this
      have := congrFun this (.single default 1)
      exact s2 (ge (.inl ((a, b), false)) f' s1 (by simpa [E, cj _ (qn _), c0] using this.symm))
    refine ⟨Y 0 0, ?_⟩
    have : Y = scalar _ (Y 0 0) := d.diagonal_diag.symm.trans (congrArg diagonal (funext fun a => by
      have := congrFun₂ (w' (g a * (g 0)⁻¹)) a 0
      rw [← d.diagonal_diag, mul_diagonal, diagonal_mul, mul_comm] at this
      exact mul_left_cancel₀ (fun s => by simpa [E] using show R _ a 0 0 = 0 from congrFun s 0) this))
    generalize Y 0 0 = s at this
    rw [← P.mul_right_inj, ← (scalar_commute s (Commute.all s) _).eq, ← this, hY, Units.inv_mul_cancel_right]
  · exact (hl.1.comp (f := fun q => (g a)⁻¹ * q * g b) (by fun_prop)).mul (Rc a b I)
  · have : D (u * v) = D u * R v + R u * D v := Matrix.ext fun a b => by
      simp only [D, Rm, of_apply, Matrix.add_apply, mul_apply, Finset.smul_sum, ← Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm, ← add_smul]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases s : (g a)⁻¹ * u * g d ∈ V
      · by_cases t : (g d)⁻¹ * v * g b ∈ V
        · rw [← hl.2.2 _ s _ t]; simp only [mul_assoc, mul_inv_cancel_left]
        · simp [Z _ _ _ t]
      · simp [Z _ _ _ s]
    simp only [this, hρ, mul_add, add_mul, mul_assoc, Units.mul_inv_cancel_left]
  · obtain ⟨t, ht⟩ := exists_potential_of_unramified_loop hl (lu j)
    have : D (x j) = diagonal (fun a => t (g a) • 1) * R (x j) - R (x j) * diagonal fun a => t (g a) • 1 := Matrix.ext fun a b => by
      by_cases s : (g a)⁻¹ * x j * g b ∈ V
      · simp [D, ht _ _ s, sub_smul]
      · simp [D, Z _ _ _ s]
    exact ⟨P⁻¹.1 * diagonal (fun a => t (g a) • 1) * P.1, by simp only [this, hρ, mul_sub, sub_mul, mul_assoc, Units.mul_inv_cancel_left]⟩
  · rw [trace_mul_cycle, Units.mul_inv, one_mul] at t
    refine eq_zero_of_sum_mul_pow_eq_zero (fun a => l ((g a)⁻¹ * y * g a)) (fun a => c * f ((g a)⁻¹ * y * g a)) (fun j => ?_) b fun a s => ge (.inl ((a, b), true)) l hl (mul_left_cancel₀ c0 s)
    · have := congrArg (MvPowerSeries.coeff (.single default j)) t
      rw [trace, map_sum, map_zero, Finset.sum_congr rfl (g := fun a => l ((g a)⁻¹ * y * g a) * (c * f ((g a)⁻¹ * y * g a)) ^ j / j.factorial) fun a _ => by
        show l _ * R y a a _ = _
        rw [E]
        split_ifs with s
        · simp [mul_div_assoc]
        · simp [hl.2.1 _ s], ← Finset.sum_div] at this
      simpa [Nat.factorial_ne_zero] using this
  · rw [hρ, trace_mul_cycle, Units.mul_inv, one_mul] at t
    refine (ge (.inr (b, true)) l hl ((mul_eq_zero.1 (eq_zero_of_sum_mul_pow_eq_zero (fun a => c * f ((g a)⁻¹ * y * g a)) (fun a => c * f ((g a)⁻¹ * y * g a)) (fun j => ?_) b fun _ => id)).resolve_left c0 |>.trans
      (C.extendedHom_map_one hf).symm)).trans (C.extendedHom_map_one hl)
    have := congrArg (MvPowerSeries.coeff (.single default (j + 1))) t
    rw [trace, map_sum, ← map_natCast MvPowerSeries.C, MvPowerSeries.coeff_C, if_neg (by simp), Finset.sum_congr rfl (g := fun a => c * f ((g a)⁻¹ * y * g a) * (c * f ((g a)⁻¹ * y * g a)) ^ j / (j + 1).factorial) fun a _ => by
      show R y a a _ = _
      rw [E]
      split_ifs with s
      · simp [pow_succ']
      · simp [hf.2.1 _ s], ← Finset.sum_div] at this
    simpa [Nat.factorial_ne_zero] using this
  · have m := V.normalCore.pow_index_mem z
    have := congrArg det (mul_neg_geom_sum (ρ z) V.normalCore.index)
    rw [det_mul, t, zero_mul, ← map_pow, show 1 - ρ _ = P⁻¹.1 * (1 - R (z ^ V.normalCore.index)) * P.1 by simp [hρ, mul_sub, sub_mul], det_units_conj',
      ← (isDiag_one.sub (r _ m)).diagonal_diag, det_diagonal, eq_comm, Finset.prod_eq_zero_iff] at this
    obtain ⟨a, -, s⟩ := this
    have s : (1 : PS p (Fin 1)) = R _ a a := sub_eq_zero.1 (by simpa using s)
    have s : MvPowerSeries.coeff _ 1 = _ := (congrFun s (.single default 1)).trans (E _ _ _ _)
    have := ge (.inr (a, false)) ((V : Set X.Q).indicator μ) ⟨(IsClopen.continuous_indicator ⟨V.isClosed_of_isOpen o, o⟩ hm.1), fun x h => Set.indicator_of_notMem h _, fun x h y h' => by
      simp [h, h', V.mul_mem h h', hm.2.2]⟩ (by simpa [MvPowerSeries.coeff_one, cj _ m, c0, C.extendedHom_map_one hf] using s)
    have w := C.ho_conj_eq_of_mem hm (y := (g a)⁻¹) trivial (z ^ V.normalCore.index)
    rw [C.isZeroExtendedHom_pow hm trivial, inv_inv] at w
    simp [cj _ m, V.one_mem, C.extendedHom_map_one hm, w, hz, Subgroup.FiniteIndex.index_ne_zero] at this
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
