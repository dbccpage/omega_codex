import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.RepresentingKernel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.CoefficientOffShortLatticeVectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.HeightsFirstSuccessiveMinimum
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.ProductFunctions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.BumpFunction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.LocalFunctions
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.HarishChandra.ConvolutionBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}
namespace Point

theorem blk {R : Type} [CommRing R] (h : n < m) {w : GL (Fin m) R} (hw : IsUnipotentTrivialColumns₂ n w) (z : Rˣ) (d : GL (Fin n) R) :
    (blockScalarDiagonal m z * (w * up h.le d)).val ⟨n, h⟩ ⟨n, h⟩ = z.val ∧ ∀ i j, (blockScalarDiagonal m z * (w * up h.le d)).val (i.castLE h.le) (j.castLE h.le) = z.val * d.val i j := by
  have M := reductionTheory_matrix_holds R m
  simp only [Units.val_mul (blockScalarDiagonal m z), Base.scalarMatrix_val₃, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  refine ⟨by rw [(M.qz n h.le _).2 ⟨w, d, hw, rfl⟩ _ _ le_rfl le_rfl]; simp, fun i j => congrArg (_ * ·) ?_⟩
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single (i.castLE h.le), hw.1 _ _ le_rfl, (M.up n h.le d).2.2.2.2]
  · simp
  · intro c _ e
    by_cases l : c.val < n
    · rw [hw.2 _ c l e.symm, zero_mul]
    · rw [(M.up n h.le d).2.2.2.2, dite_eq_right fun x => l x.1, ite_eq_right (fun x => l (by simp [x])), mul_zero]
  · simp

theorem parts (h : n < m) {w : G k m} (hw : IsUnipotentTrivialColumns₂ n w) {z : (Ad k)ˣ} {d : G k n} (e : blockScalarDiagonal m z * (w * up h.le d) ∈ BoundedEntriesSet₂ 4) :
    (blockScalarDiagonal m z : G k m) ∈ BoundedEntriesSet₂ 4 ∧ d ∈ BoundedEntriesSet₂ (4 * 4) ∧ w ∈ (BoundedEntriesSet₂ 4)⁻¹ * BoundedEntriesSet₂ 4 * (up h.le '' BoundedEntriesSet₂ (4 * 4))⁻¹ := by
  have M := reductionTheory_matrix_holds (Ad k) m
  obtain ⟨a, a'⟩ := blk h hw z d
  obtain ⟨b, b'⟩ := blk h (M.nor n n _ _ le_rfl ((M.qz n h.le _).2 ⟨1, d, (M.zs n).1, (one_mul _).symm⟩) ((M.zs n).2.2 _ hw)).1 z⁻¹ d⁻¹
  have i : blockScalarDiagonal m z⁻¹ * ((up h.le d)⁻¹ * w⁻¹ * up h.le d * up h.le d⁻¹) = (blockScalarDiagonal m z * (w * up h.le d))⁻¹ := by
    rw [(Base.scalarMatrix_commute₃ _ _).eq, PoincareSeriesCoefficients.scalarMatrix_inv₃]; simp [mul_assoc]
  rw [i] at b b'
  have z1 : z.val ∈ box 4 := a ▸ (e _ _).1
  have z2 : (z⁻¹).val ∈ box 4 := b ▸ (e _ _).2
  have o (z : (Ad k)ˣ) (hz : z.val ∈ box 4) (a b) : (blockScalarDiagonal m z : G k m).val a b ∈ box 4 := by
    rw [Base.scalarMatrix_val₃, Matrix.smul_apply, one_apply]
    split_ifs
    · simpa using hz
    · exact ⟨by simp, fun v => by simp⟩
  have o1 : (blockScalarDiagonal m z : G k m) ∈ BoundedEntriesSet₂ 4 := fun a b => ⟨o z z1 a b, o z⁻¹ z2 a b⟩
  have o2 : d ∈ BoundedEntriesSet₂ (4 * 4) := fun i j => by
    have x := Proofs₂.IwasawaCompactSets.box_mul z2 (e (i.castLE h.le) (j.castLE h.le)).1
    have y := Proofs₂.IwasawaCompactSets.box_mul z1 (e (i.castLE h.le) (j.castLE h.le)).2
    rw [a', Units.inv_mul_cancel_left] at x
    rw [Units.inv_eq_val_inv, b', Units.mul_inv_cancel_left] at y
    exact ⟨x, y⟩
  exact ⟨o1, o2, _, ⟨_, Set.inv_mem_inv.2 o1, _, e, rfl⟩, _, Set.inv_mem_inv.2 ⟨d, o2, rfl⟩, by simp⟩

theorem near_div {x y : G k m} (hx : Near Set.univ (1 / 2) 1 x) (hy : Near Set.univ (1 / 2) 1 y) : x * y⁻¹ ∈ BoundedEntriesSet₂ 4 := fun a b => by
  have e : (4 : ℝ) = 2 * 2 := by norm_num
  refine e ▸ ⟨((Same.near_bd hx le_rfl).1.mul (Same.near_bd hy le_rfl).2).box a b, ?_⟩
  simpa using ((Same.near_bd hy le_rfl).1.mul (Same.near_bd hx le_rfl).2).box a b

theorem count (n : ℕ) : ∃ s : ℕ, ∀ m (h : n + 1 < m) (ν : Measure (G k m)) B, UnipotentHaarMeasureProperties (n + 1) ν B → ∃ C ≥ (0 : ℝ), ∀ g : G k (n + 1),
    ∑' (a : kˣ) (δ : GL (Fin (n + 1)) k), ∫⁻ y, (BoundedEntriesSet₂ 4).indicator 1 ((up h.le g)⁻¹ * (y⁻¹ * (rat (blockScalarDiagonal m a * up h.le δ) * up h.le g))) ∂ν ≤
      .ofReal (C * Grand.Cusp.height g ^ s * Real.exp ((m - n - 1 : ℝ) * lnd g)) := by
  have O := reduction_theory_aux_two k
  obtain ⟨s, C, H⟩ := FormsAsCovers.Infinity.True.ResonantSeries.exists_orbitMeetsAtMost_le_height_pow (B := BoundedEntriesSet₂ (4 * 4)) (mem_of_superset (O (n + 1)).nhd fun x hx a b =>
    ⟨Proofs₂.UnipotentMeasureStepAverage.box_mono (by norm_num) (hx a b).1, Proofs₂.UnipotentMeasureStepAverage.box_mono (by norm_num) (hx a b).2⟩) ((O (n + 1)).cpt (4 * 4))
  refine ⟨s, fun m h ν B Z => ?_⟩
  have := isFiniteMeasureOnCompacts_of_unfolding Z
  have M := reductionTheory_matrix_holds (Ad k) m
  obtain ⟨N, hN⟩ := PoincareSeriesCoefficients.mult ((O m).cpt 4)
  set Ω : Set (G k m) := ((BoundedEntriesSet₂ 4)⁻¹ * BoundedEntriesSet₂ 4 * (up h.le '' BoundedEntriesSet₂ (4 * 4))⁻¹)⁻¹ with hΩ
  have cΩ : IsCompact Ω := ((((O m).cpt 4).inv.mul ((O m).cpt 4)).mul (((O _).cpt _).image ((reduction_theory_aux_five k m _).2.1 h.le)).inv).inv
  refine ⟨N * (ν Ω).toReal * max C 0, by positivity, fun g => ?_⟩
  obtain ⟨γ, L, f, hL⟩ := H g
  have h1 : ∑' a : kˣ, (BoundedEntriesSet₂ 4).indicator (1 : G k m → ℝ≥0∞) (rat (blockScalarDiagonal m a) * 1) ≤ N :=
    (ENNReal.tsum_comp_le_tsum_of_injective (fun a b e => Units.ext (by
      simpa [Base.scalarMatrix_val₃] using congrArg (fun x : GL (Fin m) k => x.val ⟨0, by omega⟩ ⟨0, by omega⟩) e)) fun γ => (BoundedEntriesSet₂ 4).indicator 1 (rat γ * 1)).trans (hN 1)
  have h2 : ∑' δ : GL (Fin (n + 1)) k, (BoundedEntriesSet₂ (4 * 4)).indicator (1 : G k (n + 1) → ℝ≥0∞) (g⁻¹ * (rat δ * g)) ≤ L := by
    refine le_of_eq_of_le (((Equiv.mulLeft γ).tsum_eq _).symm.trans (tsum_congr fun δ => ?_)) (f g)
    congr 1
    show g⁻¹ * (rat (γ * δ) * g) = ((rat γ)⁻¹ * g)⁻¹ * (rat δ * g)
    simp [mul_assoc]
  have h3 : ∫⁻ y, Ω.indicator 1 ((up h.le g)⁻¹ * y * up h.le g) ∂ν = .ofReal (Real.exp ((m - n - 1 : ℝ) * lnd g)) * ν Ω := by
    rw [← lintegral_map (measurable_one.indicator cΩ.measurableSet) ((measurable_const_mul _).mul_const _), Z.cjU, lintegral_indicator_one cΩ.measurableSet]
    simp [sub_sub]
  have h4 (a : kˣ) (δ : GL (Fin (n + 1)) k) : ∫⁻ y, (BoundedEntriesSet₂ 4).indicator 1 ((up h.le g)⁻¹ * (y⁻¹ * (rat (blockScalarDiagonal m a * up h.le δ) * up h.le g))) ∂ν ≤
      (BoundedEntriesSet₂ 4).indicator 1 (rat (blockScalarDiagonal m a) * 1 : G k m) * ((BoundedEntriesSet₂ (4 * 4)).indicator 1 (g⁻¹ * (rat δ * g)) * ∫⁻ y, Ω.indicator 1 ((up h.le g)⁻¹ * y * up h.le g) ∂ν) := by
    refine le_trans ?_ (mul_le_mul_right (lintegral_const_mul' _ _ ?_).le _)
    refine le_trans (lintegral_mono_ae (Z.ae.mono fun y hy => Set.indicator_apply_le' (fun e => ?_) fun _ => zero_le)) (lintegral_const_mul' _ _ ?_).le
    · have r : (rat (blockScalarDiagonal m a) : G k m) = blockScalarDiagonal m (Units.map (algebraMap k (Ad k)).toMonoidHom a) := by
        ext a b : 2; simp [rat, Base.scalarMatrix_val₃, one_apply, apply_ite (algebraMap k (Ad k))]
      have u : (rat (up h.le δ) : G k m) = up h.le (rat δ) := ((reductionTheory_matrix_holds k m).map _ _).2.1 _ _ δ
      have w := (M.zs _).2.2 _ (M.nor _ _ _ _ le_rfl ((M.qz _ h.le _).2 ⟨1, g, (M.zs _).1, (one_mul _).symm⟩) hy).1
      rw [map_mul, r, u] at e
      obtain ⟨p1, p2, p3⟩ := parts h w (z := Units.map (algebraMap k (Ad k)).toMonoidHom a) (d := g⁻¹ * (rat δ * g)) (by
        convert e using 1
        rw [mul_assoc (blockScalarDiagonal _ _), ← (Base.scalarMatrix_commute₃ _ y⁻¹).left_comm, ← (Base.scalarMatrix_commute₃ _ (up h.le g)⁻¹).left_comm]
        simp [mul_assoc])
      rw [mul_one, r, Set.indicator_of_mem p1, Set.indicator_of_mem p2, Set.indicator_of_mem (Set.mem_inv.2 p3)]
      simp
    all_goals exact ne_top_of_le_ne_top ENNReal.one_ne_top (Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le)
  refine (ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum (h4 a)).trans ?_
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, h3]
  refine (mul_le_mul' h1 (mul_le_mul_left h2 _)).trans ?_
  have t := pow_nonneg (zero_le_one.trans (Grand.Cusp.one_le_height g)) s
  have hL' : (L : ℝ≥0∞) ≤ .ofReal (max C 0 * Grand.Cusp.height g ^ s) :=
    ENNReal.ofReal_natCast L ▸ ENNReal.ofReal_le_ofReal (hL.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) t))
  rw [ENNReal.ofReal_mul (by positivity), mul_assoc _ (max C 0), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul N.cast_nonneg,
    ENNReal.ofReal_natCast, ENNReal.ofReal_toReal cΩ.measure_lt_top.ne]
  exact (mul_le_mul_right (mul_le_mul_left hL' _) _).trans_eq (by ring)

theorem line (h : n + 1 < m) {u : Pl k} {τ : u.adicCompletion k} {q g : G k m} (hq : IsUnipotentFromRow (n + 1) q) (o : q * g ∈ BoundedEntriesSet₂ 4) (e : gv u (q * g) ∈ K0 u m τ) :
    ht (lastRow₄ g) ≤ 4 ^ Module.finrank ℚ k ∧ ∀ b : Fin m, b.val + 1 < m → ‖lastRow₄ (gv u g) b‖ ≤ ‖τ‖ * ‖lastRow₄ (gv u g)‖ := by
  have M := reductionTheory_matrix_holds (Ad k) m
  have l : lastRow₄ (q * g) = lastRow₄ g := by
    rw [M.lrow, ((M.z0 q).2.2.2.2.2.1 (by omega)).1 (PoincareSeriesCoefficients.partialMirabolic_mono (by omega) hq), ← M.lrow, one_mul]
  have l' : lastRow₄ (gv u (q * g)) = lastRow₄ (gv u g) := by
    rw [gv, ((M.map _ _).2.2.2 _).1, ((M.map _ _).2.2.2 _).1, l]
  rw [← l, ← l']
  refine ⟨?_, fun b hb => (e.2 b hb).trans (le_mul_of_one_le_right (norm_nonneg _) ?_)⟩
  · have b (i) : lastRow₄ (q * g) i ∈ box 4 := Same.lastRow_eq_of_pos (by omega) (q * g) ▸ (o _ i).1
    simpa using (s_ht k).le m _ 4 ∅ 1 (((s_ht k).prim m (q * g)).2 (by omega)) (by norm_num) (fun i => (b i).1)
      fun v => by simpa using (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (b i).2 v
  · obtain _ | m := m
    · omega
    exact Loc.one_le_norm_lastRow_of_mem_KO e.1

theorem n2_eq {f : G k m → ℂ} (hf : Continuous f) (h : Arcs.n2 f ^ 2 ≠ ⊤) : Arcs.n2 f ^ 2 = ‖∫ x, f x * conj (f x) ∂(RamanujanBound.Change.vol m k)‖ₑ := by
  rw [Cv.n2_sq hf] at h ⊢
  have e (x) : ‖f x‖ₑ ^ 2 = .ofReal (‖f x‖ ^ 2) := by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [mul_conj', ← ofReal_pow, integral_complex_ofReal, e] at h ⊢
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg _) (hf.norm.fun_pow 2).aestronglyMeasurable, ← ofReal_norm, norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h]

end Point
open Point in
theorem s_point (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_point k := by
  intro n _
  obtain ⟨s, H⟩ := count (k := k) n
  refine ⟨s, fun m h => ?_⟩
  obtain ⟨ν, B, Z, hco⟩ := exists_co (k := k) h
  obtain ⟨C, C0, H⟩ := H m h ν B Z
  refine ⟨1 / 2, by norm_num, C + 4 ^ Module.finrank ℚ k, by positivity, fun u τ b F D r g cb bb ib sb hF r1 hr th => ?_⟩
  have := prob Z
  have : SFinite (ν.restrict B) := have := IsFiniteMeasure.toSigmaFinite (ν.restrict B); instSFiniteOfSigmaFinite
  have M := reductionTheory_matrix_holds (Ad k) m
  have D0 : 0 ≤ D := (norm_nonneg _).trans (bb 1)
  have kb : HasCompactSupport b := .intro ((reduction_theory_aux_two k m).cpt 2) fun x hx => by_contra fun e => hx (Same.mem_boundedSet_two_of_near (sb x e).1 le_rfl)
  have nb : Integrable b .haar := cb.integrable_of_hasCompactSupport kb
  set γ := up h.le g with hγ
  have qγ : IsUnipotentFromRow (n + 1) γ := (M.qz _ h.le _).2 ⟨1, g, (M.zs _).1, (one_mul _).symm⟩
  let c (x y : G k m) : ℂ := conj (b (γ⁻¹ * y * x))
  have cc (x) : Continuous (c x) := continuous_conj.comp (cb.comp ((continuous_const_mul _).mul continuous_const))
  have kc (x) : HasCompactSupport (c x) := (kb.comp_homeomorph ((Homeomorph.mulLeft γ⁻¹).trans (Homeomorph.mulRight x))).comp_left (map_zero conj)
  obtain ⟨Ω, dp⟩ := depth Z (cc 1) (kc 1)
  set Θ := ser n m (A n ν B (c 1)) with hΘ
  have aΘ : Arcs.Aut Θ := ((s_ser k).inv m n Ω _ dp).2.1
  have P (F : G k m → ℂ) (hF : Arcs.Aut F) : ∫ y in B, (∫ x, b x * F (y * γ * x) ∂.haar) * conj (ch n y) ∂ν = ∫ x, F x * conj (Θ x) ∂(RamanujanBound.Change.vol m k) := by
    rw [← pair Z (cc 1) (kc 1) hF]
    congr 1; funext y
    rw [← integral_mul_left_eq_self _ γ⁻¹]
    simp [c, mul_assoc]
  have sc {x y : G k m} (hx : b x ≠ 0) (e : c x y ≠ 0) : γ⁻¹ * y ∈ BoundedEntriesSet₂ 4 ∧ gv u (γ⁻¹ * y) ∈ K0 u m τ := by
    have e' := sb _ ((map_ne_zero conj).1 e)
    exact ⟨by simpa using near_div e'.1 (sb x hx).1, show _ ∈ Bump.K0G u m τ by simpa using (Bump.K0G u m τ).mul_mem e'.2 ((Bump.K0G u m τ).inv_mem (sb x hx).2)⟩
  set E := ENNReal.ofReal D * .ofReal (C * Grand.Cusp.height g ^ s * Real.exp ((m - n - 1 : ℝ) * lnd g)) with hE
  have L (x : G k m) (hx : b x ≠ 0) : ‖∫ y in B, Θ (y * γ * x) * conj (ch n y) ∂ν‖ₑ ≤ E := by
    obtain ⟨Ω, dp⟩ := depth Z (cc x) (kc x)
    have e (y) : Θ (y * x) = ser n m (A n ν B (c x)) y := by simp only [hΘ, ser, A, K, c, mul_assoc, mul_one]
    simp only [e]
    rw [← hco _ (PoincareSeriesCoefficients.boundedContinuous_poincareSeries dp), s_line k (s_ht k) n m h u τ (4 ^ Module.finrank ℚ k) r Ω _ n le_rfl dp (fun z hz => ?_) r1
      (by nlinarith [norm_nonneg τ]) g th]
    · refine (ser_le Z (cc x) (kc x) h.le _).trans (le_trans ?_ (mul_le_mul_right (H g) _))
      simp only [← ENNReal.tsum_mul_left, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun δ => lintegral_mono fun y => ?_
      by_cases z : c x (y⁻¹ * (rat (blockScalarDiagonal m a * up h.le δ) * γ)) = 0
      · exact (enorm_eq_zero.2 z).trans_le zero_le
      · simp only []
        rw [Set.indicator_of_mem (sc hx z).1, Pi.one_apply, mul_one, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((norm_conj _).trans_le (bb _))
    · obtain ⟨δ, q, y, hy, w⟩ := A_ne Z hz
      have w := sc hx w
      simp only [← mul_assoc] at w
      have Q := M.qs (n + 1)
      exact line h (Q.2.1 _ _ (Q.2.1 _ _ (Q.2.2 _ qγ) (Q.2.2 _ fun a b _ e => (Z.zB y hy).1 a b e)) (PoincareSeriesCoefficients.partialMirabolic_mono n.le_succ (partialMirabolic_rational q))) w.1 w.2
  have nΘ : Arcs.n2 Θ ^ 2 ≤ E := by
    obtain ⟨-, T, hT⟩ := PoincareSeriesCoefficients.bc dp
    obtain ⟨cΘ, U, hU⟩ := aΘ.1
    obtain ⟨W, hW⟩ := PoincareSeriesCoefficients.bound Ω
    rw [n2_eq cΘ (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((measure_mono Set.inter_subset_left).trans_lt dp.2.2.1.measure_lt_top).ne) (hW n _ T dp hT).2), ← P Θ aΘ]
    have j : Integrable (Function.uncurry fun y x : G k m => b x * (Θ (y * γ * x) * conj (ch n y))) ((ν.restrict B).prod .haar) :=
      (nb.comp_snd _).mul_bdd (c := U) ((cΘ.comp ((continuous_fst.mul continuous_const).mul continuous_snd)).mul
        (continuous_conj.comp (continuous_unipotentCharacter₄.comp continuous_fst))).aestronglyMeasurable (.of_forall fun p => by simpa [norm_unipotentCharacter₂] using hU _)
    simp only [← integral_mul_const, mul_assoc (b _)]
    rw [integral_integral_swap j]
    simp only [integral_const_mul]
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono (g := fun x => ‖b x‖ₑ * E) fun x => ?_).trans ?_)
    · by_cases z : b x = 0
      · simp [z]
      · simp only [enorm_mul]; exact mul_le_mul_right (L x z) _
    · rw [lintegral_mul_const'' _ nb.1.enorm, ← ofReal_integral_norm_eq_lintegral_enorm nb]
      exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ib)
  rw [hco (Arcs.act b F) (Cv.bc nb measurable_id hF.1)]
  refine (congrArg (‖·‖ₑ ^ 2) (P F hF)).trans_le ((pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans ?_)
  simp only [enorm_mul, ← ofReal_norm (conj _), norm_conj]
  simp only [ofReal_norm]
  refine (Cv.cs hF.1.1.measurable.enorm.aemeasurable aΘ.1.1.measurable.enorm.aemeasurable).trans ?_
  rw [← Cv.n2_sq hF.1.1, ← Cv.n2_sq aΘ.1.1, mul_comm]
  refine mul_le_mul_left (nΘ.trans ?_) _
  rw [hE, ← ENNReal.ofReal_mul D0]
  have t := mul_nonneg (mul_nonneg D0 (pow_nonneg (zero_le_one.trans (Grand.Cusp.one_le_height g)) s)) (Real.exp_pos ((m - n - 1 : ℝ) * lnd g)).le
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg t (pow_pos four_pos (Module.finrank ℚ k)).le])

end GeneralLinearForms.Steinberg
