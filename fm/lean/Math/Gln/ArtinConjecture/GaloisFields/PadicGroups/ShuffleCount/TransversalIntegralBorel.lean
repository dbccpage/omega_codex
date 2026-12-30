import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShuffleCount.TransversalIntegral
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.DiagonalElements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter MeasureTheory
open scoped Classical Pointwise Matrix ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShuffleOrbitFiltration
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet Equiv ArtinGaloisProofs.f43

variable {x : LocalCorrespondence.LF} {n i : ℕ} {C : Fin n → (x.Kˣ →* ℂˣ)}

theorem van_lev {r : ℕ} {f : GL (Fin n) x.K → ℂ} (h : Van i r f) {l : GL (Fin n) x.K} (hl : IsLev i l) :
    Van i r (rr l f) := by
  have := vanishesBelow_rightTranslate h hl 0
  rwa [uni_zero, mul_one] at this

theorem ball_meas (ι : Type) [Fintype ι] (m : ℤ) :
    (Measure.pi fun _ : ι => SymplecticTransfer.localFieldHaar x.v).real (Ball (x := x) m) = (SymplecticTransfer.qv x.v ^ m) ^ Fintype.card ι := by
  have e : Ball (x := x) (ι := ι) m = Set.pi Set.univ fun _ => {z : x.K | ‖z‖ ≤ SymplecticTransfer.qv x.v ^ m} := by
    ext u; simp [Ball]
  rw [e, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
    Finset.prod_congr rfl fun _ _ => by rw [SymplecticTransfer.localVolume_ball, ENNReal.toReal_ofReal (zpow_nonneg (SymplecticTransfer.residueCard_pos₃ x.v).le m)],
    Finset.prod_const, Finset.card_univ]

theorem diag_lev (d : Fin n → x.Kˣ) : IsLev i (diagonalGL₂ d) := fun a c hac => by
  show Matrix.diagonal _ a c = 0
  rw [Matrix.diagonal_apply_ne _ (fun e => by subst e; tauto)]

theorem blockConj_diagonal_inv_apply (d : Fin n → x.Kˣ) (u : RamanujanSelberg.Blk n i → x.K) (p : RamanujanSelberg.Blk n i) :
    cj (diagonalGL₂ d)⁻¹ u p = ((d p.1.1 : x.K))⁻¹ * u p * d p.1.2 := by
  have e : ((diagonalGL₂ d)⁻¹).val = Matrix.diagonal fun a => ((d a : x.K))⁻¹ := by
    rw [Matrix.coe_units_inv, show (diagonalGL₂ d).val = Matrix.diagonal fun a => (d a : x.K) from rfl]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext a; exact inv_mul_cancel₀ (d a).ne_zero
  rw [cj, inv_inv, e, show (diagonalGL₂ d).val = Matrix.diagonal fun a => (d a : x.K) from rfl, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  simp [RamanujanSelberg.blk, p.2]

def DiagonalShuffleScalar (C : Fin n → (x.Kˣ →* ℂˣ)) (w : Shuffle₂ n i) (d : Fin n → x.K) : ℂ :=
  (∏ a, fac C (w.1 a) (d a)) * ∏ p : TransversalCoordinates w, ((‖d p.1.1.1‖ / ‖d p.1.1.2‖ : ℝ) : ℂ)

theorem transversalIntegral_diagonal {f : GL (Fin n) x.K → ℂ} (hf : f ∈ PS C) (w : Shuffle₂ n i) (d : Fin n → x.Kˣ) :
    TransversalIntegral w (rr (diagonalGL₂ d) f) = DiagonalShuffleScalar C w (fun a => d a) * TransversalIntegral w f := by
  let s : TransversalCoordinates w → x.K := fun p => (d p.1.1.1 : x.K)⁻¹ * d p.1.1.2
  have hs : ∀ p, s p ≠ 0 := fun p => mul_ne_zero (inv_ne_zero (d _).ne_zero) (d _).ne_zero
  have hq : IsShuffleUpperTriangular w (diagonalGL₂ d) := fun a c hac => Matrix.diagonal_apply_ne _ (fun e => by subst e; exact lt_irrefl _ hac)
  have e : ∀ z, rr (diagonalGL₂ d) f (P0 w.1 * RamanujanSelberg.uni (ext w z)) =
      (∏ a, fac C (w.1 a) (d a : x.K)) * f (P0 w.1 * RamanujanSelberg.uni (ext w fun p => s p * z p)) := fun z => by
    show f (_ * _) = _
    rw [mul_assoc, blockUnipotent_mul_levi (diag_lev d), ← mul_assoc, principalSeries_apply_shuffle_mul hf hq]
    congr 1
    · exact Finset.prod_congr rfl fun a _ => by simp [diagonalGL₂]
    · congr 3; funext p
      rw [blockConj_diagonal_inv_apply, ext, ext]
      split_ifs with hp
      · simp only [s]; ring
      · simp
  unfold TransversalIntegral
  simp only [e, integral_const_mul, DiagonalShuffleScalar, mul_assoc]
  congr 1
  let E : (TransversalCoordinates w → x.K) ≃ₜ (TransversalCoordinates w → x.K) := Homeomorph.piCongrRight fun p => Homeomorph.mulLeft₀ (s p) (hs p)
  have hmap : (Measure.pi fun _ : TransversalCoordinates w => SymplecticTransfer.localFieldHaar x.v).map E =
      ENNReal.ofReal (∏ p : TransversalCoordinates w, ‖s p‖⁻¹) • Measure.pi fun _ => SymplecticTransfer.localFieldHaar x.v := by
    have key := fun p => SymplecticTransfer.addHaar_map_mul_left_local (SymplecticTransfer.localFieldHaar x.v) (hs p)
    have : ∀ p, SigmaFinite ((SymplecticTransfer.localFieldHaar x.v).map (s p * ·)) := fun p => MeasurableEquiv.sigmaFinite_map (Homeomorph.mulLeft₀ (s p) (hs p)).toMeasurableEquiv
    rw [show (⇑E : (TransversalCoordinates w → x.K) → TransversalCoordinates w → x.K) = fun z p => s p * z p from rfl,
      Measure.pi_map_pi (fun p => (measurable_const_mul (s p)).aemeasurable),
      ENNReal.ofReal_prod_of_nonneg (fun p _ => inv_nonneg.2 (norm_nonneg _))]
    refine (Measure.pi_eq fun S hS => ?_)
    simp only [key, Measure.smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib]
  refine (SymplecticTransfer.integral_of_map E (Finset.prod_nonneg fun p _ => inv_nonneg.2 (norm_nonneg _)) hmap
    fun z => f (P0 w.1 * RamanujanSelberg.uni (ext w z))).trans ?_
  congr 1
  rw [Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun p _ => by simp [s, div_eq_mul_inv, mul_comm]

theorem cj_mem_ball_of_integral {v : GL (Fin n) x.K} (hv : v ∈ RamanujanSelberg.KO x.v n) {m : ℤ} {u : RamanujanSelberg.Blk n i → x.K} (hu : u ∈ Ball m) :
    cj v u ∈ Ball m := fun p => by
  have h0 : (0 : ℝ) ≤ SymplecticTransfer.qv x.v ^ m := zpow_nonneg (SymplecticTransfer.residueCard_pos₃ x.v).le m
  rw [cj, Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun c _ => ?_
  rw [norm_mul, Matrix.mul_apply]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Valued.toNormedField.norm_le_one_iff.2 ((mem_integralGL_iff_hasIntegralEntries.1 hv).2 _ _))).trans ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun a _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Valued.toNormedField.norm_le_one_iff.2 ((mem_integralGL_iff_hasIntegralEntries.1 hv).1 _ _))).trans ?_
  simp only [RamanujanSelberg.blk, Matrix.of_apply]
  split_ifs
  · exact hu _
  · rw [norm_zero]; exact h0

theorem blockConj_inv_blockConj {v : GL (Fin n) x.K} (hv : IsLev i v) (u : RamanujanSelberg.Blk n i → x.K) : cj v⁻¹ (cj v u) = u := uni_inj <| by
  rw [← conj_uni (lev_iff.2 (lev_iff.1 hv).units_inv_right), ← conj_uni hv]; group

def cjA {v : GL (Fin n) x.K} (hv : IsLev i v) : (RamanujanSelberg.Blk n i → x.K) ≃+ (RamanujanSelberg.Blk n i → x.K) where
  toFun := cj v
  invFun := cj v⁻¹
  left_inv := blockConj_inv_blockConj hv
  right_inv u := by simpa using blockConj_inv_blockConj (lev_iff.2 (lev_iff.1 hv).units_inv_right : IsLev i v⁻¹) u
  map_add' u u' := uni_inj <| by rw [uni_add, ← conj_uni hv, ← conj_uni hv, ← conj_uni hv, uni_add]; group

theorem continuous_blockConj (v : GL (Fin n) x.K) : Continuous (cj (i := i) v) := by
  refine continuous_pi fun p => ?_
  simp only [cj, Matrix.mul_apply, RamanujanSelberg.blk, Matrix.of_apply]
  refine continuous_finsetSum _ fun a _ => (continuous_finsetSum _ fun c _ => continuous_const.mul ?_).mul continuous_const
  split_ifs <;> fun_prop

theorem ball_measurable (ι : Type) [Fintype ι] (m : ℤ) : MeasurableSet (Ball (x := x) (ι := ι) m) := by
  rw [Ball, Set.ofPred_forall]
  exact MeasurableSet.iInter fun p => measurableSet_le (measurable_norm.comp (measurable_pi_apply p)) measurable_const

theorem ball_pos (ι : Type) [Fintype ι] (m : ℤ) :
    (0 : ℝ) < (Measure.pi fun _ : ι => SymplecticTransfer.localFieldHaar x.v).real (Ball (x := x) m) := by
  rw [ball_meas]; exact pow_pos (zpow_pos (SymplecticTransfer.residueCard_pos₃ x.v) m) _

theorem integral_ball_blockConj {v : GL (Fin n) x.K} (hl : IsLev i v) (hK : v ∈ RamanujanSelberg.KO x.v n) (m : ℤ) (φ : (RamanujanSelberg.Blk n i → x.K) → ℂ) :
    ∫ u in Ball m, φ (cj v u) ∂Measure.pi (fun _ : RamanujanSelberg.Blk n i => SymplecticTransfer.localFieldHaar x.v) =
      ∫ u in Ball m, φ u ∂Measure.pi (fun _ : RamanujanSelberg.Blk n i => SymplecticTransfer.localFieldHaar x.v) := by
  let μ := Measure.pi fun _ : RamanujanSelberg.Blk n i => SymplecticTransfer.localFieldHaar x.v
  let E : (RamanujanSelberg.Blk n i → x.K) ≃ₜ (RamanujanSelberg.Blk n i → x.K) :=
    { (cjA hl).toEquiv with continuous_toFun := continuous_blockConj _, continuous_invFun := continuous_blockConj _ }
  have pre : ∀ u, E u ∈ Ball m ↔ u ∈ Ball m := fun u => ⟨fun hh => by
      have := cj_mem_ball_of_integral (i := i) (inv_mem hK) hh
      rwa [show cj v⁻¹ (E u) = u from blockConj_inv_blockConj hl u] at this, fun hh => cj_mem_ball_of_integral hK hh⟩
  have hpos := ball_pos (x := x) (RamanujanSelberg.Blk n i) m
  have hmap : μ.map E = ENNReal.ofReal 1 • μ :=
    SymplecticTransfer.map_eq_of_set μ (cjA hl) (continuous_blockConj _) (continuous_blockConj _) (ball_measurable _ m)
      (fun e => hpos.ne' (by rw [measureReal_def, e]; simp))
      (fun e => hpos.ne' (by rw [measureReal_def, e]; simp))
      (by rw [ENNReal.ofReal_one, one_mul]; exact congrArg μ (Set.ext pre))
  have e3 := SymplecticTransfer.integral_of_map E zero_le_one hmap ((Ball m).indicator φ)
  rw [Complex.ofReal_one, one_mul] at e3
  rw [← integral_indicator (ball_measurable _ m), ← integral_indicator (ball_measurable _ m)]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)).trans e3
  simp only [Set.indicator_apply, pre]
  rfl

theorem transversalIntegral_integral_unipotent (h : Stab (PS C)) {f : GL (Fin n) x.K → ℂ} (hf : f ∈ PS C) (w : Shuffle₂ n i) (hv : Van i (wt w) f)
    {v : GL (Fin n) x.K} (hl : v ∈ IntegralLeviSubgroup i) (hu : v.val.BlockTriangular id) (hd : ∀ a, v.val a a = 1) :
    TransversalIntegral w (rr v f) = TransversalIntegral w f := by
  obtain ⟨hL, hK⟩ := mem_integralLevi_iff.1 hl
  obtain ⟨m, h1, h2⟩ := ((ballIntegral_eq_volume_mul_transversalIntegral (h v f hf) w (van_lev hv hL)).and (ballIntegral_eq_volume_mul_transversalIntegral hf w hv)).exists
  have e : ∀ u, rr v f (P0 w.1 * RamanujanSelberg.uni u) = f (P0 w.1 * RamanujanSelberg.uni (cj v⁻¹ u)) := fun u => by
    show f (_ * _) = _
    rw [mul_assoc, blockUnipotent_mul_levi hL, ← mul_assoc, principalSeries_apply_shuffle_mul hf (isShuffleUpperTriangular_of_levi hL hu),
      Finset.prod_eq_one fun a _ => by rw [hd, fac_one], one_mul]
  simp only [e] at h1
  rw [integral_ball_blockConj (lev_iff.2 (lev_iff.1 hL).units_inv_right) (inv_mem hK) m fun u => f (P0 w.1 * RamanujanSelberg.uni u), h2] at h1
  exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (ball_pos _ m).ne') h1).symm

theorem transversalIntegral_borel (h : Stab (PS C)) {f : GL (Fin n) x.K → ℂ} (hf : f ∈ PS C) (w : Shuffle₂ n i) (hv : Van i (wt w) f)
    {b : GL (Fin n) x.K} (hl : IsLev i b) (hu : b.val.BlockTriangular id) :
    TransversalIntegral w (rr b f) = DiagonalShuffleScalar C w (fun a => b.val a a) * TransversalIntegral w f := by
  have hd : ∀ a, b.val a a ≠ 0 := fun a => by
    have := b.det_ne_zero
    rw [Matrix.det_of_isUpperTriangular hu] at this
    exact Finset.prod_ne_zero_iff.1 this a (Finset.mem_univ a)
  let t : GL (Fin n) x.K := diagonalGL₂ fun a => Units.mk0 _ (hd a)
  let v : GL (Fin n) x.K := t⁻¹ * b
  have hbv : rr b f = rr t (rr v f) := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  rw [hbv, transversalIntegral_diagonal (h v f hf)]
  congr 1
  have tv : t.val = Matrix.diagonal fun a => b.val a a := rfl
  have ti : (t⁻¹).val = Matrix.diagonal fun a => (b.val a a)⁻¹ := by
    rw [Matrix.coe_units_inv, tv]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext a; exact inv_mul_cancel₀ (hd a)
  have ve : ∀ a c, v.val a c = (b.val a a)⁻¹ * b.val a c := fun a c => by rw [Units.val_mul, ti, Matrix.diagonal_mul]
  have vd : ∀ a, v.val a a = 1 := fun a => by rw [ve, inv_mul_cancel₀ (hd a)]
  have vu : v.val.BlockTriangular id := fun a c hac => by rw [ve, hu hac, mul_zero]
  have vl : IsLev i v := fun a c hac => by rw [ve, hl a c hac, mul_zero]
  have vu' : (v⁻¹).val.BlockTriangular id := by
    have : Invertible v.val := v.invertible
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular vu
  have vd' : ∀ a, (v⁻¹).val a a = 1 := fun a => by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) x.K => M a a) (Units.mul_inv v)
    rw [Matrix.mul_apply, Finset.sum_eq_single a, vd, one_mul, Matrix.one_apply_eq] at this
    · exact this
    · intro c _ hc
      rcases lt_or_gt_of_ne hc with l | l
      · rw [vu l, zero_mul]
      · rw [vu' l, mul_zero]
    · simp
  obtain ⟨π0, hπ⟩ := NormedField.exists_norm_lt_one x.K
  have ev : ∀ᶠ K : ℕ in atTop, ∀ a c, ‖π0‖ ^ K * ‖v.val a c‖ ≤ 1 ∧ ‖π0‖ ^ K * ‖(v⁻¹).val a c‖ ≤ 1 := by
    have : ∀ r : ℝ, ∀ᶠ K : ℕ in atTop, ‖π0‖ ^ K * r ≤ 1 := fun r => by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hπ.2).mul_const r
      rw [zero_mul] at this
      exact this.eventually (eventually_le_nhds zero_lt_one)
    simp only [eventually_all]; exact fun a c => (this _).and (this _)
  obtain ⟨K, hK⟩ := ev.exists
  let d : Fin n → x.Kˣ := fun a => Units.mk0 π0 (norm_pos_iff.1 hπ.1) ^ (K * (n - a.val))
  let t0 : GL (Fin n) x.K := diagonalGL₂ d
  have d0v : t0.val = Matrix.diagonal fun a => (d a : x.K) := rfl
  have d0i : (t0⁻¹).val = Matrix.diagonal fun a => ((d a : x.K))⁻¹ := by
    rw [Matrix.coe_units_inv, d0v]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext a; exact inv_mul_cancel₀ (d a).ne_zero
  have small : ∀ M : Matrix (Fin n) (Fin n) x.K, M.BlockTriangular id → (∀ a, M a a = 1) →
      (∀ a c, ‖π0‖ ^ K * ‖M a c‖ ≤ 1) → HasIntegralEntries₃ (t0.val * M * (t0⁻¹).val) := fun M h1 h2 h3 a c => by
    rw [← Valued.toNormedField.norm_le_one_iff, d0i, Matrix.mul_diagonal, d0v, Matrix.diagonal_mul]
    rcases lt_trichotomy a c with l | l | l
    · have hac : a.val < c.val := l
      obtain ⟨j, hj⟩ : ∃ j, K * (n - a.val) = K * (n - c.val) + K + j := ⟨K * (c.val - a.val - 1), by
        have := c.isLt
        rw [show n - a.val = (n - c.val) + 1 + (c.val - a.val - 1) by omega]; ring⟩
      have hne : ‖π0‖ ^ (K * (n - c.val)) ≠ 0 := pow_ne_zero _ (ne_of_gt hπ.1)
      rw [norm_mul, norm_mul, norm_inv]
      simp only [d, hj, pow_add, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, norm_mul, norm_pow]
      calc _ = ‖π0‖ ^ j * (‖π0‖ ^ K * ‖M a c‖) := by field_simp
        _ ≤ 1 := mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hπ.2.le) (by positivity) (h3 a c)
    · subst l; rw [h2, mul_one, mul_inv_cancel₀ (d a).ne_zero, norm_one]
    · rw [h1 l, mul_zero, zero_mul, norm_zero]; exact zero_le_one
  let v' : GL (Fin n) x.K := t0 * v * t0⁻¹
  have v'e : ∀ a c, v'.val a c = (d a : x.K) * v.val a c * (d c : x.K)⁻¹ := fun a c => by
    rw [Units.val_mul, Units.val_mul, d0i, Matrix.mul_diagonal, d0v, Matrix.diagonal_mul]
  have v'LO : v' ∈ IntegralLeviSubgroup i := mem_integralLevi_iff.2 ⟨fun a c hac => by rw [v'e, vl a c hac, mul_zero, zero_mul], mem_integralGL_iff_hasIntegralEntries.2
    ⟨small _ vu vd fun a c => (hK a c).1,
      by rw [show v'⁻¹ = t0 * v⁻¹ * t0⁻¹ by simp only [v']; group]; exact small _ vu' vd' fun a c => (hK a c).2⟩⟩
  have e : rr v f = rr t0⁻¹ (rr v' (rr t0 f)) := by
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]; congr 2; simp only [v']; group
  have hinv : t0⁻¹ = diagonalGL₂ fun a => (d a)⁻¹ := Units.ext (d0i.trans (by
    show _ = Matrix.diagonal _
    congr 1; funext a; rw [Units.val_inv_eq_inv_val]))
  rw [e, hinv, transversalIntegral_diagonal (h _ _ (h _ _ hf)), transversalIntegral_integral_unipotent h (h _ _ hf) w (van_lev hv (diag_lev d)) v'LO
    (fun a c hac => by rw [v'e, vu hac, mul_zero, zero_mul]) (fun a => by rw [v'e, vd, mul_one, mul_inv_cancel₀ (d a).ne_zero]),
    ← transversalIntegral_diagonal (h _ _ hf), ← hinv, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

end ArtinGaloisProofs.ShuffleOrbitFiltration
