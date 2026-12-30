import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.LongElement
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.IntegralExchange
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂

variable {x : LocalCorrespondence.LF} {n r m : ℕ}

theorem q_one_lt (x : LocalCorrespondence.LF) : (1 : ℝ) < x.q := SymplecticTransfer.one_lt_residueCard₇ x.v

def P (x : LocalCorrespondence.LF) (a : Fin m → ℤ) : ℝ := (x.q : ℝ) ^ (-(∑ i, a i))

theorem P_pos (a : Fin m → ℤ) : 0 < P x a := zpow_pos (zero_lt_one.trans (q_one_lt x)) _

def qf (x : LocalCorrespondence.LF) (a : Fin m → ℤ) : ℂ := ∏ i, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)

def CellIntegrandOnCompact (D : LocalCorrespondence.Ms x) (h : r ≤ n) (W : x.G n → ℂ) (W' : x.G r → ℂ) (a : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) : ℂ :=
  W (E h (tD D a * k.1)) * W' (tD D a * k.1)

def CellIntegralOnCompact (D : LocalCorrespondence.Ms x) (h : r ≤ n) (W : x.G n → ℂ) (W' : x.G r → ℂ) (a : Fin r → ℤ) : ℂ :=
  ∫ k, CellIntegrandOnCompact D h W W' a k ∂D.dk r

theorem psi_eq (D : LocalCorrespondence.Ms x) (h : r ≤ n) (W : x.G n → ℂ) (W' : x.G r → ℂ) (s : ℂ) :
    DualZetaIntegral D n r W W' s = ∑' a : Fin r → ℤ, qf x a * ((P x a : ℂ) ^ (s + ((n : ℂ) - r - 1) / 2) * CellIntegralOnCompact D h W W' a) := by
  unfold DualZetaIntegral LocalCorrespondence.iwasawaIntegral₂
  refine tsum_congr fun a => ?_
  refine congrArg (qf x a * ·) ?_
  rw [CellIntegralOnCompact, ← integral_const_mul]
  refine congrArg (fun f : RamanujanSelberg.KO x.v r → ℂ => ∫ k, f k ∂D.dk r) (funext fun k => ?_)
  show LocalCorrespondence.ev _ (tD D a * k.1).val = _
  rw [ArtinGaloisProofs.GodementJacquetCases.ev_val]
  show LocalCorrespondence.ev W (blockShiftPermMatrix n r * upperLeftBlockEmbed n (tD D a * k.1).val) * _ * absDetCpow _ _ = _
  rw [← E_val h, ArtinGaloisProofs.GodementJacquetCases.ev_val, absDetCpow, norm_det_torus_mul_compact D a k.2, CellIntegrandOnCompact]
  unfold P
  ring

theorem isFiniteMeasure_maximalCompact (D : LocalCorrespondence.Ms x) (r : ℕ) : IsFiniteMeasure (D.dk r) := by
  have : BorelSpace (RamanujanSelberg.KO x.v r) := ⟨rfl⟩
  have : CompactSpace (RamanujanSelberg.KO x.v r) := isCompact_iff_compactSpace.1 (ArtinGaloisProofs.GodementJacquetCases.integralGL_isCompact₂ r)
  have := D.haarK r
  exact isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace.2 inferInstance

theorem cont_E (h : r ≤ n) : Continuous fun g : x.G r => (E h g).val := by
  simp only [E_val]
  refine Continuous.matrix_mul continuous_const (continuous_pi fun i => continuous_pi fun j => ?_)
  simp only [upperLeftBlockEmbed, Matrix.of_apply]
  split_ifs
  · exact Units.continuous_val.matrix_elem _ _
  all_goals exact continuous_const

theorem loc_const {Ω : Type} (W : Ω → x.G n → ℂ) (hL : LevelW W) {S : Type} [TopologicalSpace S]
    (φ : S → x.G n) (hφ : Continuous fun t => (φ t).val) : IsLocallyConstant fun t o => W o (φ t) := by
  obtain ⟨V, hV, hW⟩ := hL
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t₀
  have hc : Continuous fun t => ((φ t₀)⁻¹).val * (φ t).val := continuous_const.matrix_mul hφ
  have h1 : ((φ t₀)⁻¹).val * (φ t₀).val = 1 := Units.inv_mul _
  have := hc.continuousAt.preimage_mem_nhds (x := t₀) (t := V) (h1.symm ▸ hV)
  filter_upwards [this] with t ht
  funext o
  have := hW o (φ t₀) ((φ t₀)⁻¹ * φ t) ht
  rwa [mul_inv_cancel_left] at this

theorem meas_lc {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] [TopologicalSpace S] [OpensMeasurableSpace S]
    [CompactSpace S] (φ : S → Ω → ℂ) (hφ : IsLocallyConstant φ) (hm : ∀ t, Measurable (φ t)) :
    Measurable fun p : Ω × S => φ p.2 p.1 := by
  have hfin := hφ.range_finite
  have e : (fun p : Ω × S => φ p.2 p.1) =
      fun p => ∑ y ∈ hfin.toFinset, if φ p.2 = y then y p.1 else 0 := by
    funext p
    rw [Finset.sum_ite_eq, if_pos (hfin.mem_toFinset.2 ⟨_, rfl⟩)]
  rw [e]
  refine Finset.measurable_sum _ fun y hy => ?_
  obtain ⟨t, rfl⟩ := hfin.mem_toFinset.1 hy
  refine Measurable.ite ?_ ((hm t).comp measurable_fst) measurable_const
  exact measurable_snd ((hφ.isOpen_fiber (φ t)).measurableSet)

theorem measurable_cellIntegrandOnCompact (D : LocalCorrespondence.Ms x) (h : r ≤ n) {Ω : Type} [MeasurableSpace Ω] (W : Ω → x.G n → ℂ) (hL : LevelW W)
    (hm : ∀ g, Measurable fun o => W o g) (W' : x.G r → ℂ) (hL' : LevelW (fun _ : Unit => W'))
    (a : Fin r → ℤ) : Measurable fun p : Ω × RamanujanSelberg.KO x.v r => CellIntegrandOnCompact D h (W p.1) W' a p.2 := by
  have : BorelSpace (RamanujanSelberg.KO x.v r) := ⟨rfl⟩
  have : CompactSpace (RamanujanSelberg.KO x.v r) := isCompact_iff_compactSpace.1 (ArtinGaloisProofs.GodementJacquetCases.integralGL_isCompact₂ r)
  let φ : RamanujanSelberg.KO x.v r → x.G r := fun k => tD D a * k.1
  have hc : Continuous φ := continuous_const.mul continuous_subtype_val
  have l1 : IsLocallyConstant fun (k : RamanujanSelberg.KO x.v r) (o : Ω) => W o (E h (φ k)) :=
    loc_const (S := RamanujanSelberg.KO x.v r) W hL (fun k => E h (φ k)) ((cont_E h).comp hc)
  have l2 : IsLocallyConstant fun (k : RamanujanSelberg.KO x.v r) (_ : Unit) => W' (φ k) :=
    loc_const (S := RamanujanSelberg.KO x.v r) (fun _ : Unit => W') hL' φ (Units.continuous_val.comp hc)
  have h1 : Measurable fun p : Ω × RamanujanSelberg.KO x.v r => W p.1 (E h (φ p.2)) :=
    meas_lc (fun (k : RamanujanSelberg.KO x.v r) (o : Ω) => W o (E h (φ k))) l1 fun k => hm (E h (φ k))
  have h2 : Measurable fun p : Unit × RamanujanSelberg.KO x.v r => W' (φ p.2) :=
    meas_lc (fun (k : RamanujanSelberg.KO x.v r) (_ : Unit) => W' (φ k)) l2 fun k => measurable_const
  have h3 : Measurable fun p : Ω × RamanujanSelberg.KO x.v r => W' (φ p.2) :=
    Measurable.comp (f := fun p : Ω × RamanujanSelberg.KO x.v r => ((), p.2)) h2 (measurable_const.prodMk measurable_snd)
  exact Measurable.mul (f := fun p : Ω × RamanujanSelberg.KO x.v r => W p.1 (E h (φ p.2))) h1 h3

theorem sum_geo : ∀ (r : ℕ) {B : ℝ}, 0 ≤ B → B < 1 →
    Summable fun a : Fin r → ℤ => B ^ ∑ i, (a i).natAbs := by
  intro r
  induction r with
  | zero => intro B _ _; exact Summable.of_finite
  | succ r ih =>
    intro B h0 h1
    have hz : Summable fun z : ℤ => B ^ z.natAbs := Summable.of_nat_of_neg
      (by simpa using summable_geometric_of_lt_one h0 h1) (by simpa using summable_geometric_of_lt_one h0 h1)
    have := hz.mul_of_nonneg (ih h0 h1) (fun _ => pow_nonneg h0 _) (fun _ => pow_nonneg h0 _)
    refine ((Fin.consEquiv fun _ : Fin (r + 1) => ℤ).summable_iff).1 ?_
    refine this.congr fun p => ?_
    simp [Fin.consEquiv, Fin.sum_univ_succ, pow_add]

theorem norm_modulusFactor_le_pow (a : Fin r → ℤ) : ‖qf x a‖ ≤ ((x.q : ℝ) ^ r) ^ ∑ i, (a i).natAbs := by
  rw [qf, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_zpow, Complex.norm_natCast, ← pow_mul, ← zpow_natCast]
  refine zpow_le_zpow_right₀ (q_one_lt x).le ?_
  refine (Int.le_natAbs).trans ?_
  rw [Int.natAbs_mul]
  have : ((r : ℤ) - 1 - 2 * (i.val : ℤ)).natAbs ≤ r := by omega
  exact_mod_cast Nat.mul_le_mul_right _ this

theorem P_cpow_le (a : Fin r → ℤ) {z : ℂ} {σ₀ σ₁ : ℝ} (h0 : 0 ≤ σ₀) (h1 : z.re ≤ -σ₀) (h2 : -σ₁ ≤ z.re)
    (M : ℕ) (hM : ∀ i, a i ≤ (M : ℤ)) :
    ‖(P x a : ℂ) ^ z‖ ≤ (x.q : ℝ) ^ (σ₁ * (2 * r * M)) * ((x.q : ℝ) ^ (-σ₀)) ^ ∑ i, (a i).natAbs := by
  have hq := q_one_lt x
  have hq0 : (0 : ℝ) < x.q := zero_lt_one.trans hq
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (P_pos a), ← Real.rpow_natCast _ (∑ i, (a i).natAbs),
    ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
  unfold P
  rw [← Real.rpow_intCast, ← Real.rpow_mul hq0.le]
  refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
  have hi : ∀ i, (a i : ℝ) + ((a i).natAbs : ℝ) ≤ 2 * (M : ℝ) := fun i => by
    have := hM i
    have e : a i + ((a i).natAbs : ℤ) ≤ 2 * (M : ℤ) := by omega
    have e' : ((a i + ((a i).natAbs : ℤ) : ℤ) : ℝ) ≤ ((2 * (M : ℤ) : ℤ) : ℝ) := Int.cast_le.2 e
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using e'
  have hs : (∑ i, (a i : ℝ)) + ∑ i, ((a i).natAbs : ℝ) ≤ 2 * r * M := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    simp; ring
  push_cast
  have hN : 0 ≤ ∑ i, ((a i).natAbs : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hrM : (0:ℝ) ≤ 2 * r * M := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ -z.re by linarith),
    mul_le_mul_of_nonneg_right (show -z.re ≤ σ₁ by linarith) hrM,
    mul_le_mul_of_nonneg_right (show σ₀ ≤ -z.re by linarith) hN]

end ArtinGaloisProofs.IntegralExchange
