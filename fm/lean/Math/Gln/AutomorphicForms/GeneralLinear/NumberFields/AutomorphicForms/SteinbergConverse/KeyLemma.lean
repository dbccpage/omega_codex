import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.OperatorOnSeriesKey

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top
open scoped Matrix.Norms.Operator
namespace Key
open Base

lemma arith (Cp Co Cs Cb : ℝ) (hp : 0 ≤ Cp) (a z : ℝ≥0∞) (ha : a ≠ ⊤) (hz : z ≠ ⊤) : ∃ K ≥ (0 : ℝ), ∀ (w : ℂ) (B H e Q : ℝ) (N S V : ℝ≥0∞), 0 ≤ B → 1 ≤ H → 0 ≤ Q →
    ‖w‖ₑ ^ 2 ≤ .ofReal (Cp * B * H * Real.exp e) * N ^ 2 → N ≤ a * (.ofReal (Co * Q) * (z * S)) → S ^ 2 ≤ .ofReal Cs * V → .ofReal B * V ≤ .ofReal Cb →
    ‖w‖ ≤ K * H * Real.exp (e / 2) * Q := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, .ofReal Cp * (a * .ofReal Co * z) ^ 2 * .ofReal Cs * .ofReal Cb = (K : ℝ≥0∞) :=
    ⟨_, (ENNReal.coe_toNNReal (by finiteness)).symm⟩
  refine ⟨√K, Real.sqrt_nonneg _, fun w B H e Q N S V hB hH hQ h1 h2 h3 h4 => ?_⟩
  have h0 : 0 ≤ H := by linarith
  have : ‖w‖ₑ ^ 2 ≤ K * .ofReal (H * Real.exp e * Q ^ 2) :=
    calc _ ≤ .ofReal (Cp * B * H * Real.exp e) * (a * (.ofReal (Co * Q) * (z * S))) ^ 2 := h1.trans (by gcongr)
      _ = .ofReal Cp * (a * .ofReal Co * z) ^ 2 * (.ofReal B * S ^ 2) * .ofReal (H * Real.exp e * Q ^ 2) := by
        rw [mul_assoc (Cp * B), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hp, ENNReal.ofReal_mul' hQ,
          ENNReal.ofReal_mul' (sq_nonneg Q), ENNReal.ofReal_pow hQ]; ring
      _ ≤ .ofReal Cp * (a * .ofReal Co * z) ^ 2 * (.ofReal Cs * .ofReal Cb) * .ofReal (H * Real.exp e * Q ^ 2) := by
        gcongr _ * ?_ * _
        calc _ ≤ .ofReal B * (.ofReal Cs * V) := by gcongr
          _ ≤ _ := by rw [mul_left_comm]; gcongr
      _ = _ := by rw [← hK]; ring
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (this.trans ?_)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt K.coe_nonneg, ← Real.exp_nat_mul, show ((2 : ℕ) * (e / 2) : ℝ) = e by push_cast; ring, mul_assoc, mul_assoc, mul_assoc]
  gcongr
  nlinarith

lemma exists_eta : ∃ η : ℝ → ℂ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ ∀ s, |s| ≤ 1 → η s = 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨fun s => f s, ofRealCLM.contDiff.comp f.contDiff, f.hasCompactSupport.comp_left ofReal_zero,
    fun s h => by simp only []; rw [f.one_of_mem_closedBall (by simpa using h), ofReal_one]⟩
end Key
open Base Key

theorem s_key (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (base : St_base k) (same : St_same k) (op : St_op k) (bump : St_bump k) (point : St_point k)
    (line : St_line k) (hs : St_ser k) (hc : ConvolutionProperties k) (hh : St_ht k) (braid : St_braid k) : St_key k := by
  intro n hn
  obtain ⟨s, hP⟩ := point n hn
  refine ⟨s, fun m h ev m4 => ?_⟩
  obtain ⟨ε₀, p0, Cp, pp, hP⟩ := hP m h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds p0)] with ε (hε : ε ≤ ε₀) D X hyp c hc0 σ
  obtain ⟨η, η1, η2, η3⟩ := exists_eta
  obtain ⟨Ω, hB⟩ := base n m h D ε X
  obtain ⟨ct, C, hS⟩ := same n m h D ε X
  obtain ⟨Co, hO⟩ := op n hn m h D ε X.κ η c (σ + (m + 3) / 2) ev m4 hyp X.kern η1 η2 hc0
  have oΩ : IsCompact Ω := (hB 1 one_ne_zero norm_one.le).1.2.2.1
  obtain ⟨Cb, hb⟩ := bump n m D X.M ε X.β Ω X.loc.lev.1 X.beta oΩ
  obtain ⟨Cs, hΘ⟩ := hs.bound m Ω
  obtain ⟨a, ha⟩ := hc.act m X.μ
  have zf : ∫⁻ x, ‖X.ζ x‖ₑ ∂.haar ≠ ⊤ := (int_of X.zeta.1 X.zeta.2.1).2.ne
  obtain ⟨K, K0, hK⟩ := arith Cp Co (Cs * 1 ^ 2) Cb pp.le a _ ENNReal.coe_ne_top zf
  have C0 : 0 < C := by nlinarith [(hS 0).1, norm_nonneg (ct 0)]
  refine ⟨Cp + Real.exp ε * C + C * K, by positivity, fun g t τ r g0 r1 th τ1 hτ hr => ?_⟩
  have τ0 : τ ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (by omega)] at hτ
    exact (Real.exp_pos _).not_ge hτ
  obtain ⟨d, f1, fK, fR, fU, fO⟩ := hB τ τ0 τ1
  obtain ⟨b, B, b1, b2, b3, b4, b5, b6⟩ := hb τ τ0 τ1
  obtain ⟨S1, S2⟩ := (hS t).2 τ τ0 τ1 η (-lnd g) η1.continuous η2 η3
  have kn := cpt_near X.kern η1.continuous η2 (-lnd g)
  obtain ⟨⟨Ω', dA⟩, eA⟩ := ser_T hs hc X kn d (X.Λ t)
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := vec hs hc (fun v => braid v m ev m4) X.zeta d fR fU fO
  have nΘ := (hΘ 0 _ 1 d f1).2.trans (mul_le_mul_right (measure_mono (t := Ω ∩ {x | gv D.u x ∈ Steinberg.K0 D.u m τ}) fun x e => ⟨e.1, fK x e.1 e.2⟩) _)
  have fin : Arcs.n2 (ser 0 m (X.f τ)) ≠ ⊤ := fun e => by
    rw [e, ENNReal.top_pow two_ne_zero] at nΘ
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono Set.inter_subset_left).trans_lt oΩ.measure_lt_top)).not_ge nΘ
  have O := hO (-lnd g) (by linarith) τ t _ τ1 (by convert hτ using 2; ring) x1 (x2.trans_lt (ENNReal.mul_lt_top zf.lt_top fin.lt_top)) x3 x4 x5 x6
  obtain ⟨L1, L2⟩ := X.loc.lay t τ _ x4
  rw [L1] at O
  have a2 : Arcs.Aut (opS D.S _ _) := automorphic_convolution hc (aut_act hc x1 (X.Λ t)) kn.1 (cont_off D.S).fun_inv
  obtain ⟨a3, n3⟩ := (ha _ a2.1).2.2 a2
  have fx := X.loc.lev.2 τ (opS D.S (near η (-lnd g) X.κ) _) (rightCondition_of_isRightEquivariant D (fun v hv x c e => e.cv _ _ fun y =>
    (comm_off D.S subset_rfl (on_jFin D.S hv x) y).symm.inv_left) L2)
  have l1 : (1 : ℝ) ≤ D.ℓ := by exact_mod_cast le_trans (by norm_num) D.big.1
  have l2 : (1 : ℝ) ≤ (D.ℓ : ℝ) ^ (Module.finrank ℚ k * t / m : ℝ) := Real.one_le_rpow l1 (by positivity)
  have P := hP D.u τ b _ B r g b1 b2 b3 (fun x e => ⟨⟨(b4 x e).1.1.trans hε, (b4 x e).1.2⟩, (b4 x e).2⟩) a3 r1 (lt_of_le_of_lt (by
    gcongr
    exact le_trans (by nlinarith [mul_pos (Real.exp_pos ε) C0, mul_nonneg C0.le K0]) (le_mul_of_one_le_right (by positivity) l2)) hr) th
  rw [(b6 _ a3.1 fx).trans eA, line n m h D.u τ _ r Ω' _ 0 n.zero_le dA (support_centralIntegral hh (by omega) X.zeta S1) r1 (lt_of_le_of_lt (by
    rw [max_eq_left (by positivity), ← mul_assoc]
    gcongr
    nlinarith [mul_nonneg C0.le K0]) hr) g th, ser_same h X.zeta (by nlinarith [X.small.1, X.small.2]) g S2] at P
  have H1 : 1 ≤ Grand.Cusp.height g ^ s := one_le_pow₀ (le_max_left _ _)
  have W := hK _ _ _ _ _ _ _ _ ((norm_nonneg _).trans (b2 1)) H1 (by positivity) P (n3.trans (mul_le_mul_right (O.trans (mul_le_mul_right x2 _)) _)) nΘ b5
  rw [norm_mul] at W
  rw [ConverseChoices.V, ConverseSeries, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have e1 : Real.exp (-2 * lnd g) = Real.exp ((n / 2 - (m + 1) : ℝ) * lnd g) * Real.exp ((m - n - 1 : ℝ) * lnd g / 2) * Real.exp ((1 - m) / 2 * -lnd g) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (σ * lnd g) = Real.exp ((n / 2 - (m + 1) : ℝ) * lnd g) * Real.exp ((m - n - 1 : ℝ) * lnd g / 2) * Real.exp (-(σ + (m + 3) / 2) * -lnd g) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have W2 := (le_mul_of_one_le_left (norm_nonneg _) (hS t).1).trans ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left W C0.le))
  refine (mul_le_mul_of_nonneg_left W2 (Real.exp_pos _).le).trans (le_trans (b := C * K * Grand.Cusp.height g ^ s *
    (Real.exp (-2 * lnd g) * (D.ℓ : ℝ) ^ (-t / 4 : ℝ) + Real.exp (σ * lnd g))) (le_of_eq (by rw [e1, e2]; ring)) ?_)
  gcongr
  nlinarith [mul_pos (Real.exp_pos ε) C0]

end GeneralLinearForms.Steinberg
