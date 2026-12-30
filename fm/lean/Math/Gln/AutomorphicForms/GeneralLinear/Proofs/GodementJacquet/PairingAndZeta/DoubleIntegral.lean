import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PairingAndZeta.SecondBlockBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PairingZetaIntegralFubini
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
  {i l : ℕ}

def BandMatrixIntegrand (ι : K →ₙ+* Ad k) (y : ℝ) (e : G k i → ℂ) (Θ : G k (i + l) → ℂ) (D : Mx l K → ℂ) (s : ℂ) (d : G k l) (a : G k i)
    (x : Mx l K) : ℂ :=
  ex0 (fun u => dnI y e Θ (d * emb ι u) a) x * (D x * exp ((s + i / 2 - (l + 1) / 2) * Real.log ‖(of x).det‖))

theorem lhs (hb : BlockMatrixIdentities (Ad k) i l) (μ : Measure K) (ι : K →ₙ+* Ad k) (j₂ : GL (Fin l) K →* G k (i + l))
    (hj : ∀ d, j₂ d = bl 1 (emb ι d)) (w y : ℝ) (e : G k i → ℂ) (Θ : G k (i + l) → ℂ) (D : Mx l K → ℂ) (s : ℂ) (d : G k l) :
    dn w y e (LocalGodementJacquetZeta μ j₂ D Θ (s + i / 2)) d = (∫ a, ∫ x, BandMatrixIntegrand ι y e Θ D s d a x ∂muM μ l l ∂mb k i w) * exp (i / 2 * lnd d) := by
  unfold dn
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [dnI, LocalGodementJacquetZeta]
  rw [← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [BandMatrixIntegrand, ex0, dnI]
  split_ifs with h
  · rw [hj, ← hb.mul.2, mul_one]; ring
  · simp

theorem rhs (hl : IdeleLogNormProperties k) (ι : K →ₙ+* Ad k) (hGl : ∀ x : GL (Fin l) K, lnd (emb ι x : G k l) = Real.log ‖x.val.det‖)
    (μ : Measure K) (w y : ℝ) (e : G k i → ℂ) (Θ : G k (i + l) → ℂ) (D : Mx l K → ℂ) (s : ℂ) (d : G k l) :
    LocalGodementJacquetZeta μ (emb ι) D (dn w y e Θ) s d = (∫ x, ∫ a, BandMatrixIntegrand ι y e Θ D s d a x ∂mb k i w ∂muM μ l l) * exp (i / 2 * lnd d) := by
  unfold LocalGodementJacquetZeta
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [BandMatrixIntegrand, ex0]
  by_cases h : IsUnit (of x)
  · simp only [dif_pos h]
    unfold dn
    rw [integral_mul_const, logNormDet_mul_eq_add₃ hl, hGl, IsUnit.unit_spec h]
    have key : exp ((i : ℂ) / 2 * ((lnd d + Real.log ‖(of x).det‖ : ℝ) : ℂ)) *
        exp ((s - ((l : ℂ) + 1) / 2) * (Real.log ‖(of x).det‖ : ℂ)) =
        exp ((i : ℂ) / 2 * (lnd d : ℂ)) * exp ((s + (i : ℂ) / 2 - ((l : ℂ) + 1) / 2) * (Real.log ‖(of x).det‖ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (∫ a, dnI y e Θ (d * emb ι h.unit) a ∂mb k i w) * D x * key
  · simp [dif_neg h]

theorem sz_ge {n : ℕ} (u : GL (Fin n) K) : 1 ≤ sz u ∧ HasEntriesBoundedBy (sz u) u := by
  have h0 : ∀ a b, 0 ≤ ‖u.val a b‖ + ‖u.inv a b‖ := fun a b => by positivity
  have hs : ∀ a b, ‖u.val a b‖ + ‖u.inv a b‖ ≤ ∑ a, ∑ b, (‖u.val a b‖ + ‖u.inv a b‖) := fun a b =>
    (Finset.single_le_sum (f := fun b => ‖u.val a b‖ + ‖u.inv a b‖) (fun b _ => h0 a b) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (‖u.val a b‖ + ‖u.inv a b‖))
        (fun a _ => Finset.sum_nonneg fun b _ => h0 a b) (Finset.mem_univ a))
  have hS : 0 ≤ ∑ a, ∑ b, (‖u.val a b‖ + ‖u.inv a b‖) := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => h0 a b
  refine ⟨by unfold sz; linarith, fun a b => ⟨?_, ?_⟩⟩
  · have := hs a b; have := norm_nonneg (u.inv a b); unfold sz; linarith
  · have := hs a b; have := norm_nonneg (u.val a b); unfold sz; linarith

variable {ι : K →ₙ+* Ad k} {w y : ℝ} {r : ℕ} {e : G k i → ℂ} {Θ : G k (i + l) → ℂ} {D : Mx l K → ℂ} {s : ℂ}

theorem pb (hh2 : AdelicHeightRules k l) {Cb : ℝ} (hCb0 : 0 ≤ Cb) (hCb : ∀ d a, lnd a ∈ Set.Icc 0 w → ‖dnI y e Θ d a‖ ≤ Cb * hh d ^ r)
    {Ch : ℝ} {c' : ℕ} (hCh : ∀ x (D : ℝ), 1 ≤ D → HasEntriesBoundedBy D x → hh (emb ι x : G k l) ≤ Ch * D ^ c') (d : G k l) (a : G k i)
    (ha : lnd a ∈ Set.Icc 0 w) (x : Mx l K) :
    ‖BandMatrixIntegrand ι y e Θ D s d a x‖ ≤ Cb * hh d ^ r * |Ch| ^ r * ‖ex0 (fun u => ((sz u : ℝ) : ℂ) ^ (c' * r)) x * D x *
      ((Real.exp ((s + i / 2 - (l + 1) / 2).re * Real.log ‖(of x).det‖) : ℝ) : ℂ)‖ := by
  unfold BandMatrixIntegrand
  by_cases h : IsUnit (of x)
  · simp only [ex0, dif_pos h]
    obtain ⟨hs1, hbn⟩ := sz_ge h.unit
    have hE : ‖exp ((s + i / 2 - (l + 1) / 2) * (Real.log ‖(of x).det‖ : ℂ))‖ =
        Real.exp ((s + i / 2 - (l + 1) / 2).re * Real.log ‖(of x).det‖) := by
      rw [Complex.norm_exp, Complex.re_mul_ofReal]
    have hg : ‖((sz h.unit : ℝ) : ℂ) ^ (c' * r) * D x * ((Real.exp ((s + i / 2 - (l + 1) / 2).re * Real.log ‖(of x).det‖) : ℝ) : ℂ)‖ =
        sz h.unit ^ (c' * r) * ‖D x‖ * Real.exp ((s + i / 2 - (l + 1) / 2).re * Real.log ‖(of x).det‖) := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : hh (emb ι h.unit : G k l) ≤ |Ch| * sz h.unit ^ c' :=
      (hCh _ _ hs1 hbn).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _))
    have h2 : hh (d * emb ι h.unit) ^ r ≤ hh d ^ r * |Ch| ^ r * sz h.unit ^ (c' * r) := by
      rw [pow_mul, ← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (le_trans zero_le_one (hh2.one _).1) (((hh2.one d).2.2.2 _).trans ?_) r
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (le_trans zero_le_one (hh2.one d).1)
    rw [norm_mul, norm_mul, hE, hg]
    have hx : 0 ≤ ‖D x‖ * Real.exp ((s + i / 2 - (l + 1) / 2).re * Real.log ‖(of x).det‖) := by positivity
    calc ‖dnI y e Θ (d * emb ι h.unit) a‖ * (‖D x‖ * Real.exp ((s + i / 2 - (l + 1) / 2).re * Real.log ‖(of x).det‖))
        ≤ Cb * hh (d * emb ι h.unit) ^ r * (‖D x‖ * Real.exp ((s + i / 2 - (l + 1) / 2).re * Real.log ‖(of x).det‖)) :=
          mul_le_mul_of_nonneg_right (hCb _ a ha) hx
      _ ≤ Cb * (hh d ^ r * |Ch| ^ r * sz h.unit ^ (c' * r)) *
          (‖D x‖ * Real.exp ((s + i / 2 - (l + 1) / 2).re * Real.log ‖(of x).det‖)) := by gcongr
      _ = _ := by ring
  · simp [ex0, h]

theorem integ (hl : IdeleLogNormProperties k) (hh2 : AdelicHeightRules k l) (μ : Measure K) [SigmaFinite (muM μ l l)] [IsFiniteMeasure (mb k i w)]
    {Cb : ℝ} (hCb0 : 0 ≤ Cb) (hCb : ∀ d a, lnd a ∈ Set.Icc 0 w → ‖dnI y e Θ d a‖ ≤ Cb * hh d ^ r)
    {Ch : ℝ} {c' : ℕ} (hCh : ∀ x (D : ℝ), 1 ≤ D → HasEntriesBoundedBy D x → hh (emb ι x : G k l) ≤ Ch * D ^ c')
    (hec : Continuous e) (hΘc : Continuous Θ) (hDc : Continuous D) (hemb : Continuous (emb ι : GL (Fin l) K →* G k l))
    (hint : Integrable (fun x => ex0 (fun u => ((sz u : ℝ) : ℂ) ^ (c' * r)) x * D x *
      ((Real.exp ((s + i / 2 - (l + 1) / 2).re * Real.log ‖(of x).det‖) : ℝ) : ℂ)) (muM μ l l)) (d : G k l) :
    Integrable (Function.uncurry (BandMatrixIntegrand ι y e Θ D s d)) ((mb k i w).prod (muM μ l l)) := by
  have hm : Measurable (Function.uncurry (BandMatrixIntegrand ι y e Θ D s d)) := by
    have he2 : Continuous (fun u : GL (Fin l) K => d * emb ι u) := (continuous_const_mul d).comp hemb
    have hq : Continuous (fun q : G k i × GL (Fin l) K => ((d * emb ι q.2 : G k l), q.1)) :=
      (he2.comp continuous_snd).prodMk continuous_fst
    have h0 := blockPairingIntegrand_continuous (l := l) hl y hec hΘc
    have h3 := h0.comp hq
    have h1 := measurable_extendByZero_param (X := G k i) _ h3
    have h2 : Measurable fun x : Mx l K => D x * exp ((s + i / 2 - (l + 1) / 2) * (Real.log ‖(of x).det‖ : ℂ)) :=
      hDc.measurable.mul (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
        (Real.measurable_log.comp ZetaIntegrability.cont_det.norm.measurable))))
    have h4 := h1.mul (h2.comp measurable_snd)
    exact h4
  refine Integrable.mono' ((integrable_const (Cb * hh d ^ r * |Ch| ^ r)).mul_prod hint.norm) hm.aestronglyMeasurable ?_
  have hae : ∀ᵐ a ∂mb k i w, lnd a ∈ Set.Ico 0 w := by
    unfold mb; exact ae_restrict_mem (measurableSet_preimage_logNormDet hl _ measurableSet_Ico)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae] with p hp
  exact pb hh2 hCb0 hCb hCh d p.1 (Set.Ico_subset_Icc_self hp) p.2

end

end GeneralLinearForms.GodementJacquet.PairingZetaIntegralFubini
