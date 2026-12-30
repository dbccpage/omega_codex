import Gln.Functoriality.SmallRank.TraceFormula.EulerPoincarePairs.EllipticOrbitalIntegrals
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex Topology
open SimpleTraceFormula (cv adj)
noncomputable section
namespace QuaternionJacquetLanglands
namespace AbelTransform

def IwasawaIntegrationWithConstant (μ : Measure RealGL2) (c : ℝ) : Prop := ∀ (k : ℤ) (f ψ : RealGL2 → ℂ), Even k → HasWeightType₂ k k f → Continuous ψ →
  (∀ x g, ψ (nx x * g) = ψ g) → Wt (MonoidHom.id _) k ψ →
  ∫ g, f g * ψ g ∂μ = c * ∫ s : ℝ, ∫ r : ℝ, AbelTransform₂ f s r * Real.exp (-r) * ψ (dg s r)

theorem mul_formula [SimpleTraceFormula.LG RealGL2] {μ : Measure RealGL2} [μ.IsHaarMeasure] {c : ℝ} (hI : IwasawaIntegrationWithConstant μ c) {k : ℤ} (hk : Even k)
    {f f' : RealGL2 → ℂ} (hf : HasWeightType₂ k k f) (hf' : HasWeightType₂ k k f') (s r : ℝ) :
    AbelTransform₂ (cv μ f f') s r = c * ∫ s' : ℝ, ∫ r' : ℝ, AbelTransform₂ f s' r' * AbelTransform₂ f' (s - s') (r - r') := by
  rw [abelTransform_convolution μ hf.cc hf'.cc, hI k f _ hk hf (psi_cont hf'.cc _) (fun x g => psi_inv s r x g) (psi_wt hf' _)]
  have e : ∀ s' r' : ℝ, AbelTransform₂ f s' r' * Real.exp (-r') * psi f' (dg s r) (dg s' r')
      = Real.exp (-r) * (AbelTransform₂ f s' r' * AbelTransform₂ f' (s - s') (r - r')) := by
    intro s' r'
    rw [psi_diagonal_eq_abelTransform]
    have h : Real.exp (-r') * Real.exp (-(r - r')) = Real.exp (-r) := by rw [← Real.exp_add]; ring_nf
    rw [← h]; push_cast; ring
  simp_rw [e, integral_const_mul]
  have h1 : (Real.exp r : ℂ) * Real.exp (-r) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  linear_combination (c * ∫ s' : ℝ, ∫ r' : ℝ, AbelTransform₂ f s' r' * AbelTransform₂ f' (s - s') (r - r')) * h1

theorem slice_cc {F : ℝ × ℝ → ℂ} (h : IsContinuousCompactSupport₈ F) (s : ℝ) : IsContinuousCompactSupport₈ fun r => F (s, r) := by
  refine ⟨h.1.comp (by fun_prop), HasCompactSupport.intro (h.2.image continuous_snd) fun r hr => ?_⟩
  exact image_eq_zero_of_notMem_tsupport fun hs => hr ⟨(s, r), hs, rfl⟩

theorem wt_int {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
    {φ : X → ℂ} (h : IsContinuousCompactSupport₈ φ) {w : X → ℂ} (hw : Continuous w) : Integrable (fun r => w r * φ r) ν :=
  (hw.mul h.1).integrable_of_hasCompactSupport h.2.mul_left

theorem cosh_int {A : ℝ → ℂ} (hA : IsContinuousCompactSupport₈ A) (he : ∀ r, A (-r) = A r) :
    ∫ r : ℝ, (Real.cosh r : ℂ) * A r = ∫ r : ℝ, A r * Real.exp (-r) := by
  have i1 : Integrable (fun r : ℝ => A r * (Real.exp (-r) : ℂ)) := by
    simpa [mul_comm] using wt_int (ν := volume) hA (w := fun r : ℝ => (Real.exp (-r) : ℂ)) (by fun_prop)
  have i2 : Integrable (fun r : ℝ => A r * (Real.exp r : ℂ)) := by
    simpa [mul_comm] using wt_int (ν := volume) hA (w := fun r : ℝ => (Real.exp r : ℂ)) (by fun_prop)
  have e2 : ∫ r : ℝ, A r * (Real.exp r : ℂ) = ∫ r : ℝ, A r * Real.exp (-r) := by
    rw [← integral_neg_eq_self (fun r : ℝ => A r * (Real.exp r : ℂ))]
    simp only [he]
  have e1 : ∀ r : ℝ, (Real.cosh r : ℂ) * A r = (1 / 2) * (A r * Real.exp r + A r * Real.exp (-r)) := by
    intro r; rw [Real.cosh_eq]; push_cast; ring
  simp_rw [e1]
  rw [integral_const_mul, integral_add i2 i1, e2]; ring

def tri (x : ℝ) : ℝ := max 0 (1 - |x|)

theorem tri_cont : Continuous tri := by unfold tri; fun_prop

theorem tri_zero {x : ℝ} (h : x ∉ Set.Icc (-1 : ℝ) 1) : tri x = 0 := by
  have : 1 < |x| := by
    by_contra h1
    exact h (abs_le.mp (not_lt.mp h1))
  exact max_eq_left (by linarith)

theorem tri_pos : 0 < ∫ x, tri x :=
  tri_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.intro isCompact_Icc fun _ h => tri_zero h) (fun _ => le_max_left _ _)
    (x := 0) (by simp [tri])

def G0 (p : ℝ × ℝ) : ℂ := ((tri p.1 * tri (p.2 - 2) : ℝ) : ℂ)

theorem G0_cc : IsContinuousCompactSupport₈ G0 := by
  refine ⟨?_, HasCompactSupport.intro ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (1 : ℝ)) (b := 3))) ?_⟩
  · have := tri_cont
    unfold G0; fun_prop
  · rintro ⟨s, t⟩ h
    by_cases hs : s ∈ Set.Icc (-1 : ℝ) 1
    · have ht : t - 2 ∉ Set.Icc (-1 : ℝ) 1 := fun h1 =>
        h ⟨hs, ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
      simp [G0, tri_zero ht]
    · simp [G0, tri_zero hs]

theorem G0_mass : ∫ s, tl G0 s 0 = (((∫ x, tri x) * ∫ x, tri x : ℝ) : ℂ) := by
  have h1 : ∫ t in Set.Ioi (0 : ℝ), tri (t - 2) = ∫ x, tri x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub_right_eq_self tri 2]
    intro t ht
    exact tri_zero fun h => ht (by have := h.1; simp only [Set.mem_Ioi]; linarith)
  have h2 : ∀ s, tl G0 s 0 = ((tri s * ∫ x, tri x : ℝ) : ℂ) := by
    intro s
    show ∫ t in Set.Ioi (0 : ℝ), ((tri s * tri (t - 2) : ℝ) : ℂ) = _
    rw [integral_complex_ofReal, integral_const_mul, h1]
  simp_rw [h2]
  rw [integral_complex_ofReal, integral_mul_const]

theorem c_eq [SimpleTraceFormula.LG RealGL2] {μ : Measure RealGL2} {κ c : ℝ} (hP : Pol μ κ) (hI : IwasawaIntegrationWithConstant μ c)
    (hT : ∀ G, IsContinuousCompactSupport₈ G → ∀ b, HasWeightType₂ (kw b) (kw b) (fG G b))
    (hC : ∀ (f : RealGL2 → ℂ) (k : ℤ), HasWeightType₂ k k f → IsContinuousCompactSupport₈ fun x : ℝ × ℝ => AbelTransform₂ f x.1 x.2) (hE : AbelTransformEquality) :
    (c : ℂ) = κ / (2 * Real.pi) := by
  have ty := hT G0 G0_cc false
  have h0 := hI (kw false) (fG G0 false) (fun _ => 1) (by simp [kw]) ty continuous_const (fun _ _ => rfl)
    (fun g θ => by simp [kw])
  have e1 : fG G0 false = fun g => if 0 < g.val.det then G0 (ls g, uu g) else 0 := by
    funext g; simp [fG]
  have e2 : ∀ s, ∫ r : ℝ, AbelTransform₂ (fG G0 false) s r * Real.exp (-r) * (1 : ℂ) = 2 * Real.pi * tl G0 s 0 := by
    intro s
    simp only [mul_one]
    rw [← cosh_int (A := fun r => AbelTransform₂ (fG G0 false) s r) (slice_cc (hC _ _ ty) s) (fun r => Ab_neg ty s r)]
    exact (hE G0 G0_cc).2.2 s
  simp only [mul_one] at h0
  simp only [mul_one] at e2
  simp_rw [e2] at h0
  rw [integral_const_mul] at h0
  have e3 := hP G0 G0_cc
  rw [← e1] at e3
  rw [e3] at h0
  have e4 : ∫ s : ℝ, ∫ u in Set.Ioi (0 : ℝ), G0 (s, u) = ∫ s, tl G0 s 0 := rfl
  rw [e4] at h0
  have hne : (∫ s, tl G0 s 0) ≠ 0 := by
    rw [G0_mass]
    exact_mod_cast (mul_pos tri_pos tri_pos).ne'
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [eq_div_iff hpi]
  apply mul_right_cancel₀ hne
  linear_combination -h0

theorem conv_int {F H : ℝ × ℝ → ℂ} (hF : Integrable F) (hH : Integrable H) :
    ∫ p, ∫ t, F t * H (p - t) = (∫ p, F p) * ∫ p, H p := by
  have := integral_convolution (ContinuousLinearMap.mul ℂ ℂ) hF hH
  simpa [convolution] using this

theorem mass_int {k : ℤ} {f : RealGL2 → ℂ} (hf : HasWeightType₂ k k f) (hC : IsContinuousCompactSupport₈ fun x : ℝ × ℝ => AbelTransform₂ f x.1 x.2) :
    ∫ s, mass f s = ∫ p : ℝ × ℝ, (Real.exp (-p.2) : ℂ) * AbelTransform₂ f p.1 p.2 := by
  have e : ∀ s, mass f s = ∫ r : ℝ, (Real.exp (-r) : ℂ) * AbelTransform₂ f s r := by
    intro s
    unfold mass
    rw [cosh_int (A := fun r => AbelTransform₂ f s r) (slice_cc hC s) (fun r => Ab_neg hf s r)]
    simp only [mul_comm]
  simp_rw [e]
  rw [Measure.volume_eq_prod, integral_prod _ (wt_int hC (w := fun p : ℝ × ℝ => (Real.exp (-p.2) : ℂ)) (by fun_prop))]

theorem swap_conv (A B : ℝ → ℝ → ℂ) (s r : ℝ) :
    ∫ s' : ℝ, ∫ r' : ℝ, A s' r' * B (s - s') (r - r') = ∫ s' : ℝ, ∫ r' : ℝ, B s' r' * A (s - s') (r - r') := by
  rw [← integral_sub_left_eq_self (fun s' => ∫ r' : ℝ, B s' r' * A (s - s') (r - r')) volume s]
  refine integral_congr_ae (Eventually.of_forall fun s' => ?_)
  show _ = ∫ r' : ℝ, B (s - s') r' * A (s - (s - s')) (r - r')
  rw [← integral_sub_left_eq_self (fun r' => B (s - s') r' * A (s - (s - s')) (r - r')) volume r]
  refine integral_congr_ae (Eventually.of_forall fun r' => ?_)
  simp [mul_comm]

theorem conv_plane {A B : ℝ × ℝ → ℂ} (hA : IsContinuousCompactSupport₈ A) (hB : IsContinuousCompactSupport₈ B) (p : ℝ × ℝ) :
    ∫ s' : ℝ, ∫ r' : ℝ, A (s', r') * B (p.1 - s', p.2 - r') = ∫ t : ℝ × ℝ, A t * B (p - t) := by
  rw [Measure.volume_eq_prod, integral_prod]
  · rfl
  · exact (hA.1.mul (hB.1.comp (by fun_prop))).integrable_of_hasCompactSupport hA.2.mul_right

theorem mass_mul {A B C : ℝ × ℝ → ℂ} (hA : IsContinuousCompactSupport₈ A) (hB : IsContinuousCompactSupport₈ B) {c : ℂ}
    (h : ∀ p : ℝ × ℝ, C p = c * ∫ s' : ℝ, ∫ r' : ℝ, A (s', r') * B (p.1 - s', p.2 - r')) :
    ∫ p : ℝ × ℝ, (Real.exp (-p.2) : ℂ) * C p =
      c * (∫ p : ℝ × ℝ, (Real.exp (-p.2) : ℂ) * A p) * ∫ p : ℝ × ℝ, (Real.exp (-p.2) : ℂ) * B p := by
  have e : ∀ p : ℝ × ℝ, (Real.exp (-p.2) : ℂ) * C p = c * ∫ t : ℝ × ℝ, ((Real.exp (-t.2) : ℂ) * A t) *
      ((Real.exp (-(p - t).2) : ℂ) * B (p - t)) := by
    intro p
    rw [h, conv_plane hA hB, mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have : Real.exp (-p.2) = Real.exp (-t.2) * Real.exp (-(p - t).2) := by
      rw [← Real.exp_add]; congr 1; simp only [Prod.snd_sub]; ring
    simp only [this]; push_cast; ring
  simp_rw [e]
  rw [integral_const_mul, conv_int (F := fun t : ℝ × ℝ => (Real.exp (-t.2) : ℂ) * A t)
    (H := fun t : ℝ × ℝ => (Real.exp (-t.2) : ℂ) * B t) (wt_int hA (by fun_prop)) (wt_int hB (by fun_prop))]
  ring

end AbelTransform

open AbelTransform in
theorem abelMultiplicativity_of_abelInjectivity (hS : RealGL2BasicProperties) (hI : IwasawaIntegration) (hE : AbelTransformEquality) (hJ : AbelInjectivity) : AbelMultiplicativity := by
  obtain ⟨hL, -, -, hfG, -, -, -, -, hAb, hcv⟩ := hS
  intro μ hμ κ hκ b f f' hf hf'
  obtain ⟨c, -, hc⟩ := hI μ hμ
  have hc' : IwasawaIntegrationWithConstant μ c := hc
  have hC : ∀ (f : RealGL2 → ℂ) (k : ℤ), HasWeightType₂ k k f → IsContinuousCompactSupport₈ fun x : ℝ × ℝ => AbelTransform₂ f x.1 x.2 :=
    fun f k h => (hAb f k k h).2
  have ce := c_eq hκ hc' hfG hC hE
  have ev : Even (kw b) := by cases b <;> simp [kw]
  have t1 := hcv μ hμ f f' _ _ _ hf hf'
  have t2 := hcv μ hμ f' f _ _ _ hf' hf
  have mf := fun (s r : ℝ) => mul_formula hc' ev hf hf' s r
  rw [ce] at mf
  refine ⟨hJ.1 b _ _ t1 t2 ?_, mf, ?_⟩
  · funext s r
    rw [mul_formula hc' ev hf hf', mul_formula hc' ev hf' hf, swap_conv]
  · rw [mass_int t1 (hC _ _ t1), mass_int hf (hC _ _ hf), mass_int hf' (hC _ _ hf')]
    exact mass_mul (C := fun p => AbelTransform₂ (cv μ f f') p.1 p.2) (A := fun p => AbelTransform₂ f p.1 p.2)
      (B := fun p => AbelTransform₂ f' p.1 p.2) (hC _ _ hf) (hC _ _ hf') fun p => mf p.1 p.2

theorem pairConvolutionClosed_of_abelInjectivity (hS : RealGL2BasicProperties) (hP : PolarIntegration) (hI : IwasawaIntegration) (hE : AbelTransformEquality) (hJ : AbelInjectivity) : PairConvolutionClosed := by
  have hM := abelMultiplicativity_of_abelInjectivity hS hI hE hJ
  obtain ⟨hL, -, -, hfG, -, -, -, -, -, hcv⟩ := hS
  intro μ hμ f f' hf hf'
  obtain ⟨G, hG, e⟩ := hf
  obtain ⟨G', hG', e'⟩ := hf'
  obtain ⟨κ, -, hκ⟩ := hP μ hμ
  have ty : ∀ b, HasWeightType₂ (kw b) (kw b) (f b) := fun b => by rw [e]; exact hfG G hG b
  have ty' : ∀ b, HasWeightType₂ (kw b) (kw b) (f' b) := fun b => by rw [e']; exact hfG G' hG' b
  have hA : AbelTransform₂ (f true) = AbelTransform₂ (f false) := by
    rw [e, e]; funext s r; exact (hE G hG).1 s r
  have hA' : AbelTransform₂ (f' true) = AbelTransform₂ (f' false) := by
    rw [e', e']; funext s r; exact (hE G' hG').1 s r
  refine hJ.2 (fun b => cv μ (f b) (f' b)) (fun b => hcv μ hμ _ _ _ _ _ (ty b) (ty' b)) ?_
  funext s r
  rw [(hM μ hμ κ hκ true _ _ (ty true) (ty' true)).2.1 s r,
    (hM μ hμ κ hκ false _ _ (ty false) (ty' false)).2.1 s r, hA, hA']

end QuaternionJacquetLanglands
