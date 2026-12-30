import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalAdmissibility
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.SchurOrthogonality
import Mathlib.Analysis.Fourier.Inversion
import Gln.Functoriality.SmallRank.RealGroups.Symplectic.HarishChandraXi
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Gln.Functoriality.SmallRank.RealGroups.HarishChandraXi.UnipotentIntegralBound
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LatticeSums
import Gln.Functoriality.SmallRank.HarmonicAnalysis.HarishChandraXi.LowerBound
section
open MeasureTheory Filter Topology Complex Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.IntegrableIdempotent
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
structure Ctx (N : Subgroup G) (K : Set G) (a : ℝ → G) (h : G → ℝ) : Prop where
  cpt : IsCompact K
  one : 1 ∈ K
  ac : Continuous a
  a0 : a 0 = 1
  add : ∀ s t, a (s + t) = a s * a t
  hc : Continuous h
  hN : ∀ n ∈ N, ∀ g, h (n * g) = h g
  ha : ∀ s g, h (a s * g) = h g + s
  nor : ∀ s, ∀ n ∈ N, a s * n * (a s)⁻¹ ∈ N
  dec : ∀ x, ∃ p, ∃ k ∈ K, x = p * k ∧ (∀ n ∈ N, p * n * p⁻¹ ∈ N) ∧ ∀ s, (a s)⁻¹ * p * a s * p⁻¹ ∈ N
def IsBoundedInducedFunction (N : Subgroup G) (a : ℝ → G) (t : ℝ) (φ : G → ℂ) : Prop := Measurable φ ∧ (∀ g, ‖φ g‖ ≤ 1) ∧
  (∀ n ∈ N, ∀ g, φ (n * g) = φ g) ∧ ∀ s g, φ (a s * g) = exp (↑(s * t) * I) * φ g
variable {N : Subgroup G} {K : Set G} {a : ℝ → G} {h : G → ℝ} {F f φ : G → ℂ} {t : ℝ}
theorem int_mul (hF : Integrable F μ) (hm : Measurable φ) {C} (hb : ∀ g, ‖φ g‖ ≤ C) :
    Integrable (fun g => F g * φ g) μ := hF.mul_bdd hm.aestronglyMeasurable (.of_forall hb)
theorem fubini_integral_mul_eq_integral_convolution (hf : Integrable f μ) (hF : Integrable F μ) (e : ∀ x, ∫ g, f g * F (g⁻¹ * x) ∂μ = f x)
    (hm : Measurable φ) {C} (hb : ∀ g, ‖φ g‖ ≤ C) :
    ∫ g, f g * φ g ∂μ = ∫ g, f g * ∫ y, F y * φ (g * y) ∂μ ∂μ := by
  have i0 : Integrable (fun p : G × G => f p.1 * F p.2) (μ.prod μ) := hf.mul_prod hF
  have i1 : Integrable (fun p : G × G => f p.1 * F (p.1⁻¹ * p.2)) (μ.prod μ) :=
    ((measurePreserving_prod_inv_mul μ μ).integrable_comp i0.1).2 i0
  have i2 : Integrable (Function.uncurry fun g x => f g * F (g⁻¹ * x) * φ x) (μ.prod μ) :=
    i1.mul_bdd (hm.comp measurable_snd).aestronglyMeasurable (.of_forall fun p => hb _)
  calc _ = ∫ x, ∫ g, f g * F (g⁻¹ * x) * φ x ∂μ ∂μ := by simp only [integral_mul_const, e]
    _ = ∫ g, ∫ x, f g * F (g⁻¹ * x) * φ x ∂μ ∂μ := (integral_integral_swap i2).symm
    _ = _ := by
      refine integral_congr_ae (.of_forall fun g => ?_)
      simp only [mul_assoc (f g), integral_const_mul]
      rw [← integral_mul_left_eq_self _ g]; simp
def P (μ : Measure G) (N : Subgroup G) (K : Set G) (a : ℝ → G) (F : G → ℂ) (t c : ℝ) : Prop :=
  ∀ φ, IsBoundedInducedFunction N a t φ → ∀ k ∈ K, ‖∫ y, F y * φ (k * y) ∂μ‖ ≤ c
theorem P.all (C : Ctx N K a h) {c} (H : P μ N K a F t c) (hφ : IsBoundedInducedFunction N a t φ) (x) :
    ‖∫ y, F y * φ (x * y) ∂μ‖ ≤ c := by
  obtain ⟨p, k, hk, rfl, h1, h2⟩ := C.dec x
  simpa only [mul_assoc] using H (fun g => φ (p * g)) ⟨hφ.1.comp (measurable_const_mul p), fun _ => hφ.2.1 _,
    fun n hn g => by beta_reduce; rw [← hφ.2.2.1 _ (h1 n hn) (p * g)]; congr 1; group, fun s g => by
      beta_reduce; rw [← hφ.2.2.1 _ (h2 s) (p * g), ← hφ.2.2.2]; congr 1; group⟩ k hk
theorem P.mul (C : Ctx N K a h) (hF : Integrable F μ) (e : ∀ x, ∫ g, F g * F (g⁻¹ * x) ∂μ = F x) {c c'}
    (H : P μ N K a F t c) (H' : P μ N K a F t c') (h0 : 0 < c') : P μ N K a F t (c * c') := by
  intro φ hφ k hk
  obtain ⟨F', m', e'⟩ := hF.1
  have c0 : (c' : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have eF : ∀ x, ∫ y, F y * φ (x * y) ∂μ = ∫ y, F' y * φ (x * y) ∂μ := fun x =>
    integral_congr_ae (e'.mono fun y hy => by simp only [hy])
  have := H (fun x => (c' : ℂ)⁻¹ * ∫ y, F y * φ (x * y) ∂μ) ⟨?_, fun x => ?_, fun n hn g => ?_, fun s g => ?_⟩ k hk
  · rw [fubini_integral_mul_eq_integral_convolution (φ := fun y => φ (k * y)) hF hF e (hφ.1.comp (measurable_const_mul k)) fun _ => hφ.2.1 _]
    simp only [mul_left_comm _ (c' : ℂ)⁻¹, integral_const_mul, norm_mul, norm_inv, norm_real,
      Real.norm_of_nonneg h0.le, mul_assoc] at this
    rwa [inv_mul_le_iff₀ h0, mul_comm] at this
  · simp only [eF]
    exact measurable_const.mul (StronglyMeasurable.integral_prod_right (f := fun x y => F' y * φ (x * y))
      ((m'.measurable.comp measurable_snd).mul (hφ.1.comp measurable_mul)).stronglyMeasurable).measurable
  · rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0, mul_one]
    exact H'.all C hφ x
  · simp only [mul_assoc, hφ.2.2.1 n hn]
  · simp only [mul_assoc, hφ.2.2.2, mul_left_comm _ (exp _), integral_const_mul]
theorem P.zero (C : Ctx N K a h) (hF : Integrable F μ) (e : ∀ x, ∫ g, F g * F (g⁻¹ * x) ∂μ = F x)
    (H : P μ N K a F t (1 / 2)) : P μ N K a F t 0 := by
  have : ∀ m : ℕ, P μ N K a F t ((1 / 2) ^ (m + 1)) := fun m => by
    induction m with
    | zero => simpa using H
    | succ m ih => rw [pow_succ]; exact ih.mul C hF e H (by norm_num)
  exact fun φ hφ k hk => ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)) fun m => this m φ hφ k hk
theorem near (C : Ctx N K a h) (hF : Integrable F μ) : ∃ δ > 0, ∀ t t', |t - t'| < δ → P μ N K a F t 0 →
    P μ N K a F t' (1 / 2) := by
  obtain ⟨g, g1, g2, g3, g4⟩ := hF.exists_hasCompactSupport_integral_sub_le (ε := 1 / 8) (by norm_num)
  obtain ⟨R, hR⟩ := ((C.cpt.mul g1).image C.hc).isBounded.exists_norm_le
  set A := ∫ y, ‖g y‖ ∂μ
  have A0 : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  refine ⟨1 / (4 * (|R| + 1) * (A + 1)), by positivity, fun t t' ht H φ hφ k hk => ?_⟩
  set ψ := fun x => exp (↑((t - t') * h x) * I)
  have mψ : Measurable ψ := (by have := C.hc; fun_prop : Continuous ψ).measurable
  have n1 : ∀ x, ‖ψ x‖ = 1 := fun x => norm_exp_ofReal_mul_I _
  have b1 : ∀ x, ‖φ x * ψ x‖ ≤ 1 := fun x => by rw [norm_mul, n1, mul_one]; exact hφ.2.1 x
  have z := H (fun x => φ x * ψ x) ⟨hφ.1.mul mψ, b1, fun n hn x => by simp only [ψ, hφ.2.2.1 n hn, C.hN n hn],
    fun s x => by
      simp only [ψ, hφ.2.2.2, C.ha]
      rw [mul_right_comm, ← exp_add, mul_left_comm, mul_comm _ (φ x), ← exp_add]
      congr 2; push_cast; ring⟩ k hk
  have mk := measurable_const_mul (M := G) k
  rw [← sub_zero (∫ y, _ ∂μ), ← norm_le_zero_iff.1 z, ← integral_sub (int_mul (φ := fun y => φ (k * y)) hF (hφ.1.comp mk) fun _ => hφ.2.1 _)
    (int_mul (φ := fun y => φ (k * y) * ψ (k * y)) hF ((hφ.1.mul mψ).comp mk) fun _ => b1 _)]
  refine (norm_integral_le_of_norm_le (g := fun y => ‖F y - g y‖ * 2 + ‖g y‖ * (1 / (4 * (A + 1))))
    (((hF.sub g4).norm.mul_const _).add (g4.norm.mul_const _)) (.of_forall fun y => ?_)).trans ?_
  · have b2 : ‖φ (k * y) * (1 - ψ (k * y))‖ ≤ ‖1 - ψ (k * y)‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hφ.2.1 _)
    rw [show F y * φ (k * y) - F y * (φ (k * y) * ψ (k * y)) = (F y - g y) * (φ (k * y) * (1 - ψ (k * y))) +
      g y * (φ (k * y) * (1 - ψ (k * y))) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · refine mul_le_mul_of_nonneg_left (b2.trans ((norm_sub_le _ _).trans ?_)) (norm_nonneg _)
      rw [n1]; norm_num
    · by_cases gy : g y = 0
      · simp [gy]
      refine mul_le_mul_of_nonneg_left (b2.trans ?_) (norm_nonneg _)
      have r := hR _ ⟨_, ⟨k, hk, y, subset_tsupport _ gy, rfl⟩, rfl⟩
      rw [norm_sub_rev, show ψ (k * y) = exp (I * ↑((t - t') * h (k * y))) by rw [mul_comm I]]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [norm_mul]
      refine (mul_le_mul ht.le (r.trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one)))
        (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp
  · have j1 : Integrable (fun y => ‖F y - g y‖) μ := (hF.sub g4).norm
    rw [integral_add (j1.mul_const _) (g4.norm.mul_const _), integral_mul_const, integral_mul_const]
    have : A * (1 / (4 * (A + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
theorem far (C : Ctx N K a h) (hF : Integrable F μ) : ∃ t, P μ N K a F t (1 / 2) := by
  obtain ⟨g, g1, g2, g3, g4⟩ := hF.exists_hasCompactSupport_integral_sub_le (ε := 1 / 4) (by norm_num)
  have e1 := EisensteinContinuation.N.L1_near μ g3 g1 (δ := 1 / 2) (by norm_num)
  have e2 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k ∈ K, ∫ y, ‖g ((k⁻¹ * (a s)⁻¹ * k)⁻¹ * y) - g y‖ ∂μ ≤ 1 / 2 :=
    C.cpt.eventually_forall_of_forall_eventually fun k _ =>
      ((by have := C.ac; fun_prop : Continuous fun p : ℝ × G => p.2⁻¹ * (a p.1)⁻¹ * p.2).tendsto' (0, k) 1
        (by simp [C.a0])).eventually e1
  obtain ⟨s, hs, s0⟩ := ((e2.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
  refine ⟨Real.pi / s, fun φ hφ k hk => ?_⟩
  set c := (k⁻¹ * (a s)⁻¹ * k)⁻¹
  have mk : Measurable fun y => φ (k * y) := hφ.1.comp (measurable_const_mul (M := G) k)
  have q : ∫ y, F (c * y) * φ (k * y) ∂μ = -∫ y, F y * φ (k * y) ∂μ := by
    rw [← integral_mul_left_eq_self (fun y => F y * φ (k * y)) c, ← integral_neg]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have : s * (Real.pi / s) = Real.pi := mul_div_cancel₀ _ s0
    simp only [show k * (c * y) = a s * (k * y) by simp [c, mul_assoc], hφ.2.2.2, this, exp_pi_mul_I]; ring
  have ic : ∀ {f : G → ℂ}, Integrable f μ → Integrable (fun y => f (c * y)) μ := fun h => h.comp_mul_left c
  have b : ‖∫ y, F y * φ (k * y) ∂μ - ∫ y, F (c * y) * φ (k * y) ∂μ‖ ≤ 1 := by
    rw [← integral_sub (int_mul hF mk fun _ => hφ.2.1 _) (int_mul (ic hF) mk fun _ => hφ.2.1 _)]
    have j1 : Integrable (fun y => ‖F y - g y‖) μ := (hF.sub g4).norm
    have j2 : Integrable (fun y => ‖g (c * y) - g y‖) μ := ((ic g4).sub g4).norm
    have j3 : Integrable (fun y => ‖F y - g y‖ + ‖g (c * y) - g y‖) μ := j1.add j2
    refine (norm_integral_le_of_norm_le (g := fun y => ‖F y - g y‖ + ‖g (c * y) - g y‖ + ‖F (c * y) - g (c * y)‖)
      ((j1.add j2).add (j1.comp_mul_left c)) (.of_forall fun y => ?_)).trans ?_
    · rw [← sub_mul, norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hφ.2.1 _)).trans ?_
      rw [show F y - F (c * y) = (F y - g y) - (g (c * y) - g y) - (F (c * y) - g (c * y)) by ring]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    · rw [integral_add j3 (j1.comp_mul_left c), integral_add j1 j2,
        integral_mul_left_eq_self (fun y => ‖F y - g y‖) c]
      have := hs k hk
      linarith
  rw [q, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat] at b
  linarith
theorem kill (C : Ctx N K a h) (hF : Integrable F μ) (e : ∀ x, ∫ g, F g * F (g⁻¹ * x) ∂μ = F x)
    (hf : Integrable f μ) (e' : ∀ x, ∫ g, f g * F (g⁻¹ * x) ∂μ = f x) (hφ : IsBoundedInducedFunction N a t φ) :
    ∫ g, f g * φ g ∂μ = 0 := by
  obtain ⟨δ, d0, hd⟩ := near C hF
  obtain ⟨t0, h0⟩ := far C hF
  have cl : IsClopen {t | P μ N K a F t 0} := ⟨isClosed_of_closure_subset fun t ht => by
      obtain ⟨t', a1, a2⟩ := Metric.mem_closure_iff.1 ht δ d0
      exact (hd t' t (by rwa [abs_sub_comm]) a1).zero C hF e,
    Metric.isOpen_iff.2 fun t ht => ⟨δ, d0, fun t' h' => (hd t t' (by rwa [abs_sub_comm]) ht).zero C hF e⟩⟩
  have H : P μ N K a F t 0 := Set.eq_univ_iff_forall.1 (cl.eq_univ ⟨t0, h0.zero C hF e⟩) t
  rw [fubini_integral_mul_eq_integral_convolution hf hF e' hφ.1 hφ.2.1]
  simp [norm_le_zero_iff.1 (H.all C hφ _)]
end LocalHarmonicAnalysis.IntegrableIdempotent
end
end
section
open MeasureTheory Filter Topology Complex Pointwise FourierTransform
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.IntegrableIdempotent
open SymplecticTransfer
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {N : Subgroup G} {K : Set G} {a : ℝ → G} {h : G → ℝ} {F f φ : G → ℂ}
theorem four (C : Ctx N K a h) (hf : Integrable f μ) (H : ∀ t φ, IsBoundedInducedFunction N a t φ → ∫ g, f g * φ g ∂μ = 0)
    (hc : Continuous φ) (hb : ∀ g, ‖φ g‖ ≤ 1) (hN : ∀ n ∈ N, ∀ g, φ (n * g) = φ g) {R : ℝ} (R0 : 0 < R)
    (hs : ∀ g, φ g ≠ 0 → |h g| ≤ R) : ∫ g, f g * φ g ∂μ = 0 := by
  have ac := C.ac
  have bd : ∀ g s, ‖φ (a s * g)‖ ≤ (Set.Icc (-R - h g) (R - h g)).indicator 1 s := fun g s => by
    by_cases z : φ (a s * g) = 0
    · rw [z, norm_zero]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · have := abs_le.1 (hs _ z)
      rw [C.ha] at this
      rw [Set.indicator_of_mem (by constructor <;> linarith [this.1, this.2])]; exact hb _
  have ii : ∀ g, Integrable ((Set.Icc (-R - h g) (R - h g)).indicator (1 : ℝ → ℝ)) := fun g =>
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have iv : ∀ g, ∫ s, (Set.Icc (-R - h g) (R - h g)).indicator (1 : ℝ → ℝ) s = 2 * R := fun g => by
    rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith)]; ring
  have m0 : Measurable fun p : G × ℝ => φ (a p.2 * p.1) := (by fun_prop : Continuous _).measurable
  have i2 : ∀ e : ℝ → ℂ, Continuous e → (∀ s, ‖e s‖ = 1) →
      Integrable (Function.uncurry fun g s => f g * (e s * φ (a s * g))) (μ.prod volume) := fun e ec e1 => by
    have m : AEStronglyMeasurable (Function.uncurry fun g s => f g * (e s * φ (a s * g))) (μ.prod volume) :=
      hf.1.comp_fst.mul ((ec.measurable.comp measurable_snd).mul m0).aestronglyMeasurable
    have b : ∀ g s, ‖f g * (e s * φ (a s * g))‖ ≤ ‖f g‖ * (Set.Icc (-R - h g) (R - h g)).indicator 1 s :=
      fun g s => by rw [norm_mul, norm_mul, e1, one_mul]; exact mul_le_mul_of_nonneg_left (bd g s) (norm_nonneg _)
    have i : ∀ g, Integrable fun s => f g * (e s * φ (a s * g)) := fun g =>
      ((ii g).const_mul _).mono' (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall (b g))
    refine (integrable_prod_iff m).2 ⟨.of_forall i, (hf.norm.mul_const (2 * R)).mono' m.norm.integral_prod_right'
      (.of_forall fun g => ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← iv g, ← integral_const_mul]
    exact integral_mono (i g).norm ((ii g).const_mul _) (b g)
  set Φ : ℝ → ℂ := fun s => ∫ g, f g * φ (a s * g) ∂μ
  have Φc : Continuous Φ := continuous_of_dominated (bound := fun g => ‖f g‖)
    (fun s => hf.1.mul (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun s => .of_forall fun g => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hb _))
    hf.norm (.of_forall fun g => by fun_prop)
  have Φi : Integrable Φ := by
    simpa using (i2 (fun _ => 1) continuous_const (by simp)).integral_prod_right
  have z : 𝓕 Φ = 0 := funext fun w => by
    set e : ℝ → ℂ := fun s => exp (↑(-2 * Real.pi * s * w) * I)
    have ec : Continuous e := by fun_prop
    have e1 : ∀ s, ‖e s‖ = 1 := fun s => norm_exp_ofReal_mul_I _
    have c0 : ((2 * R : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * R ≠ 0)
    have := H (2 * Real.pi * w) (fun g => ((2 * R : ℝ) : ℂ)⁻¹ * ∫ s, e s * φ (a s * g)) ⟨?_, fun g => ?_,
      fun n hn g => ?_, fun r g => ?_⟩
    · simp only [mul_left_comm _ ((2 * R : ℝ) : ℂ)⁻¹, integral_const_mul, mul_eq_zero, inv_eq_zero, c0,
        false_or] at this
      rw [Real.fourier_real_eq_integral_exp_smul]
      simp only [← integral_const_mul] at this
      rw [integral_integral_swap (i2 e ec e1)] at this
      refine Eq.trans (integral_congr_ae (.of_forall fun s => ?_)) this
      simp only [mul_left_comm _ (e s), integral_const_mul]; rfl
    · exact measurable_const.mul (StronglyMeasurable.integral_prod_right (f := fun g s => e s * φ (a s * g))
        ((ec.measurable.comp measurable_snd).mul m0).stronglyMeasurable).measurable
    · rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity),
        mul_one, ← iv g]
      exact norm_integral_le_of_norm_le (ii g) (.of_forall fun s => by rw [norm_mul, e1, one_mul]; exact bd g s)
    · have : ∀ s, φ (a s * (n * g)) = φ (a s * g) := fun s => by
        rw [← hN _ (C.nor s n hn) (a s * g)]; congr 1; group
      simp only [this]
    · rw [mul_left_comm, ← integral_const_mul (exp _),
        ← integral_add_right_eq_self (fun s => exp (↑(r * (2 * Real.pi * w)) * I) * (e s * φ (a s * g))) r]
      refine congrArg _ (integral_congr_ae (.of_forall fun s => ?_))
      simp only [C.add, mul_assoc (a s), e, ← mul_assoc (exp _), ← exp_add]
      congr 2; push_cast; ring
  have := Φc.fourierInv_fourier_eq Φi (by rw [z]; exact integrable_zero _ _ _)
  have h0 := congrFun this 0
  rw [z] at h0
  simpa [Φ, C.a0, Real.fourierInv_eq] using h0.symm
theorem avg (hN : IsClosed (N : Set G)) (ν : Measure N) [ν.IsHaarMeasure] {α : G → ℂ} (hc : Continuous α)
    (hs : HasCompactSupport α) (y : G) : let φ := fun g => ∫ n : N, α ((n.1 * y)⁻¹ * g) ∂ν
    Continuous φ ∧ (∀ g, Integrable (fun n : N => α ((n.1 * y)⁻¹ * g)) ν) ∧ (∀ n ∈ N, ∀ g, φ (n * g) = φ g) ∧
    (∀ g, φ g ≠ 0 → ∃ n ∈ N, ∃ z ∈ tsupport α, g = n * (y * z)) ∧ ∃ B, 0 < B ∧ ∀ g, ‖φ g‖ ≤ B := by
  intro φ
  have := locallyCompactSpace_closed_subgroup hN
  have cp : ∀ S : Set G, IsCompact S → ∃ T : Set N, IsCompact T ∧ ∀ g ∈ S, ∀ n ∉ T, α ((n.1 * y)⁻¹ * g) = 0 :=
    fun S hS => ⟨_, hN.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((hS.mul hs.inv).mul (isCompact_singleton (x := y⁻¹))), fun g hg n hn => not_not.1 fun e =>
        hn ⟨_, ⟨g, hg, _, Set.inv_mem_inv.2 (subset_tsupport _ e), rfl⟩, _, rfl, by simp⟩⟩
  have c : Continuous φ := continuous_iff_continuousAt.2 fun g => by
    obtain ⟨S, a1, a2⟩ := exists_compact_mem_nhds g
    obtain ⟨T, b1, b2⟩ := cp S a1
    exact (continuousOn_integral_of_compact_support (f := fun g (n : N) => α ((n.1 * y)⁻¹ * g)) b1
      (by fun_prop : Continuous _).continuousOn fun p x hp hx => b2 p hp x hx).continuousAt a2
  have i : ∀ n ∈ N, ∀ g, φ (n * g) = φ g := fun n hn g => by
    simp only [φ]
    rw [← integral_mul_left_eq_self _ (⟨n, hn⟩ : N)]; simp [mul_assoc]
  have s : ∀ g, φ g ≠ 0 → ∃ n ∈ N, ∃ z ∈ tsupport α, g = n * (y * z) := fun g hg => by
    obtain ⟨n, hn⟩ : ∃ n : N, α ((n.1 * y)⁻¹ * g) ≠ 0 := by
      by_contra! z; exact hg (by simp only [φ, z, integral_zero])
    exact ⟨n, n.2, _, subset_tsupport _ hn, by group⟩
  obtain ⟨B, hB⟩ := ((hs.image (continuous_const_mul y)).image c).isBounded.exists_norm_le
  refine ⟨c, fun g => ?_, i, s, |B| + 1, by positivity, fun g => ?_⟩
  · obtain ⟨T, b1, b2⟩ := cp _ (isCompact_singleton (x := g))
    exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport (.intro b1 (b2 g rfl))
  · by_cases z0 : φ g = 0
    · rw [z0, norm_zero]; positivity
    obtain ⟨n, hn, z, hz, rfl⟩ := s g z0
    rw [i n hn]
    exact (hB _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩).trans ((le_abs_self B).trans (by linarith))
theorem cusp (C : Ctx N K a h) (hN : IsClosed (N : Set G)) (ν : Measure N) [ν.IsHaarMeasure]
    (hf : Integrable f μ) (H : ∀ t φ, IsBoundedInducedFunction N a t φ → ∫ g, f g * φ g ∂μ = 0) {α : G → ℂ} (hc : Continuous α)
    (hs : HasCompactSupport α) (e : ∀ g, f g = ∫ z, α z * f (g * z) ∂μ) (y : G) :
    Integrable (fun n : N => f (n.1 * y)) ν ∧ ∫ n : N, f (n.1 * y) ∂ν = 0 := by
  have := locallyCompactSpace_closed_subgroup hN
  obtain ⟨c1, c2, c3, c4, B, B0, c5⟩ := avg hN ν hc hs y
  obtain ⟨-, -, -, -, B', -, d5⟩ := avg (α := fun g => (‖α g‖ : ℂ)) hN ν (by fun_prop)
    (hs.norm.comp_left (g := ofReal) rfl) y
  have m : AEStronglyMeasurable (Function.uncurry fun g (n : N) => f g * α ((n.1 * y)⁻¹ * g)) (μ.prod ν) :=
    hf.1.comp_fst.mul (by fun_prop : Continuous fun p : G × N => α ((p.2.1 * y)⁻¹ * p.1)).aestronglyMeasurable
  have i : Integrable (Function.uncurry fun g (n : N) => f g * α ((n.1 * y)⁻¹ * g)) (μ.prod ν) := by
    refine (integrable_prod_iff m).2 ⟨.of_forall fun g => (c2 g).const_mul (f g),
      (hf.norm.mul_const B').mono' m.norm.integral_prod_right' (.of_forall fun g => ?_)⟩
    have := d5 g
    simp only [integral_complex_ofReal, norm_real] at this
    simp only [Function.uncurry, norm_mul, integral_const_mul, norm_norm]
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  have q : ∀ n : N, ∫ g, f g * α ((n.1 * y)⁻¹ * g) ∂μ = f (n.1 * y) := fun n => by
    rw [e, ← integral_mul_left_eq_self _ (n.1 * y)]
    simp only [inv_mul_cancel_left, mul_comm (α _)]
  refine ⟨by simpa only [Function.uncurry, q] using i.integral_prod_right, ?_⟩
  obtain ⟨R, hR⟩ := ((hs.image (continuous_const_mul y)).image C.hc).isBounded.exists_norm_le
  have b0 : (B : ℂ) ≠ 0 := by exact_mod_cast B0.ne'
  have := four C hf H (φ := fun g => (B : ℂ)⁻¹ * ∫ n : N, α ((n.1 * y)⁻¹ * g) ∂ν) (continuous_const.mul c1)
    (fun g => by
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg B0.le, inv_mul_le_iff₀ B0, mul_one]; exact c5 g)
    (fun n hn g => congrArg _ (c3 n hn g)) (R := |R| + 1) (by positivity) fun g hg => by
      obtain ⟨n, hn, z, hz, rfl⟩ := c4 g (right_ne_zero_of_mul hg)
      rw [C.hN n hn]
      exact (hR _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩).trans ((le_abs_self R).trans (by linarith))
  simp only [mul_left_comm _ (B : ℂ)⁻¹, integral_const_mul, mul_eq_zero, inv_eq_zero, b0, false_or] at this
  simp only [← integral_const_mul] at this
  rw [integral_integral_swap i] at this
  simpa only [q] using this
theorem coeff [μ.IsMulRightInvariant] (C : Ctx N K a h) (hN : IsClosed (N : Set G)) (ν : Measure N)
    [ν.IsHaarMeasure] (σ : URep G) {u u' : σ.E} (i1 : Integrable (σ.co u u) μ) (i2 : Integrable (σ.co u u') μ)
    {α : G → ℂ} (hc : Continuous α) (hs : HasCompactSupport α) (e : ∫ g, α g • σ.ρ g u ∂μ = u) (x y : G) :
    Integrable (fun n : N => σ.co u u' (x * n.1 * y)) ν ∧ ∫ n : N, σ.co u u' (x * n.1 * y) ∂ν = 0 := by
  by_cases h0 : u = 0
  · simp [URep.co, h0]
  have cc := WhittakerFunctionals.co_cont σ
  obtain ⟨d, d0, hd⟩ := WhittakerFunctionals.orth σ μ ⟨u, h0, (memLp_two_iff_integrable_sq_norm (cc u u).aestronglyMeasurable).2
    ((i1.norm.mul_const (‖u‖ * ‖u‖)).mono' (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun g => by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
        (by rw [LinearIsometryEquiv.norm_map])) (norm_nonneg _)))⟩
  set c : ℂ := d * (inner ℂ u u)⁻¹
  have cv : ∀ w x z, ∫ g, σ.co u w (x * g) * (c * σ.co u u (g⁻¹ * z)) ∂μ = σ.co u w (x * z) := fun w x z => by
    have := (hd u (σ.ρ z u) u (σ.ρ x⁻¹ w)).2
    have d1 : (d : ℂ) ≠ 0 := by exact_mod_cast d0.ne'
    have u1 : inner ℂ u u ≠ (0 : ℂ) := inner_self_ne_zero.2 h0
    have r : ∀ g, σ.co u w (x * g) = σ.co u (σ.ρ x⁻¹ w) g := fun g => by
      simp only [URep.co, WhittakerFunctionals.rho_adj, inv_inv, map_mul]; rfl
    have r' : ∀ g, σ.co u u (g⁻¹ * z) = starRingEnd ℂ (σ.co u (σ.ρ z u) g) := fun g => by
      rw [URep.co, URep.co, inner_conj_symm, WhittakerFunctionals.rho_adj, map_mul]; rfl
    simp only [r, r', mul_left_comm _ c, integral_const_mul, this]
    simp only [c, URep.co]; field_simp
  simp only [mul_assoc x]
  refine cusp (f := fun g => σ.co u u' (x * g)) C hN ν (i2.comp_mul_left x) (fun t φ hφ =>
    kill (F := fun g => c * σ.co u u g) C (i1.const_mul c) (fun z => ?_) (i2.comp_mul_left x) (cv u' x) hφ)
    hc hs (fun g => ?_) y
  · simp only [mul_assoc c, integral_const_mul]
    simpa only [one_mul] using congrArg (c * ·) (cv u 1 z)
  · have hi : Integrable (fun g => α g • σ.ρ g u) μ :=
      (hc.smul (σ.cont u)).integrable_of_hasCompactSupport hs.smul_right
    have := ((innerSL ℂ u').comp (σ.ρ (x * g)).toContinuousLinearEquiv.toContinuousLinearMap).integral_comp_comm hi
    rw [e] at this
    refine this.symm.trans (integral_congr_ae (.of_forall fun z => ?_))
    simp [URep.co, ← mul_assoc]
end LocalHarmonicAnalysis.IntegrableIdempotent
end
end
section
open MeasureTheory Filter Topology Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics
def HarishChandraIntegrableCoeffCuspidal (n : ℕ) : Prop := ∀ (σ : URep (Sp n ℝ)) (μ : Measure (Sp n ℝ)), μ.IsHaarMeasure →
  (∀ u u', σ.IsKFiniteVector (Kre n) u → σ.IsKFiniteVector (Kre n) u' → Integrable (σ.co u u') μ) →
  ∀ u u', σ.IsKFiniteVector (Kre n) u → σ.IsKFiniteVector (Kre n) u' →
  ∀ j, 1 ≤ j → j ≤ n → ∀ ν : Measure (unipotentRadicalSp (maximalParabolicWeight n j) ℝ), ν.IsHaarMeasure → ∀ x y,
    Integrable (fun a => σ.co u u' (x * a.1 * y)) ν ∧ ∫ a, σ.co u u' (x * a.1 * y) ∂ν = 0
namespace IntegrableIdempotent
variable {n : ℕ}
def Par (wt : Fin n ⊕ Fin n → ℤ) (g : Sp n ℝ) : Prop := ∀ a b, wt a < wt b → g.val a b = 0
theorem Par.mul {wt} {g h : Sp n ℝ} (hg : Par wt g) (hh : Par wt h) : Par wt (g * h) := fun a b hab => by
  rw [Submonoid.coe_mul, mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases k : wt a < wt c
  · rw [hg a c k, zero_mul]
  · rw [hh c b (by omega), mul_zero]
theorem diagonal_mem_parabolic (wt) (T : Fin n → ℝ) : Par wt (dgR T) := fun a b hab => by
  rw [WhittakerFunctionals.realDiagonalSp_val, diagonal_apply_ne _ (by rintro rfl; omega)]
theorem par_B (j : ℕ) {u} (hu : u ∈ unipotentRadicalSp (wtB n) ℝ) : Par (maximalParabolicWeight n j) u := fun a b hab => by
  rw [mem_unipotentRadicalSp.1 hu a b, one_apply_ne (by rintro rfl; omega)]
  rcases a with a | a <;> rcases b with b | b <;> simp only [maximalParabolicWeight, wtB, Sum.elim_inl, Sum.elim_inr] at hab ⊢ <;>
    split_ifs at hab <;> omega
def aj (j : Fin n) (s : ℝ) : Sp n ℝ := dgR fun i => if i ≤ j then s else 0
theorem weight_ite_eq_mul_maximalParabolicWeight (j : Fin n) (s : ℝ) (a) : wtL (fun i => if i ≤ j then s else 0) a = s * maximalParabolicWeight n (j + 1) a := by
  rcases a with a | a <;> simp only [wtL, maximalParabolicWeight, Sum.elim_inl, Sum.elim_inr, Nat.lt_succ_iff, Fin.le_def] <;>
    split_ifs <;> simp
theorem realDiagonal_inv (H : Fin n → ℝ) : (dgR H)⁻¹ = dgR (-H) := inv_eq_of_mul_eq_one_right (by rw [← realDiagonal_add]; simp)
theorem ctx (j : Fin n) : Ctx (unipotentRadicalSp (maximalParabolicWeight n (j + 1)) ℝ) (Kre n) (aj j)
    fun g => -Real.log (WhittakerFunctionals.gram j g) / (2 * Fintype.card {i : Fin n // i ≤ j}) where
  cpt := Kre_compact
  one := one_mem _
  ac := continuous_symplectic_of_entries fun a b => by
    simp only [aj, WhittakerFunctionals.realDiagonalSp_val, weight_ite_eq_mul_maximalParabolicWeight, diagonal_apply]; split_ifs <;> fun_prop
  a0 := by simp only [aj, ite_self]; exact realDiagonal_zero
  add := fun s t => by rw [aj, aj, aj, ← realDiagonal_add]; congr 1; funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  hc := by
    have : Continuous (WhittakerFunctionals.lowerRowsUpTo j) := continuous_matrix fun a b => continuous_symplectic_entry _ _
    exact ((this.matrix_mul this.matrix_transpose).matrix_det.log fun g => (WhittakerFunctionals.gram_pos j g).ne').neg.div_const _
  hN := fun x hx g => by
    have : WhittakerFunctionals.lowerRowsUpTo j (x * g) = WhittakerFunctionals.lowerRowsUpTo j g := by
      ext i b
      simp only [WhittakerFunctionals.lowerRowsUpTo, submatrix_apply, Submonoid.coe_mul, mul_apply, id]
      have q : ∀ c, maximalParabolicWeight n (j + 1) (.inr i.1) ≤ maximalParabolicWeight n (j + 1) c := fun c => by
        have := i.2
        rcases c with c | c <;> simp only [maximalParabolicWeight, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> omega
      rw [Finset.sum_congr rfl fun c _ => by rw [mem_unipotentRadicalSp.1 hx (.inr i.1) c (q c)], ← mul_apply, Matrix.one_mul]
    simp only [WhittakerFunctionals.gram, this]
  ha := fun s g => by
    have : WhittakerFunctionals.lowerRowsUpTo j (aj j s * g) = Real.exp (-s) • WhittakerFunctionals.lowerRowsUpTo j g := by
      ext i b
      simp [WhittakerFunctionals.lowerRowsUpTo, aj, WhittakerFunctionals.realDiagonalSp_val, wtL, i.2]
    have c : (Fintype.card {i : Fin n // i ≤ j} : ℝ) ≠ 0 := by
      have : Nonempty {i : Fin n // i ≤ j} := ⟨⟨j, le_rfl⟩⟩
      exact_mod_cast Fintype.card_ne_zero
    have e : WhittakerFunctionals.gram j (aj j s * g) = (Real.exp (-s) * Real.exp (-s)) ^ Fintype.card {i : Fin n // i ≤ j} *
        WhittakerFunctionals.gram j g := by
      rw [WhittakerFunctionals.gram, this, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, det_smul, WhittakerFunctionals.gram]
    rw [e, Real.log_mul (by positivity) (WhittakerFunctionals.gram_pos j g).ne', Real.log_pow, ← Real.exp_add, Real.log_exp]
    field_simp; ring
  nor := fun s x hx => diagonal_conj_mem_unipotentRadicalSp _ hx
  dec := fun x => by
    obtain ⟨u, T, k, hk, rfl⟩ := HeightCountXiIntegral.iwasawa_decomposition_sp_real x
    have p1 : Par (maximalParabolicWeight n (j + 1)) (u.1 * dgR T) := (par_B _ u.2).mul (diagonal_mem_parabolic _ _)
    have p2 : Par (maximalParabolicWeight n (j + 1)) (u.1 * dgR T)⁻¹ := by
      rw [_root_.mul_inv_rev, realDiagonal_inv]; exact (diagonal_mem_parabolic _ _).mul (par_B _ (inv_mem u.2))
    refine ⟨u.1 * dgR T, k, hk, (mul_assoc _ _ _).symm, fun y hy => ?_, fun s => ?_⟩ <;>
      generalize u.1 * dgR T = p at p1 p2
    · exact mem_unipotentRadicalSp.2 (ConstantTermBlocks.SymplecticTransfer.Rad.conj_par (mem_unipotentRadicalSp.1 hy) p2 p1
        (by rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]))
    · refine mem_unipotentRadicalSp.2 fun a b hab => ?_
      rw [← show p.val * (p⁻¹).val = 1 by rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one],
        Submonoid.coe_mul, mul_apply, mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rcases lt_trichotomy (maximalParabolicWeight n (j + 1) a) (maximalParabolicWeight n (j + 1) c) with k | k | k
      · simp [aj, realDiagonal_inv, WhittakerFunctionals.realDiagonalSp_val, p1 a c k]
      · have : wtL (-fun i => if i ≤ j then s else 0) a = -(s * maximalParabolicWeight n (j + 1) c) := by
          rw [← k, ← weight_ite_eq_mul_maximalParabolicWeight]; cases a <;> simp [wtL]
        simp only [aj, realDiagonal_inv, WhittakerFunctionals.realDiagonalSp_val, Submonoid.coe_mul, mul_diagonal, diagonal_mul, this, weight_ite_eq_mul_maximalParabolicWeight]
        rw [mul_right_comm (Real.exp _), ← Real.exp_add]; simp
      · rw [p2 c b (by omega), mul_zero, mul_zero]
end IntegrableIdempotent
theorem harishChandraDiscreteSeriesCusp' (n : ℕ) (hk : InKFin n) : HarishChandraIntegrableCoeffCuspidal n := by
  intro σ μ hμ hi u u' hu hu' j h1 h2 ν hν x y
  obtain ⟨j, rfl⟩ : ∃ i : Fin n, j = i + 1 := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
  have := WhittakerFunctionals.symplecticReal_haar_isMulRightInvariant μ hμ
  obtain ⟨α, a1, a2⟩ := (hk σ u hu).2 μ hμ
  exact IntegrableIdempotent.coeff (IntegrableIdempotent.ctx j) (unipotentRadicalSp_closed _) ν σ (hi u u hu hu) (hi u u' hu hu') a1.cont' a1.1 a2 x y
end LocalHarmonicAnalysis
end
end
section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraXi₂
open SymplecticTransfer AdelicSymplecticBasics
variable {n : ℕ}
abbrev S1 (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev S2 (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}
abbrev NN (n : ℕ) := unipotentRadicalSp (wtB n) ℝ
def up (y : S1 n → ℝ) : Matrix (Fin n) (Fin n) ℝ := of fun i j => if h : i < j then y ⟨(i, j), h⟩ else 0
def co (u : Matrix (Fin n) (Fin n) ℝ) : S1 n → ℝ := fun p => u p.1.1 p.1.2
theorem co_up (y : S1 n → ℝ) : co (1 + up y) = y := funext fun p => by
  simp [co, up, p.2, one_apply_ne p.2.ne]
theorem det_up (y : S1 n → ℝ) : (1 + up y).det = 1 := by
  rw [det_of_isUpperTriangular (fun i j (h : j < i) => by simp [up, not_lt.2 h.le, one_apply_ne h.ne'])]
  simp [up]
def uG (y : S1 n → ℝ) : GL (Fin n) ℝ := GeneralLinearGroup.mkOfDetNeZero (1 + up y) (by simp [det_up])
theorem upperUnipotent_val₃ (y : S1 n → ℝ) : (uG y).val = 1 + up y := rfl
theorem unitriangular_upperUnipotent (y : S1 n → ℝ) : UniT (uG y) := fun i j h => by simp [upperUnipotent_val₃, up, not_lt.2 h]
theorem uG_co_eq_self {u : GL (Fin n) ℝ} (h : UniT u) : uG (co u.val) = u := Units.ext (by
  ext i j
  by_cases k : i < j
  · simp [upperUnipotent_val₃, up, co, k, one_apply_ne k.ne]
  · simp [upperUnipotent_val₃, up, k, h i j (not_lt.1 k)])
theorem up_cont : Continuous (up : (S1 n → ℝ) → _) := continuous_matrix fun i j => by
  simp only [up, of_apply]; split_ifs <;> fun_prop
theorem continuous_unipotent_of_coords : Continuous (uG : (S1 n → ℝ) → _) := by
  refine Units.continuous_iff.2 ⟨continuous_const.add up_cont, ?_⟩
  have : ∀ y : S1 n → ℝ, ((uG y)⁻¹).val = (1 + up y).adjugate := fun y => by
    rw [coe_units_inv, upperUnipotent_val₃, inv_def, det_up]; simp
  simp only [this]; exact (continuous_const.add up_cont).matrix_adjugate
def sy (z : S2 n → ℝ) : Sym n ℝ := ⟨of fun i j => if h : i ≤ j then z ⟨(i, j), h⟩ else z ⟨(j, i), (le_of_not_ge h)⟩, by
  ext i j
  simp only [transpose_apply, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.le, not_le.2 h]
  · rfl
  · simp [h.le, not_le.2 h]⟩
def cs (b : Sym n ℝ) : S2 n → ℝ := fun p => b.1 p.1.1 p.1.2
theorem coords_symmetricMatrix_of_coords (z : S2 n → ℝ) : cs (sy z) = z := funext fun p => by simp [cs, sy, p.2]
theorem sy_cs_eq_self (b : Sym n ℝ) : sy (cs b) = b := Subtype.ext (by
  ext i j
  simp only [sy, cs, of_apply]; split_ifs
  · rfl
  · exact (show b.1.IsSymm from b.2).apply _ _)
theorem continuous_symmetricMatrix_of_coords : Continuous (sy : (S2 n → ℝ) → _) := (continuous_matrix fun i j => by
  simp only [of_apply]; split_ifs <;> fun_prop).subtype_mk _
abbrev UnipotentCoordinates₅ (n : ℕ) := (S1 n → ℝ) × (S2 n → ℝ)
def eN (n : ℕ) : UnipotentCoordinates₅ n ≃ₜ NN n := (Homeomorph.prodCongr
  { toFun := fun y => (⟨uG y, unitriangular_upperUnipotent y⟩ : unitriangularSubgroup (Fin n) ℝ), invFun := fun u => co u.1.val, left_inv := co_up
    right_inv := fun u => Subtype.ext (uG_co_eq_self u.2), continuous_toFun := continuous_unipotent_of_coords.subtype_mk _
    continuous_invFun := continuous_pi fun _ => (gl_entry_cont _ _).comp continuous_subtype_val }
  { toFun := sy, invFun := cs, left_inv := coords_symmetricMatrix_of_coords, right_inv := sy_cs_eq_self, continuous_toFun := continuous_symmetricMatrix_of_coords
    continuous_invFun := continuous_pi fun p => (continuous_apply_apply p.1.1 p.1.2).comp continuous_subtype_val }).trans
  (radBHomeo n ℝ)
theorem unipotentChart_val (p : UnipotentCoordinates₅ n) : (eN n p).1 = mS (uG p.1) * nS (sy p.2) := rfl
theorem mp_u {u : GL (Fin n) ℝ} (h : UniT u) : MeasurePreserving fun y : S1 n → ℝ => co (u * uG y).val := by
  let L : (S1 n → ℝ) →ₗ[ℝ] (S1 n → ℝ) :=
    { toFun := fun y => co ((u.val - 1) * up y)
      map_add' := fun a b => by
        rw [show up (a + b) = up a + up b by ext i j; simp only [up, of_apply, Matrix.add_apply]; split_ifs <;> simp,
          mul_add]; rfl
      map_smul' := fun c a => by
        rw [show up (c • a) = c • up a by ext i j; simp only [up, of_apply, Matrix.smul_apply]; split_ifs <;> simp,
          Matrix.mul_smul]; rfl }
  have z : ∀ k, ∀ y (p : S1 n), n ≤ p.1.1 + k → (L ^ k) y p = 0 := fun k => by
    induction k with
    | zero => intro y p hp; exact absurd p.1.1.2 (by omega)
    | succ k ih =>
      intro y p hp
      rw [pow_succ', Module.End.mul_apply]
      show ∑ c, (u.val - 1) p.1.1 c * up ((L ^ k) y) c p.1.2 = 0
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases e : p.1.1 < c
      · simp only [up, of_apply]; split_ifs
        · rw [ih y _ (by have : (p.1.1 : ℕ) < c := e; simp only; omega), mul_zero]
        · simp
      · simp [h _ _ (not_lt.1 e)]
  have nil : IsNilpotent L := ⟨n, LinearMap.ext fun y => funext fun p => z n y p (by omega)⟩
  have d : LinearMap.det (1 + L) = 1 := by
    have := congrArg (Polynomial.eval 1) nil.neg.charpoly_eq_X_pow_finrank
    rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℝ _), eval_charpoly] at this
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ _)]
    simpa using this
  have m1 : MeasurePreserving (1 + L : Module.End ℝ _) := ⟨(1 + L).continuous_of_finiteDimensional.measurable, by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [d]; exact one_ne_zero), d]; simp⟩
  refine (congrArg (fun f => MeasurePreserving f volume volume) ?_).mp
    ((measurePreserving_add_left volume (co u.val)).comp m1)
  symm; funext y p
  have : co (up y) p = y p := by simp [co, up, p.2]
  simp only [Units.val_mul, upperUnipotent_val₃, mul_add, mul_one, Function.comp, Pi.add_apply, LinearMap.add_apply,
    Module.End.one_apply, L, LinearMap.coe_mk, AddHom.coe_mk, sub_mul, one_mul, ← this]
  simp [co]
def ν0 (n : ℕ) : Measure (NN n) := (volume : Measure (UnipotentCoordinates₅ n)).map (eN n)
theorem measurePreserving_unipotentChart : MeasurePreserving (eN n) volume (ν0 n) := ⟨(eN n).measurable, rfl⟩
theorem mp_of {f : NN n → NN n} {g : UnipotentCoordinates₅ n → UnipotentCoordinates₅ n} (hf : Measurable f) {c : ℝ≥0∞} (hg : Measurable g)
    (e : volume.map g = c • volume) (h : ∀ p, f (eN n p) = eN n (g p)) : (ν0 n).map f = c • ν0 n := by
  rw [ν0, Measure.map_map hf (eN n).measurable, show f ∘ eN n = eN n ∘ g from funext h,
    ← Measure.map_map (eN n).measurable hg, e, Measure.map_smul _ (eN n).measurable.aemeasurable]
instance : (ν0 n).IsHaarMeasure where
  lt_top_of_isCompact := fun K hK => by
    rw [ν0, Measure.map_apply (eN n).measurable hK.measurableSet]
    exact ((eN n).isCompact_preimage.2 hK).measure_lt_top
  open_pos := ((eN n).continuous.isOpenPosMeasure_map (eN n).surjective).open_pos
  map_mul_left_eq_self := fun x => by
    obtain ⟨u, b, hu, e⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 x.2
    have c : Continuous fun y : S1 n → ℝ => cs (symCongruence ((uG y)⁻¹).val b) := continuous_pi fun p =>
      (continuous_apply_apply _ _).comp (((Units.continuous_coe_inv.comp continuous_unipotent_of_coords).matrix_mul
        continuous_const).matrix_mul (Units.continuous_coe_inv.comp continuous_unipotent_of_coords).matrix_transpose)
    have m : MeasurePreserving fun p : UnipotentCoordinates₅ n => (co (u * uG p.1).val, cs (symCongruence ((uG p.1)⁻¹).val b) + p.2) :=
      (mp_u hu).skew_product (g := fun y z => cs (symCongruence ((uG y)⁻¹).val b) + z) ((c.comp continuous_fst).add continuous_snd).measurable
        (.of_forall fun y => map_add_left_eq_self _ _)
    refine (mp_of (c := 1) (measurable_const_mul x) m.1 (by rw [m.2, one_smul]) fun p => Subtype.ext ?_).trans
      (one_smul _ _)
    rw [Subgroup.coe_mul, unipotentChart_val, unipotentChart_val, e, uG_co_eq_self (hu.mul (unitriangular_upperUnipotent _)), mul_assoc, ← mul_assoc (nS b), siegelUnipotent_mul_siegelLevi,
      siegelLevi_mul, mul_assoc, mul_assoc, ← siegelUnipotent_add₂]
    congr 3
    rw [← sy_cs_eq_self (_ + _)]; congr 1
    rw [← coords_symmetricMatrix_of_coords p.2, sy_cs_eq_self]; rfl
def rho (T : Fin n → ℝ) : ℝ := AutomorphicComparison.weylVectorEval T
def cj (T : Fin n → ℝ) (x : NN n) : NN n := ⟨dgR T * x.1 * (dgR T)⁻¹, diagonal_conj_mem_unipotentRadicalSp _ x.2⟩
theorem continuous_torusConj (T : Fin n → ℝ) : Continuous (cj T) := by unfold cj; fun_prop
theorem sum_rho (T : Fin n → ℝ) : ∑ p : S1 n, (T p.1.1 - T p.1.2) + ∑ p : S2 n, (T p.1.1 + T p.1.2) = 2 * rho T := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp)
      fun p => T p.1 - T p.2, ← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2) (by simp)
      fun p => T p.1 + T p.2, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Fintype.sum_prod_type,
    rho, AutomorphicComparison.weylVectorEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (g := fun j => if i ≤ j then 2 * T i else 0) fun j _ => by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.le]; ring
    · simp; ring
    · simp [not_lt.2 h.le, not_le.2 h]]
  rw [← Finset.sum_filter, Finset.filter_le_eq_Ici]
  simp [Nat.cast_sub i.2.le]; ring
theorem map_diag {I : Type} [Fintype I] (d : I → ℝ) : (volume : Measure (I → ℝ)).map (fun y i => Real.exp (d i) * y i) =
    ENNReal.ofReal (Real.exp (-∑ i, d i)) • volume := by
  classical
  have := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := diagonal fun i => Real.exp (d i))
    (by rw [det_diagonal]; positivity)
  rw [det_diagonal, ← Real.exp_sum, ← Real.exp_neg, abs_of_pos (Real.exp_pos _)] at this
  rw [← this]; congr 1; funext y i; simp [mulVec_diagonal]
theorem haar_map_torusConj (ν : Measure (NN n)) [ν.IsHaarMeasure] (T : Fin n → ℝ) :
    ν.map (cj T) = ENNReal.ofReal (Real.exp (-(2 * rho T))) • ν := by
  have := locallyCompactSpace_closed_subgroup (unipotentRadicalSp_closed (n := n) (A := ℝ) (wtB n))
  obtain ⟨c, -, e⟩ := haar_eq_smul ν (ν0 n)
  rw [e, Measure.map_smul _ (continuous_torusConj T).measurable.aemeasurable, smul_comm]; congr 1
  refine mp_of (g := Prod.map (fun y p => Real.exp (T p.1.1 - T p.1.2) * y p)
    fun z p => Real.exp (T p.1.1 + T p.1.2) * z p) (continuous_torusConj T).measurable (by fun_prop) ?_ fun p => Subtype.ext ?_
  · rw [Measure.volume_eq_prod, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), map_diag, map_diag,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← neg_add, sum_rho]
  · simp only [cj, unipotentChart_val, dgR, Prod.map]
    set t : Fin n → ℝˣ := fun i => Units.mk0 (Real.exp (T i)) (Real.exp_ne_zero _)
    rw [show mS (dg t) * (mS (uG p.1) * nS (sy p.2)) * (mS (dg t))⁻¹ =
      mS (dg t * uG p.1 * (dg t)⁻¹) * (mS (dg t) * nS (sy p.2) * (mS (dg t))⁻¹) by
        simp only [siegelLevi_mul, siegelLevi_inv]; group, siegelLevi_conj_siegelUnipotent, ← uG_co_eq_self ((unitriangular_upperUnipotent p.1).conj_diagonalGL t), ← sy_cs_eq_self (symCongruence _ _)]
    congr 3 <;> funext q
    · simp [co, diagonalGL_conj_val, upperUnipotent_val₃, up, q.2, one_apply_ne q.2.ne, t, Real.exp_sub]; ring
    · simp [cs, symCongruence, sy, q.2, diagonalGL_val, t, Real.exp_add]; ring
end LocalHarmonicAnalysis.HarishChandraXi₂
end
end
section
open MeasureTheory Filter Topology
open Matrix hiding gram
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraXi₂
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {n : ℕ}
theorem halfModulus_pos (g : Sp n ℝ) : 0 < dhalf g := by
  rw [dhalf_eq]; exact Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (gram_pos j g) _
theorem halfModulus_mul_maximalCompact (g : Sp n ℝ) {k} (hk : k ∈ Kre n) : dhalf (g * k) = dhalf g := by simp only [dhalf_eq, gram_K _ _ hk]
theorem gram_left (j : Fin n) {p : Sp n ℝ} (h : ∀ i ≤ j, ∀ c, (∀ i' ≤ j, c ≠ .inr i') → p.val (.inr i) c = 0)
    (g : Sp n ℝ) : gram j (p * g) =
      (p.val.submatrix (fun i : {i // i ≤ j} => .inr i.1) fun i : {i // i ≤ j} => .inr i.1).det ^ 2 * gram j g := by
  have : lowerRowsUpTo j (p * g) = p.val.submatrix (fun i : {i // i ≤ j} => .inr i.1) (fun i : {i // i ≤ j} => .inr i.1) *
      lowerRowsUpTo j g := by
    ext i b
    simp only [lowerRowsUpTo, submatrix_apply, Submonoid.coe_mul, mul_apply, id]
    refine (Finset.sum_of_injOn (fun i : {i // i ≤ j} => (.inr i.1 : Fin n ⊕ Fin n))
      (fun a _ b _ e => Subtype.ext (Sum.inr_injective e)) (by simp) (fun c _ hc => ?_) fun _ _ => rfl).symm
    rw [h i i.2 c fun i' hi e => hc ⟨⟨i', hi⟩, by simp, e.symm⟩, zero_mul]
  rw [gram, this, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (lowerRowsUpTo j g), det_mul, det_mul, det_transpose,
    gram]; ring
theorem gram_N (j : Fin n) {x} (hx : x ∈ NN n) (g : Sp n ℝ) : gram j (x * g) = gram j g := by
  have r := mem_unipotentRadicalSp.1 hx
  rw [gram_left j fun i hi c hc => ?_, det_of_isLowerTriangular _ fun a b (h : a < b) => ?_,
    Finset.prod_eq_one fun a _ => by simp [r _ _ le_rfl]]
  · simp
  · have : (a.1 : ℕ) < b.1 := h
    rw [submatrix_apply, r _ _ (by simp only [wtB, Sum.elim_inr]; omega), one_apply_ne (by simp [h.ne, Subtype.coe_inj])]
  · rw [r _ _ ?_, one_apply_ne (hc i hi).symm]
    rcases c with c | c
    · simp [wtB]; omega
    · have : ¬ c ≤ j := fun e => hc c e rfl
      have : (i : ℕ) ≤ c := by omega
      simp [wtB]; omega
theorem halfModulus_unipotent_mul {x} (hx : x ∈ NN n) (g : Sp n ℝ) : dhalf (x * g) = dhalf g := by simp only [dhalf_eq, gram_N _ hx]
theorem gram_one (j : Fin n) : gram j (1 : Sp n ℝ) = 1 := by
  have := gram_left j (p := 1) (fun i hi c hc => one_apply_ne (hc i hi).symm) 1
  have e : lowerRowsUpTo j (1 : Sp n ℝ) * (lowerRowsUpTo j 1)ᵀ = 1 := by
    ext a b; simp [lowerRowsUpTo, mul_apply, one_apply, Subtype.coe_inj, eq_comm]
  rw [gram, e, det_one]
theorem gram_diag (j : Fin n) {p : Sp n ℝ} (h : p.val.IsDiag) (g) : gram j (p * g) = gram j p * gram j g := by
  have q : ∀ i ≤ j, ∀ c, (∀ i' ≤ j, c ≠ .inr i') → p.val (.inr i) c = 0 := fun i hi c hc => h (hc i hi).symm
  have := gram_left j q 1
  rw [mul_one, gram_one, mul_one] at this
  rw [gram_left j q, this]
theorem halfModulus_diagonal_mul {p : Sp n ℝ} (h : p.val.IsDiag) (g) : dhalf (p * g) = dhalf p * dhalf g := by
  simp only [dhalf_eq, gram_diag _ h, Real.mul_rpow (gram_pos _ _).le (gram_pos _ _).le, Finset.prod_mul_distrib]
theorem halfModulus_one : dhalf (1 : Sp n ℝ) = 1 := by simp [dhalf_eq, gram_one]
theorem isDiag_splitTorusElement (T : Fin n → ℝ) : (dgR T).val.IsDiag := by rw [WhittakerFunctionals.realDiagonalSp_val]; exact isDiag_diagonal _
theorem dhalf_dgR_eq_exp_rho (T : Fin n → ℝ) : dhalf (dgR T) = Real.exp (rho T) := by
  rw [HeightCountXiIntegral.modulusHalf_realDiagonalTorus, rho, AutomorphicComparison.weylVectorEval, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [← Real.exp_nat_mul, Nat.cast_sub i.2.le]
theorem halfModulus_splitTorusElement_mul (T : Fin n → ℝ) (g) : dhalf (dgR T * g) = Real.exp (rho T) * dhalf g := by rw [halfModulus_diagonal_mul (isDiag_splitTorusElement T), dhalf_dgR_eq_exp_rho]
theorem σ_inv (g : Sp n ℝ) : σR g⁻¹ = σR g := by rw [σR, mnorm_symplectic_inv, σR]
theorem σ_pos (g : Sp n ℝ) : 0 < σR g := one_pos.trans_le (HeightCountXiIntegral.one_le_σR g)
theorem σ_cont : Continuous (σR : Sp n ℝ → ℝ) := continuous_const.add
  ((continuous_const.add (mnorm_cont.comp continuous_subtype_val)).log fun g => by
    have := mnorm_nonneg' g.val; exact ne_of_gt (add_pos_of_pos_of_nonneg one_pos this))
theorem σ_add (x g : Sp n ℝ) : σR (x * g) ≤ Real.log (1 + 2 * n) + σR x + σR g := by
  have a := mnorm_nonneg' x.val
  have b := mnorm_nonneg' g.val
  have c := mnorm_nonneg' (x * g).val
  have := mnorm_mul_le x.val g.val
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at this
  have h : Real.log (1 + matrixEntrySupNorm (x * g).val) ≤ Real.log ((1 + 2 * n) * (1 + matrixEntrySupNorm x.val) * (1 + matrixEntrySupNorm g.val)) :=
    Real.log_le_log (by positivity) (by
      rw [Submonoid.coe_mul]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_nonneg a b, mul_nonneg this a, mul_nonneg this b, mul_nonneg this (mul_nonneg a b)])
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at h
  unfold σR; linarith
theorem σ_cpt {Ω : Set (Sp n ℝ)} (h : IsCompact Ω) : ∃ C, 1 ≤ C ∧ ∀ x ∈ Ω, ∀ g, σR (x * g) ≤ C * σR g ∧ σR (g * x) ≤ C * σR g := by
  obtain ⟨B, hB⟩ := h.bddAbove_image σ_cont.continuousOn
  have l : 0 ≤ Real.log (1 + 2 * n) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  refine ⟨1 + Real.log (1 + 2 * n) + |B|, by linarith [abs_nonneg B], fun x hx g => ?_⟩
  have := (hB ⟨x, hx, rfl⟩).trans (le_abs_self B)
  have := HeightCountXiIntegral.one_le_σR g
  constructor <;> nlinarith [σ_add x g, σ_add g x, abs_nonneg B]
theorem norm_le_σ (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ k ∈ Kre n, ∀ k' ∈ Kre n, ∀ H, ‖H‖ ≤ C * σR (k * dgR H * k') := by
  obtain ⟨C, c1, hC⟩ := σ_cpt (Kre_compact (n := n))
  refine ⟨C * C, by positivity, fun k hk k' hk' H => ?_⟩
  have h1 : ‖H‖ ≤ σR (dgR H) := (pi_norm_le_iff_of_nonneg (σ_pos _).le).2 fun i => by
    have q : ∀ a, wtL H a ≤ σR (dgR H) := fun a => by
      have := le_mnorm (dgR H).val a a
      rw [WhittakerFunctionals.realDiagonalSp_val, diagonal_apply_eq, Real.norm_of_nonneg (Real.exp_pos _).le, ← WhittakerFunctionals.realDiagonalSp_val] at this
      have h := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos (wtL H a)])).2 (this.trans (le_add_of_nonneg_left zero_le_one))
      unfold σR; linarith
    exact abs_le.2 ⟨neg_le.1 (q (.inr i)), q (.inl i)⟩
  have h2 := (hC _ (inv_mem hk) (k * dgR H)).1
  have h3 := (hC _ (inv_mem hk') (k * dgR H * k')).2
  rw [inv_mul_cancel_left] at h2; rw [mul_inv_cancel_right] at h3
  nlinarith
theorem gram_bd (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (j : Fin n) g, |Real.log (gram j g)| ≤ C * σR g := by
  obtain ⟨C, c0, hC⟩ := norm_le_σ n
  refine ⟨2 * n * C, by positivity, fun j g => ?_⟩
  obtain ⟨k, hk, k', hk', H, -, -, rfl⟩ := exists_cartan_kak_decomposition_Sp g
  have b : ∀ (H : Fin n → ℝ) a, Real.exp (-‖H‖) ≤ Real.exp (wtL H a) := fun H a => Real.exp_le_exp.2 (by
    rcases a with a | a
    · exact (abs_le.1 (norm_le_pi_norm H a)).1
    · exact neg_le_neg (abs_le.1 (norm_le_pi_norm H a)).2)
  have g1 : gram j k = 1 := by rw [← one_mul k, gram_K _ _ hk, gram_one]
  have h1 := pow_mul_gram_le_gram_mul_diagonal j k H (Real.exp_pos _).le (b H)
  have h2 := pow_mul_gram_le_gram_mul_diagonal j (k * dgR H) (-H) (Real.exp_pos _).le (b (-H))
  rw [mul_assoc k, ← realDiagonal_add, add_neg_cancel, realDiagonal_zero, mul_one, norm_neg] at h2
  rw [g1, ← Real.exp_add, ← Real.exp_nat_mul] at h1 h2
  have c : (Fintype.card {i : Fin n // i ≤ j} : ℝ) ≤ n := by
    exact_mod_cast (Fintype.card_subtype_le _).trans (Fintype.card_fin n).le
  have p := gram_pos j (k * dgR H)
  have h3 := Real.log_le_log (by positivity) h1
  have h4 := Real.log_le_log (by positivity) h2
  rw [mul_one, Real.log_exp] at h3
  rw [Real.log_mul (by positivity) p.ne', Real.log_exp, Real.log_one] at h4
  have := hC k hk k' hk' H
  have := mul_le_mul_of_nonneg_right c (norm_nonneg H)
  have : (n : ℝ) * ‖H‖ ≤ n * (C * σR (k * dgR H * k')) := by gcongr
  rw [gram_K _ _ hk', abs_le]; constructor <;> linarith
theorem quad {A B C T : ℝ} (hT : 0 < T) (h : ∀ t, 0 ≤ A * t ^ 2 + 2 * B * t + C) (hA : 0 ≤ A) :
    ∃ t0, |t0| ≤ 2 * T ∧ ∀ t, |t| ≤ T → C * (t - t0) ^ 2 ≤ 36 * T ^ 2 * (A * t ^ 2 + 2 * B * t + C) := by
  have hC : 0 ≤ C := by simpa using h 0
  have d : B ^ 2 ≤ A * C := by
    have := discrim_le_zero (a := A) (b := 2 * B) (c := C) fun t => by have := h t; nlinarith
    rw [discrim] at this; nlinarith
  by_cases k : |B| ≤ 2 * T * A ∧ 0 < A
  · obtain ⟨s, rfl⟩ : ∃ s, B = -(A * s) := ⟨-B / A, by field_simp [k.2.ne']⟩
    have s1 : |s| ≤ 2 * T := by
      have := k.1; rw [abs_neg, abs_mul, abs_of_pos k.2, mul_comm] at this; exact le_of_mul_le_mul_right this k.2
    refine ⟨s, s1, fun t ht => ?_⟩
    have D : 0 ≤ C - A * s ^ 2 := by have := h s; nlinarith
    have a1 : s ^ 2 ≤ (2 * T) ^ 2 := sq_le_sq' (abs_le.1 s1).1 (abs_le.1 s1).2
    have a2 : (t - s) ^ 2 ≤ (3 * T) ^ 2 := sq_le_sq' (by linarith [abs_le.1 s1, abs_le.1 ht]) (by linarith [abs_le.1 s1, abs_le.1 ht])
    have e : A * t ^ 2 + 2 * -(A * s) * t + C = A * (t - s) ^ 2 + (C - A * s ^ 2) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left a2 D, mul_le_mul_of_nonneg_left a1 (mul_nonneg hA (sq_nonneg (t - s))),
      mul_nonneg D (sq_nonneg T), mul_nonneg (mul_nonneg hA (sq_nonneg (t - s))) (sq_nonneg T)]
  · refine ⟨0, by simp; positivity, fun t ht => ?_⟩
    have t2 : t ^ 2 ≤ T ^ 2 := sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2
    have key : C ≤ 4 * (A * t ^ 2 + 2 * B * t + C) := by
      rcases hA.eq_or_lt with rfl | a
      · obtain rfl : B = 0 := by nlinarith [sq_nonneg B]
        linarith
      · have b : 2 * T * A < |B| := not_le.1 fun e => k ⟨e, a⟩
        have := h (2 * t)
        have bt : 2 * (A * t ^ 2) ≤ |B * t| := by
          rw [abs_mul, ← sq_abs t]; nlinarith [abs_nonneg t, mul_le_mul_of_nonneg_left ht (mul_nonneg a.le (abs_nonneg t))]
        by_cases z : t = 0
        · simp [z]; linarith
        have p : 0 < A * t ^ 2 := by positivity
        have d' : (B * t) ^ 2 ≤ A * t ^ 2 * C := by nlinarith [sq_nonneg t]
        rcases le_total 0 (B * t) with s | s
        · nlinarith
        · rw [abs_of_nonpos s] at bt
          nlinarith [mul_nonneg (sub_nonneg.2 bt) (sub_nonneg.2 bt), mul_nonneg (sub_nonneg.2 bt) p.le]
    nlinarith [h t, mul_le_mul_of_nonneg_left t2 hC, sq_nonneg T]
theorem inv_int {L e : ℝ} (hL : 0 < L) (he : 0 < e) : ∫ u in (-L)..L, (|u| + e)⁻¹ = 2 * Real.log ((L + e) / e) := by
  have c : Continuous fun u : ℝ => (|u| + e)⁻¹ := Continuous.inv₀ (by fun_prop) fun u => by positivity
  have a : ∫ u in (0 : ℝ)..L, (|u| + e)⁻¹ = Real.log ((L + e) / e) := by
    rw [intervalIntegral.integral_congr (g := fun u => (u + e)⁻¹) fun u hu => by
      rw [Set.uIcc_of_le hL.le] at hu; simp only [abs_of_nonneg hu.1],
      intervalIntegral.integral_comp_add_right (fun u => u⁻¹), zero_add, integral_inv_of_pos he (by linarith)]
  have b := intervalIntegral.integral_comp_neg (a := 0) (b := L) fun u : ℝ => (|u| + e)⁻¹
  simp only [abs_neg, neg_zero] at b
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ 0) (c.intervalIntegrable 0 _),
    ← b, a, two_mul]
theorem log_int {T m C : ℝ} (hT : 0 < T) (hm : 0 < m) (hC : 0 < C) {Q : ℝ → ℝ} {t0 : ℝ} (h0 : |t0| ≤ 2 * T)
    (h1 : ∀ t, |t| ≤ T → m ≤ Q t) (h2 : ∀ t, |t| ≤ T → C * (t - t0) ^ 2 ≤ 36 * T ^ 2 * Q t) :
    ∫⁻ t in Set.Icc (-T) T, ENNReal.ofReal (Q t ^ (-1 / 2 : ℝ)) ≤
      ENNReal.ofReal (C ^ (-1 / 2 : ℝ) * (24 * T * (1 + |Real.log (C / m)|))) := by
  set r := Real.sqrt (m / C)
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have c : Continuous fun t : ℝ => (|t - t0| + 6 * T * r)⁻¹ := Continuous.inv₀ (by fun_prop) fun u => by positivity
  have sC := Real.sqrt_pos.2 hC
  have e : ∀ x : ℝ, 0 < x → x ^ (-1 / 2 : ℝ) = (Real.sqrt x)⁻¹ := fun x hx => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le]; norm_num
  calc _ ≤ ∫⁻ t in Set.Icc (-T) T, ENNReal.ofReal (C ^ (-1 / 2 : ℝ) * (12 * T) * (|t - t0| + 6 * T * r)⁻¹) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal ?_
        have ht := abs_le.2 ht
        have q := hm.trans_le (h1 t ht)
        have sQ := Real.sqrt_pos.2 q
        have a1 : Real.sqrt C * r ≤ Real.sqrt (Q t) := by
          rw [← Real.sqrt_mul hC.le, mul_div_cancel₀ _ hC.ne']; exact Real.sqrt_le_sqrt (h1 t ht)
        have a2 : Real.sqrt C * |t - t0| ≤ 6 * T * Real.sqrt (Q t) := by
          refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
          rw [mul_pow, mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt q.le, sq_abs]; linarith [h2 t ht]
        rw [e _ q, e _ hC, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ sQ, mul_left_comm,
          le_inv_mul_iff₀ sC]
        nlinarith
    _ ≤ ∫⁻ t in Set.Ioc (-(3 * T) + t0) (3 * T + t0), ENNReal.ofReal (C ^ (-1 / 2 : ℝ) * (12 * T) * (|t - t0| + 6 * T * r)⁻¹) := by
        rw [← setLIntegral_congr (Ioc_ae_eq_Icc (a := -T))]
        exact lintegral_mono_set (Set.Ioc_subset_Ioc (by linarith [abs_le.1 h0]) (by linarith [abs_le.1 h0]))
    _ ≤ _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (f := fun t => C ^ (-1 / 2 : ℝ) * (12 * T) * (|t - t0| + 6 * T * r)⁻¹)
          ((continuous_const.mul c).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self) (.of_forall fun t => by positivity), ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right fun u => (|u| + 6 * T * r)⁻¹,
          add_sub_cancel_right, add_sub_cancel_right, inv_int (by positivity) (by positivity), mul_assoc]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have l : Real.log (C / m) = -(2 * Real.log r) := by
          rw [Real.log_sqrt (by positivity), ← inv_div, Real.log_inv]; ring
        have : Real.log ((3 * T + 6 * T * r) / (6 * T * r)) ≤ 1 + |Real.log r| := by
          rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, div_le_iff₀ (by positivity)]
          have a := Real.exp_one_gt_d9
          have b := Real.one_le_exp (abs_nonneg (Real.log r))
          have d : 1 ≤ Real.exp |Real.log r| * r := by
            have := Real.exp_le_exp.2 (neg_le_abs (Real.log r))
            rw [Real.exp_neg, Real.exp_log r0] at this
            rwa [← div_le_iff₀ r0, one_div]
          have := mul_pos hT r0
          nlinarith [mul_le_mul_of_nonneg_left b this.le, mul_le_mul_of_nonneg_left d hT.le,
            mul_pos this (Real.exp_pos |Real.log r|)]
        rw [l, abs_neg, abs_mul, abs_two]; nlinarith [abs_nonneg (Real.log r)]
end LocalHarmonicAnalysis.HarishChandraXi₂
end
end
