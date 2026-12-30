import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.SphericalSection
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.CompactIntegration
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.LaurentEntire
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LF
open AdelicSymplecticBasics

def Ent (r : ℂ → ℂ) : Prop := Differentiable ℂ r ∧ LocalFactorsTheory.BddStrips r
theorem Ent.mul {r r' : ℂ → ℂ} (h : Ent r) (h' : Ent r') : Ent fun s => r s * r' s := by
  refine ⟨h.1.mul h'.1, fun a b => ?_⟩
  obtain ⟨C, hC⟩ := h.2 a b
  obtain ⟨C', hC'⟩ := h'.2 a b
  refine ⟨C * C', fun s h1 h2 => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC s h1 h2) (hC' s h1 h2) (norm_nonneg _) ((norm_nonneg _).trans (hC s h1 h2))
theorem l1_ent {q : ℝ} (hq : 1 < q) {r : ℂ → ℂ} (h : LocalFactorsTheory.IsLaurentPolynomialInPower q r) : Ent r :=
  ⟨(LocalFactorsTheory.laurentEntire q r hq h).1, (LocalFactorsTheory.laurentEntire q r hq h).2.2⟩
theorem line {σ : Type} [Fintype σ] {q : ℝ} (hq : 1 < q) {G : (σ → ℂ) → ℂ} (h : LocalFactorsTheory.Laurent q G)
    (z : σ → ℂ) : LocalFactorsTheory.IsLaurentPolynomialInPower q fun s => G fun i => z i + s := by
  obtain ⟨P, N, hP⟩ := h
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
  have hc : (∏ i, (q : ℂ) ^ z i) ^ N ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => by simp [Complex.cpow_eq_zero_iff, q0])
  refine ⟨Polynomial.C ((∏ i, (q : ℂ) ^ z i) ^ N)⁻¹ *
    MvPolynomial.aeval (fun i => Polynomial.C ((q : ℂ) ^ z i) * Polynomial.X) P,
    Fintype.card σ * N, fun s => ?_⟩
  have e : LocalFactorsTheory.powerPoint q (fun i => z i + s) = fun i => (q : ℂ) ^ z i * (q : ℂ) ^ s := by
    funext i; simp [LocalFactorsTheory.powerPoint, Complex.cpow_add _ _ q0]
  have h1 := hP fun i => z i + s
  rw [e] at h1
  have h2 : Polynomial.eval ((q : ℂ) ^ s) (MvPolynomial.aeval
      (fun i => Polynomial.C ((q : ℂ) ^ z i) * Polynomial.X) P) =
      MvPolynomial.eval (fun i => (q : ℂ) ^ z i * (q : ℂ) ^ s) P := by
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    simp [MvPolynomial.coe_aeval_eq_eval]
  rw [Polynomial.eval_mul, Polynomial.eval_C, h2, ← h1, Finset.prod_mul_distrib, mul_pow]
  simp only [Finset.prod_const, Finset.card_univ, pow_mul]
  field_simp
theorem line_ent {σ : Type} [Fintype σ] {q : ℝ} (hq : 1 < q) {G : (σ → ℂ) → ℂ} (h : LocalFactorsTheory.Laurent q G)
    (z : σ → ℂ) : Ent fun s => G fun i => z i + s := l1_ent hq (line hq h z)
theorem eq_of_half {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (c X : ℝ)
    (hc : c ≠ 0) (h : ∀ s : ℂ, X < c * s.re → f s = g s) : f = g := by
  have o : IsOpen {s : ℂ | X < c * s.re} := isOpen_lt continuous_const (by fun_prop)
  have m : (((X + 1) / c : ℝ) : ℂ) ∈ {s : ℂ | X < c * s.re} := by
    simp only [Set.mem_setOf_eq, Complex.ofReal_re]; rw [mul_div_cancel₀ _ hc]; linarith
  exact AnalyticOnNhd.eq_of_eventuallyEq (hf.differentiableOn.analyticOnNhd isOpen_univ)
    (hg.differentiableOn.analyticOnNhd isOpen_univ) (Filter.eventually_of_mem (o.mem_nhds m) h)
theorem mul_ne {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (h1 : ∃ s, f s ≠ 0)
    (h2 : ∃ s, g s ≠ 0) : (fun s => f s * g s) ≠ 0 := fun h => by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (hf.differentiableOn.analyticOnNhd isOpen_univ)
    (hg.differentiableOn.analyticOnNhd isOpen_univ) (fun x _ => congrFun h x) isPreconnected_univ with a | a
  · exact hs (a s trivial)
  · exact ht (a t trivial)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem integrable_maximalCompact_of_smooth {f : Sp n (Fv F v) → ℂ} (hf : FSmooth f) (g) :
    Integrable (fun k : Kv n v => f (g * k.1)) (normalizedHaar (Kv n v) Set.univ) := by
  have : Continuous fun k : Kv n v => f (g * k.1) :=
    hf.isLocallyConstant.continuous.comp (continuous_const.mul continuous_subtype_val)
  exact this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem summable_iwasawa_terms_of_norm_lt_top {f : Sp n (Fv F v) → ℂ} (h : iwasawaLOneNorm n v f < ⊤) : Summable fun μ : Fin n → ℤ =>
    (δinv n v μ : ℂ) * ∫ k : Kv n v, f (mS (tμ n v μ) * k.1) ∂normalizedHaar (Kv n v) Set.univ := by
  refine Summable.of_enorm (ne_top_of_le_ne_top h.ne (ENNReal.tsum_le_tsum fun μ => ?_))
  rw [enorm_mul]
  gcongr
  · rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg (LC.δinv_pos μ).le]
  · exact enorm_integral_le_lintegral_enorm _
theorem iwasawaIntegral_mul (c : ℂ) (f : Sp n (Fv F v) → ℂ) : iwasawaIntegral n v (fun g => c * f g) = c * iwasawaIntegral n v f := by
  simp only [iwasawaIntegral, integral_const_mul, ← tsum_mul_left]
  exact tsum_congr fun μ => by ring
theorem iwasawaIntegral_sum {ι : Type} [Fintype ι] (c : ι → ℂ) (f : ι → Sp n (Fv F v) → ℂ) (hs : ∀ l, FSmooth (f l))
    (h : ∀ l, iwasawaLOneNorm n v (f l) < ⊤) :
    iwasawaIntegral n v (fun g => ∑ l, c l * f l g) = ∑ l, c l * iwasawaIntegral n v (f l) := by
  simp only [iwasawaIntegral, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun l _ => (summable_iwasawa_terms_of_norm_lt_top (h l)).mul_left (c l)]
  refine tsum_congr fun μ => ?_
  rw [integral_finsetSum _ fun l _ => (integrable_maximalCompact_of_smooth (hs l) _).const_mul (c l), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [integral_const_mul]; ring
variable {M : Mp n v ψ}
theorem fs_mul {W W' : Sp n (Fv F v) → ℂ} (h : FSmooth W) (h' : FSmooth W') :
    FSmooth fun g => W g * W' g := by
  refine smooth_of_eventually_rightTranslate_eq ?_
  filter_upwards [IsOpen.mem_nhds h (by simp), IsOpen.mem_nhds h' (by simp)] with j a b
  funext g
  exact congrArg₂ (· * ·) (congrFun a g) (congrFun b g)
theorem zeta_smul (W Φ) (c : ℂ) (f) : Zeta M W Φ (c • f) = c * Zeta M W Φ f := by
  rw [Zeta, Zeta, ← iwasawaIntegral_mul]
  congr 1; funext g; simp [wPhi]; ring
theorem zeta_sum (h21 : SectionIntegrandEquivariance M) {ι : Type} [Fintype ι] (c : ι → ℂ) {W} (hW : FSmooth W) (Φ)
    (f : ι → M.G → GL (Fin n) (Fv F v) → ℂ) (hf : ∀ l, IsSec M ⊤ 0 (f l))
    (h : ∀ l, iwasawaLOneNorm n v (fun g => W g * wPhi M Φ (f l) g) < ⊤) :
    Zeta M W Φ (∑ l, c l • f l) = ∑ l, c l * Zeta M W Φ (f l) := by
  simp only [Zeta]
  rw [← iwasawaIntegral_sum c _ (fun l => fs_mul hW (h21 _ _ _ Φ (hf l)).2.1) h]
  congr 1; funext g; simp [wPhi, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring
theorem zeta_rightTranslate (iw : IwasawaDecompositionMeasure n v) (h21 : SectionIntegrandEquivariance M) {𝒲} (h𝒲 : IsWhittakerModel₂ ψ 𝒲) {W} (hW : W ∈ 𝒲) (Φ) {f}
    (hf : IsSec M ⊤ 0 f) (hu : ∀ x u a, UniT u → f x (u * a) = (ψ (supA u.val) : ℂ) * f x a) (x : M.G)
    (h : iwasawaLOneNorm n v (fun g => rt (M.pr x)⁻¹ W g * wPhi M (M.ω x⁻¹ Φ) f g) < ⊤) :
    Zeta M W Φ (rt x f) = Zeta M (rt (M.pr x)⁻¹ W) (M.ω x⁻¹ Φ) f := by
  have m := h𝒲.1.1 (M.pr x)⁻¹ W hW
  have s := h21 _ _ _ (M.ω x⁻¹ Φ) hf
  have := (iw.1 _ (fs_mul (h𝒲.1.2.2.1 _ m) s.2.1).isLocallyConstant (fun y hy g => by
    rw [h𝒲.2 _ m y hy, s.2.2.2 hu y hy]
    have : (ψ (genericCharacterArg 2⁻¹ y) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    field_simp) (M.pr x)).2 h
  rw [Zeta, Zeta, ← this]
  congr 1; funext g
  obtain ⟨y, rfl⟩ := M.surj g
  have e := s.1 (y * x)
  rw [map_mul] at e
  simp only [rt]
  rw [e, weilWhittakerProduct_proj M Φ (f := rt x f) (fun y => by simp only [rt, mul_assoc, hf.2.1]), ← LA.ω_mul]
  simp [rt]
def untwistByDetPower (s : ℂ) (f : M.G → GL (Fin n) (Fv F v) → ℂ) : M.G → GL (Fin n) (Fv F v) → ℂ :=
  fun x a => ((‖a.val.det‖ : ℝ) : ℂ) ^ (-s) * f x a
theorem zeta_untwist (W Φ) (s : ℂ) (f) : Zeta M W Φ (untwistByDetPower s f) = Zeta M W Φ f := by
  simp [Zeta, wPhi, untwistByDetPower]
theorem isSection_untwist {P} {s : ℂ} {f} (hf : IsSec M ⊤ 0 f) (hP : ∀ x, untwistByDetPower s f x ∈ P) : IsSec M P s (untwistByDetPower s f) := by
  refine ⟨hP, fun x => ?_, fun a b x => ?_, ?_⟩
  · funext a; simp [untwistByDetPower, hf.2.1]
  · funext g
    simp only [untwistByDetPower, hf.2.2.1, Pi.smul_apply, rt, smul_eq_mul, LA.cpow_det_mul, zero_add,
      Complex.cpow_add _ _ (LA.ofReal_norm_det_ne_zero a), Complex.cpow_neg]
    have : ((‖a.val.det‖ : ℝ) : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, LA.det_ne]
    field_simp
  · refine LA.open_of_nhds M _ ?_
    filter_upwards [LA.ev_f M hf.2.2.2] with k hk x
    funext a; simp [untwistByDetPower, hk]
end SymplecticTransfer.LF
