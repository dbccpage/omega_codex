import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Spectrum.CuspFormClasses
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Voronoi.MellinInversion

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Arcs (FarRight FinOrder)
open GeneralLinearForms.Proofs₂.DeterminantNormTwist₂ (logNormDet_mul_eq_add₄ logNormDet_rational₄ logNormDet_unipotentBlock continuous_logNormDet₅)
open GeneralLinearForms.GodementJacquet.RapidDecayOnBands (lnd_dia_eq_natCast_mul_ln adelic_scalar_mul_comm)
open Classes (isFlatAutomorphic_sum nrm_le)
variable {n : ℕ}

namespace Mellin

lemma adelicScalarMatrix_val (z : (Ad ℚ)ˣ) : (blockScalarDiagonal n z : G ℚ n).val = z.val • 1 := by
  ext a b : 2; simp [blockScalarDiagonal, diagonal_apply, one_apply]
lemma scalar_mul_adelic (a b : (Ad ℚ)ˣ) : (blockScalarDiagonal n (a * b) : G ℚ n) = blockScalarDiagonal n a * blockScalarDiagonal n b := by
  ext1; simp [adelicScalarMatrix_val, smul_smul, mul_comm]
lemma continuous_scalar₂ : Continuous (blockScalarDiagonal n : (Ad ℚ)ˣ → G ℚ n) := Units.continuous_iff.2 ⟨by simp only [Function.comp_def, adelicScalarMatrix_val]; fun_prop, by
  have : ∀ z : (Ad ℚ)ˣ, (blockScalarDiagonal n z : G ℚ n)⁻¹.val = (z⁻¹).val • 1 := fun z => adelicScalarMatrix_val z⁻¹
  simp only [this]; exact Units.continuous_coe_inv.smul continuous_const⟩

lemma logNormDet_realScalar_mul (x : ℝ) (g : G ℚ n) : lnd (blockScalarDiagonal n (zr ℚ x) * g) = n * x + lnd g := by
  have L := adelic_analysis_logarithm_statement ℚ
  rw [logNormDet_mul_eq_add₄ L, lnd_dia_eq_natCast_mul_ln L, (L.zr x).1]

lemma slice_cont {X : Type} [TopologicalSpace X] {f : Fn n} (h : Continuous f) {a : X → ℝ} {b : X → G ℚ n} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => slice (a x) f (b x) := by
  have L := adelic_analysis_logarithm_statement ℚ
  exact h.comp ((continuous_scalar₂.comp (L.zr'.1.comp ((ha.sub ((continuous_logNormDet₅ L).comp hb)).div_const _))).mul hb)

lemma slice_self (f : Fn n) (g : G ℚ n) : slice (lnd g) f g = f g := by
  have e := (adelic_analysis_logarithm_statement ℚ).zr'.2 0 0
  rw [add_zero, left_eq_mul] at e
  have e' := scalar_mul_adelic (n := n) 1 1
  rw [mul_one, left_eq_mul] at e'
  rw [slice, sub_self, zero_div, e, e', one_mul]

lemma slice_left (t : ℝ) (f : Fn n) {y : G ℚ n} (hy : lnd y = 0) (g : G ℚ n) :
    slice t f (y * g) = f (y * (blockScalarDiagonal n (zr ℚ ((t - lnd g) / n)) * g)) := by
  rw [slice, logNormDet_mul_eq_add₄ (adelic_analysis_logarithm_statement ℚ), hy, zero_add, ← mul_assoc, adelic_scalar_mul_comm, mul_assoc]

lemma slice_isFlatAutomorphic_cuspidal (hn : 1 ≤ n) (t : ℝ) {f : Fn n} (h : Au f) (c : IsCuspidalFunction₂ f) : Fa (slice t f) ∧ IsCuspidalFunction₂ (slice t f) := by
  have L := adelic_analysis_logarithm_statement ℚ
  have inv : IsInvariantRationalUnipotentFromRow n (slice t f) := fun γ g q => (slice_left t f (logNormDet_rational₄ L γ) g).trans (h.inv γ _ q)
  obtain ⟨C, hC⟩ := h.bdd
  refine ⟨⟨⟨⟨slice_cont h.cont (a := fun _ => t) (b := fun g => g) continuous_const continuous_id', C, fun g => hC _⟩, inv⟩, fun x g => ?_⟩, inv, fun i h1 h2 g => ?_⟩
  · have : (n : ℝ) ≠ 0 := by positivity
    have e : (t - (n * x + lnd g)) / n + x = (t - lnd g) / n := by field_simp; ring
    rw [slice, slice, logNormDet_realScalar_mul, ← mul_assoc, ← scalar_mul_adelic, ← L.zr'.2, e]
  · simp only [slice_left t f (logNormDet_unipotentBlock L _)]
    exact c.2 i h1 h2 _

lemma slice_zero (hn : 1 ≤ n) {t u : ℝ} {f : Fn n} (h : ∀ g, f g ≠ 0 → |lnd g + t| ≤ 1) (g : G ℚ n) (h0 : slice u f g ≠ 0) : |u + t| ≤ 1 := by
  have : (n : ℝ) ≠ 0 := by positivity
  have e : n * ((u - lnd g) / n) + lnd g = u := by field_simp; ring
  have := h _ h0
  rwa [logNormDet_realScalar_mul, e] at this

lemma dense (H : HilbertSpaceProperties n) (C : ∀ σ : Class n, CuspidalClassProperties σ) (𝒯 : Set (Class n)) {f : Fn n} (hf : Fa f) (o : ∀ τ ∉ 𝒯, ∀ φ, τ.Has φ → ip f φ = 0)
    (F : Finset (Class n)) {φ : Class n → Fn n} (hφ : ∀ σ : Class n, σ.Has (φ σ)) {ε : ℝ} (h : nrm (f - ∑ σ ∈ F, φ σ) ≤ ε) :
    Fa (f - ∑ σ ∈ F with σ ∈ 𝒯, φ σ) ∧ nrm (f - ∑ σ ∈ F with σ ∈ 𝒯, φ σ) ≤ ε ∧ nrm (∑ σ ∈ F with σ ∈ 𝒯, φ σ) ≤ nrm f + ε := by
  obtain ⟨e, he⟩ := H.emb
  have s (F : Finset (Class n)) : Fa (∑ σ ∈ F, φ σ) := isFlatAutomorphic_sum F fun σ => (hφ σ).toFa
  have N (ψ) (h : Fa ψ) : nrm ψ = ‖e ψ‖ := (he 1 _ _ h h).2.2.2
  have sub (a b) (ha : Fa a) (hb : Fa b) : Fa (a - b) ∧ e (a - b) = e a - e b := by
    obtain ⟨h1, h2, -⟩ := he (-1) b a hb ha
    rw [neg_one_smul, neg_add_eq_sub] at h1
    rw [neg_one_smul, neg_one_smul, neg_add_eq_sub, neg_add_eq_sub] at h2
    exact ⟨h1, h2⟩
  have sum (F : Finset (Class n)) : e (∑ σ ∈ F, φ σ) = ∑ σ ∈ F, e (φ σ) := by
    induction F using Finset.induction_on with
    | empty => simpa using (sub f f hf hf).2
    | insert a F h ih =>
      have := (he 1 _ _ (hφ a).toFa (s F)).2.1
      rw [one_smul, one_smul] at this
      rw [Finset.sum_insert h, Finset.sum_insert h, this, ih]
  have orth : inner ℂ (∑ σ ∈ F with ¬σ ∈ 𝒯, e (φ σ)) (e f - ∑ σ ∈ F with σ ∈ 𝒯, e (φ σ)) = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    have hτ' := (Finset.mem_filter.1 hτ).2
    rw [inner_sub_right, ← (he 1 _ _ hf (hφ τ).toFa).2.2.1, o τ hτ' _ (hφ τ), inner_sum, Finset.sum_eq_zero, sub_zero]
    intro σ hσ
    rw [← (he 1 _ _ (hφ σ).toFa (hφ τ).toFa).2.2.1]
    exact (C σ).orth τ _ _ (fun e => hτ' (e ▸ (Finset.mem_filter.1 hσ).2)) (hφ σ) (hφ τ)
  rw [N _ (sub _ _ hf (s F)).1, (sub _ _ hf (s F)).2, sum, ← Finset.sum_filter_add_sum_filter_not F (· ∈ 𝒯), ← sub_sub, norm_sub_rev] at h
  refine ⟨(sub _ _ hf (s _)).1, ?_⟩
  rw [N _ (sub _ _ hf (s _)).1, (sub _ _ hf (s _)).2, N _ (s _), N _ hf, sum]
  generalize (∑ σ ∈ F with ¬σ ∈ 𝒯, e (φ σ)) = b at *
  generalize (∑ σ ∈ F with σ ∈ 𝒯, e (φ σ)) = a at *
  have k := norm_sub_sq (𝕜 := ℂ) b (e f - a)
  rw [orth, map_zero] at k
  have k' : ‖e f - a‖ ≤ ε := (le_of_sq_le_sq (by nlinarith [sq_nonneg ‖b‖]) (norm_nonneg _)).trans h
  exact ⟨k', by linarith [norm_sub_norm_le a (e f), norm_sub_rev a (e f)]⟩

lemma cpt (H : HilbertSpaceProperties n) {Ω : Set (G ℚ n)} (hΩ : IsCompact Ω) {w : Fn n} (hw : Continuous w) (g : G ℚ n) :
    ∃ D : ℝ, ∀ f, Fa f → ∀ ε > (0 : ℝ), nrm f ≤ ε → ‖∫ h in Ω, w h * f (g * h) ∂Measure.haar‖ ≤ D * ε := by
  obtain ⟨C, hC⟩ := H.cpt _ (hΩ.image (continuous_const_mul g))
  obtain ⟨W, hW⟩ := hΩ.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨|W| * ((Measure.haar : Measure (G ℚ n)).real Ω + |C|), fun f hf ε hε h => ?_⟩
  have h1 := hC f hf
  rw [(measurePreserving_mul_left Measure.haar g).setIntegral_image_emb (measurableEmbedding_mulLeft g)] at h1
  have i1 : IntegrableOn (fun _ : G ℚ n => ε) Ω Measure.haar := continuousOn_const.integrableOn_compact hΩ
  have i2 : IntegrableOn (fun h => ‖f (g * h)‖ ^ 2) Ω Measure.haar :=
    ((hf.cont.comp (continuous_const_mul g)).norm.pow 2).continuousOn.integrableOn_compact hΩ
  refine (norm_integral_le_of_norm_le (g := fun h => |W| * (ε + ‖f (g * h)‖ ^ 2 / ε)) ((i1.add (i2.div_const ε)).const_mul _)
    ((ae_restrict_mem hΩ.measurableSet).mono fun h hh => ?_)).trans ?_
  · rw [norm_mul]
    refine mul_le_mul ((hW h hh).trans (le_abs_self W)) ?_ (norm_nonneg _) (abs_nonneg W)
    rw [← sub_le_iff_le_add', le_div_iff₀ hε]
    nlinarith [sq_nonneg (‖f (g * h)‖ - ε), norm_nonneg (f (g * h))]
  · rw [integral_const_mul, integral_add i1 (i2.div_const ε), setIntegral_const, integral_div, smul_eq_mul, mul_assoc, add_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (abs_nonneg W)
    rw [div_le_iff₀ hε, mul_assoc, ← sq]
    exact h1.trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2) (sq_nonneg _) (abs_nonneg C))

lemma extend (hn : 1 ≤ n) (H : HilbertSpaceProperties n) (C : ∀ σ : Class n, CuspidalClassProperties σ) (Hd : St_dense) (𝒯 : Set (Class n)) {Ω : Set (G ℚ n)} (hΩ : IsCompact Ω)
    {w : Fn n} (hw : Continuous w) (g : G ℚ n) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (F : Finset (Class n)) (φ : Class n → Fn n), (∀ τ ∈ F, τ ∈ 𝒯) → (∀ τ : Class n, τ.Has (φ τ)) →
      ‖∫ h in Ω, w h * (∑ τ ∈ F, φ τ) (g * h) ∂Measure.haar‖ ≤ M * nrm (∑ τ ∈ F, φ τ))
    {f : Fn n} (hf : Fa f) (c : IsCuspidalFunction₂ f) (o : ∀ τ ∉ 𝒯, ∀ φ, τ.Has φ → ip f φ = 0) : ‖∫ h in Ω, w h * f (g * h) ∂Measure.haar‖ ≤ M * nrm f := by
  obtain ⟨D, hD⟩ := cpt H hΩ hw g
  have t : Tendsto (fun ε : ℝ => D * ε + M * (nrm f + ε)) (𝓝[>] 0) (𝓝 (D * 0 + M * (nrm f + 0))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero, zero_add] at t
  refine ge_of_tendsto t (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  obtain ⟨F, φ, hφ, hF⟩ := Hd n hn f hf c ε hε
  obtain ⟨h1, h2, h3⟩ := dense H C 𝒯 hf o F hφ hF
  have h4 := h (F.filter (· ∈ 𝒯)) φ (fun τ hτ => (Finset.mem_filter.1 hτ).2) hφ
  have s : Fa (∑ σ ∈ F with σ ∈ 𝒯, φ σ) := isFlatAutomorphic_sum _ fun σ => (hφ σ).toFa
  generalize (∑ σ ∈ F with σ ∈ 𝒯, φ σ) = a at *
  have i (ψ : Fn n) (hψ : Fa ψ) : IntegrableOn (fun h => w h * ψ (g * h)) Ω Measure.haar :=
    (hw.mul (hψ.cont.comp (continuous_const_mul g))).continuousOn.integrableOn_compact hΩ
  have e : ∫ h in Ω, w h * f (g * h) ∂Measure.haar = ∫ h in Ω, w h * (f - a) (g * h) ∂Measure.haar + ∫ h in Ω, w h * a (g * h) ∂Measure.haar := by
    rw [← integral_add (i _ h1) (i _ s)]
    congr 1; funext h; simp only [Pi.sub_apply]; ring
  rw [e]
  exact norm_add_le_of_le (hD _ h1 ε hε h2) (h4.trans (mul_le_mul_of_nonneg_left h3 hM))

lemma continuous_psi_lrow_dotProduct (y : Fin n → Ad ℚ) : Continuous fun h : G ℚ n => psi (lastRow₄ h ⬝ᵥ y) := by
  have : Continuous fun h : G ℚ n => lastRow₄ h := by
    unfold lastRow₄ lastEntry
    refine continuous_finsetSum _ fun a _ => ?_
    split_ifs
    · exact continuous_pi fun b => (Units.continuous_val (M := Matrix (Fin n) (Fin n) (Ad ℚ))).matrix_elem a b
    · exact continuous_const
  exact (adelic_analysis_additive_character ℚ).2.2.1.comp (this.dotProduct continuous_const)

lemma flat (hn : 1 ≤ n) {S K c} (ki : ∀ s : ℂ, n + 1 ≤ s.re → Integrable (fun h : G ℚ n => ker S K c h * cexp (s * lnd h)) Measure.haar)
    {η} (hη : Small η) (x : ℝ) (y : Fin n → Ad ℚ) (g : G ℚ n) {a : Fn n} (s : Fa a) {J : ℂ → ℂ} (hJ : FinOrder J) {A : ℕ} {M : ℝ}
    (hJ1 : FarRight fun s => J s = zeta S K c (twist y g a) (s + (n - 1) / 2)) (hJ2 : ∀ s : ℂ, s.re = 1 / 2 - A → ‖J s‖ ≤ M / (1 + ‖s‖) ^ 2) :
    ‖∫ h, η (-lnd h - x) * (ker S K c h * psi (lastRow₄ h ⬝ᵥ y)) * a (g * h) ∂Measure.haar‖ ≤
      |M| * (Real.exp |(n / 2 - A : ℝ)| * Real.exp ((n / 2 - A) * x)) / 2 := by
  obtain ⟨σ₀, hJ1⟩ := hJ1
  obtain ⟨B, hB⟩ := s.bdd
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : (0 : ℝ) ≤ A := A.cast_nonneg
  have cl : Continuous fun h : G ℚ n => -lnd h := (continuous_logNormDet₅ (adelic_analysis_logarithm_statement ℚ)).neg
  have ca : Continuous fun h : G ℚ n => a (g * h) := s.cont.comp (continuous_const_mul g)
  have ct : Continuous (twist y g a) := (continuous_psi_lrow_dotProduct y).mul ca
  have h1 : Integrable (fun h : G ℚ n => cexp (-((|σ₀| + n + 1 + (n - 1) / 2 : ℝ) : ℂ) * (-lnd h : ℝ)) * (ker S K c h * twist y g a h)) Measure.haar := by
    have := (ki ((|σ₀| + n + 1 + (n - 1) / 2 : ℝ) : ℂ) (by rw [ofReal_re]; linarith [abs_nonneg σ₀])).mul_bdd (c := B) ct.aestronglyMeasurable
      (.of_forall fun h => by rw [twist, norm_mul, (adelic_analysis_additive_character ℚ).2.1, one_mul]; exact hB _)
    refine this.congr (.of_forall fun h => ?_)
    simp only [ofReal_neg, neg_mul_neg, mul_assoc, mul_left_comm]
  have h2 (z : ℂ) (hz : z.re = |σ₀| + n + 1) :
      J z = ∫ h : G ℚ n, cexp (-(z + ((n - 1) / 2 : ℝ)) * (-lnd h : ℝ)) * (ker S K c h * twist y g a h) ∂Measure.haar := by
    have e : (((n - 1) / 2 : ℝ) : ℂ) = (n - 1) / 2 := by push_cast; rfl
    rw [hJ1 z (by linarith [le_abs_self σ₀]), zeta, e]
    simp only [ofReal_neg, neg_mul_neg, mul_assoc, mul_left_comm]
  have h3 (z : ℂ) (hz : z.re = 1 / 2 - A) : ‖J z‖ ≤ |M| * (1 + z.im ^ 2)⁻¹ := by
    have h3 : z.im ^ 2 ≤ ‖z‖ ^ 2 := by rw [← sq_abs]; gcongr; exact abs_im_le_norm z
    rw [← div_eq_mul_inv]
    exact (hJ2 z hz).trans (div_le_div₀ (abs_nonneg M) (le_abs_self M) (by positivity) (by nlinarith [norm_nonneg z]))
  have k := line hη cl.measurable (by linarith [abs_nonneg σ₀]) (abs_nonneg M) h1 hJ h2 h3 x
  have e : (1 / 2 - A : ℝ) + (n - 1) / 2 = n / 2 - A := by ring
  rw [e] at k
  simpa only [twist, mul_assoc] using k

end Mellin
open Mellin

theorem s_mellin (Hh : HilbertPeterssonConvolutionStatement) (Hc : St_class) (Hd : St_dense) (Hk : St_ker) : St_mellin := by
  rintro r hr S c 𝒯 hc ⟨C₀, hC₀, H⟩
  have L := adelic_analysis_logarithm_statement ℚ
  have cl : Continuous fun h : G ℚ r => -lnd h := (continuous_logNormDet₅ L).neg
  refine ⟨C₀, hC₀, fun K Ω R hΩ => (H K Ω R hΩ).mono ?_⟩
  rintro A ⟨C, hC⟩
  obtain ⟨kc, -, -, kΩ, ki⟩ := Hk r hr S K c hc
  obtain ⟨ρ, hρ⟩ := hΩ.exists_bound_of_continuousOn (continuous_logNormDet₅ L).continuousOn
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = r / 2 - A := ⟨_, rfl⟩
  refine ⟨|C| * (Real.exp |κ| * Real.exp (|κ| * (ρ + 1))) * √((slabMeasure r).real Set.univ), fun y hy g hg t f hf f1 f0 => ?_⟩
  have hden : 0 ≤ den S y := finprod_nonneg fun v => by split_ifs <;> positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = C₀ ^ rowOmega S y * den S y ^ ((r + 1) * A) := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; positivity
  obtain ⟨Ω₁, hΩ₁, kΩ₁⟩ := kΩ (-(lnd g + t + 2))
  have ck : Continuous fun h : G ℚ r => ker S K c h * psi (lastRow₄ h ⬝ᵥ y) := kc.mul (continuous_psi_lrow_dotProduct y)
  have c1 : Continuous fun p : G ℚ r × ℝ => slice (lnd g - p.2) f (g * p.1) :=
    slice_cont hf.1.cont (continuous_const.sub continuous_snd) (continuous_const.mul continuous_fst)
  have c2 (h : G ℚ r) : Continuous fun x : ℝ => slice (lnd g - x) f (g * h) :=
    slice_cont hf.1.cont (continuous_const.sub continuous_id') continuous_const
  have b1 (u : ℝ) (h : G ℚ r) : ‖slice u f h‖ ≤ 1 := f1 _
  have z (x : ℝ) (hx : x ∉ Set.Icc (lnd g + t - 1) (lnd g + t - 1 + 2)) (h : G ℚ r) : slice (lnd g - x) f (g * h) = 0 := by
    by_contra h0
    have := abs_le.1 (slice_zero hr f0 _ h0)
    exact hx ⟨by linarith [this.2], by linarith [this.1]⟩
  have sums (η : ℝ → ℂ) (hη : Mellin.Small η) (x : ℝ) (hx : x ≤ lnd g + t - 1 + 2) (F : Finset (Class r)) (φ : Class r → Fn r) (h1 : ∀ τ ∈ F, τ ∈ 𝒯) (h2 : ∀ τ : Class r, τ.Has (φ τ)) :
      ‖∫ h in Ω₁, η (-lnd h - x) * (ker S K c h * psi (lastRow₄ h ⬝ᵥ y)) * (∑ τ ∈ F, φ τ) (g * h) ∂Measure.haar‖ ≤
        |C| * P * (Real.exp |κ| * Real.exp (κ * x)) / 2 * nrm (∑ τ ∈ F, φ τ) := by
    obtain ⟨J, hJ, hJ1, hJ2⟩ := hC y hy g hg F φ fun τ hτ => ⟨h1 τ hτ, h2 τ⟩
    have k := flat hr ki hη x y g (isFlatAutomorphic_sum F fun σ => (h2 σ).toFa) hJ hJ1 hJ2
    generalize (∑ τ ∈ F, φ τ) = a at k ⊢
    have a0 : 0 ≤ nrm a := Real.sqrt_nonneg _
    rw [← hκ, mul_assoc C, ← hP, abs_mul, abs_mul, abs_of_nonneg P0, abs_of_nonneg a0] at k
    refine le_of_eq_of_le (congrArg _ (setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh => ?_)) (k.trans (le_of_eq (by ring)))
    by_contra h0
    have h3 := left_ne_zero_of_mul h0
    have h4 := abs_le.1 (hη.supp _ (left_ne_zero_of_mul h3))
    exact hh (kΩ₁ h (left_ne_zero_of_mul (right_ne_zero_of_mul h3)) (by linarith [h4.2]))
  have one (η : ℝ → ℂ) (hη : Mellin.Small η) (x : ℝ) (hx : x ∈ Set.Icc (lnd g + t - 1) (lnd g + t - 1 + 2)) :
      ‖∫ h in Ω₁, η (-lnd h - x) * (ker S K c h * psi (lastRow₄ h ⬝ᵥ y)) * slice (lnd g - x) f (g * h) ∂Measure.haar‖ ≤
        |C| * P * (Real.exp |κ| * (Real.exp (|κ| * (ρ + 1)) * Real.exp (κ * t))) / 2 * (√((slabMeasure r).real Set.univ) * 1) := by
    obtain ⟨a1, a2⟩ := slice_isFlatAutomorphic_cuspidal hr (lnd g - x) hf.1 hf.2.1
    have c3 : Continuous fun h : G ℚ r => η (-lnd h - x) := hη.sm.continuous.comp (cl.sub continuous_const)
    have c4 : Continuous fun h : G ℚ r => η (-lnd h - x) * (ker S K c h * psi (lastRow₄ h ⬝ᵥ y)) := c3.mul ck
    refine (extend hr (Hh r hr) (Hc r hr).1 Hd 𝒯 hΩ₁ c4 g (by positivity) (sums η hη x hx.2) a1 a2 (hf.2.2 _)).trans ?_
    have h1 : Real.exp (κ * x) ≤ Real.exp (|κ| * (ρ + 1)) * Real.exp (κ * t) := by
      rw [← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add, ← mul_sub]
      have h2 := abs_le.1 (hρ g hg)
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hx.1, h2.1], by linarith [hx.2, h2.2]⟩) (abs_nonneg κ)
    exact mul_le_mul (by gcongr) (nrm_le (Hh r hr) zero_le_one (b1 _)) (Real.sqrt_nonneg _) (by positivity)
  have key := slices (μ := (Measure.haar : Measure (G ℚ r)).restrict Ω₁) cl.measurable (ck.continuousOn.integrableOn_compact hΩ₁)
    (Φ := fun x h => slice (lnd g - x) f (g * h)) c1.measurable c2 (fun _ _ => b1 _ _) z one
  have e (h : G ℚ r) : slice (lnd g - -lnd h) f (g * h) = f (g * h) := by rw [sub_neg_eq_add, ← logNormDet_mul_eq_add₄ L, slice_self]
  simp only [e] at key
  have e' : ∫ h in Ω₁, ker S K c h * psi (lastRow₄ h ⬝ᵥ y) * f (g * h) ∂Measure.haar = zeta S K c (twist y g f) 0 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh => ?_).trans ?_
    · by_contra h0
      have h4 := abs_le.1 (f0 _ (right_ne_zero_of_mul h0))
      rw [logNormDet_mul_eq_add₄ L] at h4
      exact hh (kΩ₁ h (left_ne_zero_of_mul (left_ne_zero_of_mul h0)) (by linarith [h4.1]))
    · simp only [zeta, twist, zero_mul, exp_zero, mul_one, mul_assoc]
  rw [e'] at key
  refine key.trans (le_of_eq ?_)
  rw [← hκ, hP]; ring

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
