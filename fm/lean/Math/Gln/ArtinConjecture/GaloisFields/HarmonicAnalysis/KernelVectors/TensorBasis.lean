import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.KernelVectors.GradedBasis
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Complex Matrix
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
open ArtinGalois.BalanceStatements
namespace ArtinGaloisProofs.A6Kern

section bes
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {ν : Measure X} [IsFiniteMeasure ν]

lemma int_sum_mul {ι : Type} [Fintype ι] (f : ι → X → ℂ) (hf : ∀ i, Continuous (f i)) (c : ι → ℂ) :
    ∫ x, ∑ i, c i * f i x ∂ν = ∑ i, c i * ∫ x, f i x ∂ν := by
  rw [integral_finsetSum _ (fun i _ => integrable_of_continuous_compact₃ (show Continuous fun x => c i * f i x from continuous_const.mul (hf i)))]
  simp_rw [integral_const_mul]

lemma int_sum {ι : Type} [Fintype ι] (f : ι → X → ℂ) (hf : ∀ i, Continuous (f i)) :
    ∫ x, ∑ i, f i x ∂ν = ∑ i, ∫ x, f i x ∂ν :=
  integral_finsetSum _ (fun i _ => integrable_of_continuous_compact₃ (hf i))

lemma norm_integral_mul_le_mul_integral_norm_sq (Φ Ψ : X → ℂ) (hΦ : Continuous Φ) (hΨ : Continuous Ψ) (lam : ℝ) (hl : 0 < lam)
    (hb : ∫ x, ‖Ψ x‖ ^ 2 ∂ν ≤ lam ^ 2 * ∫ x, ‖Φ x‖ ^ 2 ∂ν) :
    ‖∫ x, Φ x * Ψ x ∂ν‖ ≤ lam * ∫ x, ‖Φ x‖ ^ 2 ∂ν := by
  have h1 : ‖∫ x, Φ x * Ψ x ∂ν‖ ≤ ∫ x, (lam / 2 * ‖Φ x‖ ^ 2 + 1 / (2 * lam) * ‖Ψ x‖ ^ 2) ∂ν := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
      (integrable_of_continuous_compact_real (by fun_prop)) (Filter.Eventually.of_forall fun x => ?_))
    simp only [norm_mul]
    rw [← sub_nonneg]
    have : lam / 2 * ‖Φ x‖ ^ 2 + 1 / (2 * lam) * ‖Ψ x‖ ^ 2 - ‖Φ x‖ * ‖Ψ x‖ = (lam * ‖Φ x‖ - ‖Ψ x‖) ^ 2 / (2 * lam) := by
      field_simp; ring
    rw [this]; positivity
  rw [integral_add (integrable_of_continuous_compact_real (by fun_prop)) (integrable_of_continuous_compact_real (by fun_prop)), integral_const_mul, integral_const_mul] at h1
  have h2 : 1 / (2 * lam) * ∫ x, ‖Ψ x‖ ^ 2 ∂ν ≤ 1 / (2 * lam) * (lam ^ 2 * ∫ x, ‖Φ x‖ ^ 2 ∂ν) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have h3 : 1 / (2 * lam) * (lam ^ 2 * ∫ x, ‖Φ x‖ ^ 2 ∂ν) = lam / 2 * ∫ x, ‖Φ x‖ ^ 2 ∂ν := by field_simp
  linarith

lemma continuous_mul_conj {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => f x * conj (g x) :=
  hf.mul (Complex.continuous_conj.comp hg)

lemma bessel {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → X → ℂ) (hb : ∀ i, Continuous (b i))
    (horth : ∀ i i', ∫ x, b i x * conj (b i' x) ∂ν = if i = i' then 1 else 0) (h : X → ℂ) (hh : Continuous h) :
    ∑ i, ‖∫ x, h x * conj (b i x) ∂ν‖ ^ 2 ≤ ∫ x, ‖h x‖ ^ 2 ∂ν := by
  set c : ι → ℂ := fun i => ∫ x, h x * conj (b i x) ∂ν with hc
  set F : X → ℂ := fun x => ∑ i, c i * b i x with hFd
  have hF : Continuous F := continuous_finsetSum _ fun i _ => continuous_const.mul (hb i)
  have e1 : ∫ x, h x * conj (F x) ∂ν = ∑ i, conj (c i) * c i := by
    have : ∀ x, h x * conj (F x) = ∑ i, conj (c i) * (h x * conj (b i x)) := by
      intro x; simp only [hFd, map_sum, map_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [this]; rw [int_sum_mul _ (fun i => continuous_mul_conj hh (hb i))]
  have e2 : ∫ x, F x * conj (h x) ∂ν = ∑ i, c i * conj (c i) := by
    have : ∀ x, F x * conj (h x) = ∑ i, c i * conj (h x * conj (b i x)) := by
      intro x; simp only [hFd, Finset.sum_mul, map_mul, Complex.conj_conj]; exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [this]
    rw [int_sum_mul (fun i x => conj (h x * conj (b i x))) (fun i => Complex.continuous_conj.comp (continuous_mul_conj hh (hb i)))]
    simp_rw [integral_conj]; rfl
  have e3a : ∀ i, ∫ x, b i x * conj (F x) ∂ν = conj (c i) := by
    intro i
    have : ∀ x, b i x * conj (F x) = ∑ i', conj (c i') * (b i x * conj (b i' x)) := by
      intro x; simp only [hFd, map_sum, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ => by ring
    simp_rw [this]
    rw [int_sum_mul (fun i' x => b i x * conj (b i' x)) (fun i' => continuous_mul_conj (hb i) (hb i'))]
    simp_rw [horth]; simp
  have e3 : ∫ x, F x * conj (F x) ∂ν = ∑ i, c i * conj (c i) := by
    have : ∀ x, F x * conj (F x) = ∑ i, c i * (b i x * conj (F x)) := by
      intro x; rw [hFd]; simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall this)]
    rw [int_sum_mul (fun i x => b i x * conj (F x)) (fun i => continuous_mul_conj (hb i) hF)]
    simp_rw [e3a]
  have e0 : ∫ x, ((‖h x - F x‖ ^ 2 : ℝ) : ℂ) ∂ν =
      ∫ x, h x * conj (h x) ∂ν - ∫ x, h x * conj (F x) ∂ν - ∫ x, F x * conj (h x) ∂ν + ∫ x, F x * conj (F x) ∂ν := by
    have : ∀ x, ((‖h x - F x‖ ^ 2 : ℝ) : ℂ) = h x * conj (h x) - h x * conj (F x) - F x * conj (h x) + F x * conj (F x) := by
      intro x; push_cast; rw [← Complex.mul_conj']; simp only [map_sub]; ring
    simp_rw [this]
    rw [integral_add (f := fun x => h x * conj (h x) - h x * conj (F x) - F x * conj (h x))
        (((integrable_of_continuous_compact₃ (continuous_mul_conj hh hh)).sub (integrable_of_continuous_compact₃ (continuous_mul_conj hh hF))).sub (integrable_of_continuous_compact₃ (continuous_mul_conj hF hh))) (integrable_of_continuous_compact₃ (continuous_mul_conj hF hF)),
      integral_sub (f := fun x => h x * conj (h x) - h x * conj (F x))
        ((integrable_of_continuous_compact₃ (continuous_mul_conj hh hh)).sub (integrable_of_continuous_compact₃ (continuous_mul_conj hh hF))) (integrable_of_continuous_compact₃ (continuous_mul_conj hF hh)),
      integral_sub (integrable_of_continuous_compact₃ (continuous_mul_conj hh hh)) (integrable_of_continuous_compact₃ (continuous_mul_conj hh hF))]
  have hnn : 0 ≤ ∫ x, ‖h x - F x‖ ^ 2 ∂ν := integral_nonneg fun x => by positivity
  have hre := congrArg Complex.re e0
  rw [integral_complex_ofReal, Complex.ofReal_re, e1, e2, e3] at hre
  have hhh : (∫ x, h x * conj (h x) ∂ν).re = ∫ x, ‖h x‖ ^ 2 ∂ν := by
    have : ∀ x, h x * conj (h x) = ((‖h x‖ ^ 2 : ℝ) : ℂ) := fun x => by rw [Complex.mul_conj']; push_cast; rfl
    simp_rw [this]; rw [integral_complex_ofReal, Complex.ofReal_re]
  have hs : ∀ i, (conj (c i) * c i).re = ‖c i‖ ^ 2 := fun i => by rw [Complex.conj_mul']; norm_cast
  have hs' : ∀ i, (c i * conj (c i)).re = ‖c i‖ ^ 2 := fun i => by rw [Complex.mul_conj']; norm_cast
  simp only [Complex.add_re, Complex.sub_re, Complex.re_sum, hs, hs', hhh] at hre
  linarith

end bes

section prod
variable {V : Type} [Fintype V] {G : V → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] [∀ v, CompactSpace (G v)]
  [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)] [∀ v, SecondCountableTopology (G v)]
  {μ : ∀ v, Measure (G v)} [∀ v, IsProbabilityMeasure (μ v)] {d : V → ℕ}

def tb (e : ∀ v, Fin (d v) → G v → ℂ) (α : ∀ v, Fin (d v)) (x : ∀ v, G v) : ℂ := ∏ v, e v (α v) (x v)

def len (q : V → ℕ) (j : ∀ v, Fin (d v) → ℕ) (α : ∀ v, Fin (d v)) : ℕ := ∏ v, q v ^ j v (α v)

lemma continuous_tb {e : ∀ v, Fin (d v) → G v → ℂ} (hc : ∀ v a, Continuous (e v a)) (α : ∀ v, Fin (d v)) :
    Continuous (tb e α) :=
  continuous_finsetProd _ fun v _ => (hc v (α v)).comp (continuous_apply v)

lemma tb_orthonormal {e : ∀ v, Fin (d v) → G v → ℂ}
    (horth : ∀ v a b, ∫ x, e v a x * conj (e v b x) ∂μ v = if a = b then 1 else 0) (α β : ∀ v, Fin (d v)) :
    ∫ x, tb e α x * conj (tb e β x) ∂Measure.pi μ = if α = β then 1 else 0 := by
  have : ∀ x, tb e α x * conj (tb e β x) = ∏ v, (e v (α v) (x v) * conj (e v (β v) (x v))) := by
    intro x; simp [tb, map_prod, Finset.prod_mul_distrib]
  simp_rw [this]
  rw [integral_fintype_prod_eq_prod (f := fun v y => e v (α v) y * conj (e v (β v) y))]
  simp_rw [horth]
  by_cases hab : α = β
  · subst hab; simp
  · obtain ⟨v, hv⟩ : ∃ v, α v ≠ β v := by
      by_contra hc; push Not at hc; exact hab (funext hc)
    rw [if_neg hab]; exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

variable {q : V → ℕ} {E : ∀ v, ℕ → Submodule ℂ (G v → ℂ)}

lemma lenG_mono {l l' : ℝ} (h : l ≤ l') : BoundedLengthSpan q E l ≤ BoundedLengthSpan q E l' := by
  unfold BoundedLengthSpan; refine Submodule.span_mono ?_
  rintro F ⟨j, f, hf, hl, rfl⟩; exact ⟨j, f, hf, hl.trans h, rfl⟩

lemma tensorBasis_mem_lenG {e : ∀ v, Fin (d v) → G v → ℂ} {j : ∀ v, Fin (d v) → ℕ} (hdeg : ∀ v a, e v a ∈ E v (j v a))
    (α : ∀ v, Fin (d v)) : tb e α ∈ BoundedLengthSpan q E (len q j α) :=
  Submodule.subset_span ⟨fun v => j v (α v), fun v => e v (α v), fun v => hdeg v (α v), le_refl _, rfl⟩

lemma conj_tensorBasis_mem_lenG {e : ∀ v, Fin (d v) → G v → ℂ} {j : ∀ v, Fin (d v) → ℕ} (hdeg : ∀ v a, e v a ∈ E v (j v a))
    (hcj : ∀ v k, ∀ f ∈ E v k, star f ∈ E v k) (α : ∀ v, Fin (d v)) :
    (fun x => conj (tb e α x)) ∈ BoundedLengthSpan q E (len q j α) :=
  Submodule.subset_span ⟨fun v => j v (α v), fun v => star (e v (α v)), fun v => hcj v _ _ (hdeg v (α v)), le_refl _,
    by funext x; simp [tb, map_prod]⟩

end prod

end ArtinGaloisProofs.A6Kern
