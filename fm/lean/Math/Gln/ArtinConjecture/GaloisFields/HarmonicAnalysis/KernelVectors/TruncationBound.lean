import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.KernelVectors.HermitianBlocks
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Complex Matrix
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
open ArtinGalois.BalanceStatements
namespace ArtinGaloisProofs.A6Kern

section tglob
variable {V : Type} [Fintype V] {G : V → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] [∀ v, CompactSpace (G v)]
  [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)] [∀ v, SecondCountableTopology (G v)]
  {μ : ∀ v, Measure (G v)} [∀ v, IsProbabilityMeasure (μ v)] {q : V → ℕ} {E : ∀ v, ℕ → Submodule ℂ (G v → ℂ)}
  {L L₂ : ℕ} {d d₂ : V → ℕ} {e : ∀ v, Fin (d v) → G v → ℂ} {j : ∀ v, Fin (d v) → ℕ}
  {ε : ∀ v, Fin (d₂ v) → G v → ℂ} {ι : ∀ v, Fin (d₂ v) → ℕ}

lemma norm_eq_re_of_nonneg {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.mp h
  rw [← Complex.re_add_im z, ← h2]; simp [abs_of_nonneg h1]

lemma kernel_exp (c : ∀ v, Fin (d v) → ℝ) (κ : ∀ v, G v → ℂ)
    (hk : ∀ v (x x' : G v), ((‖κ v (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) =
      ∑ m, ∑ m', KernelFormMatrix (μ v) (e v) (ε v) (c v) m m' * conj (ε v m x) * ε v m' x')
    (x x' : ∀ v, G v) :
    ((∏ v, ‖κ v ((x v)⁻¹ * x' v)‖ ^ 2 : ℝ) : ℂ) = ∑ p : (∀ v, Fin (d₂ v)) × (∀ v, Fin (d₂ v)),
      (∏ v, KernelFormMatrix (μ v) (e v) (ε v) (c v) (p.1 v) (p.2 v)) * conj (tb ε p.1 x) * tb ε p.2 x' := by
  rw [Complex.ofReal_prod]
  simp_rw [hk, Fintype.prod_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [tb, map_prod, ← Finset.prod_mul_distrib]

lemma Q_eq (c : ∀ v, Fin (d v) → ℝ) (κ : ∀ v, G v → ℂ)
    (hk : ∀ v (x x' : G v), ((‖κ v (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) =
      ∑ m, ∑ m', KernelFormMatrix (μ v) (e v) (ε v) (c v) m m' * conj (ε v m x) * ε v m' x')
    (hε : ∀ v m, Continuous (ε v m)) (h : (∀ v, G v) → ℂ) (hh : Continuous h) :
    ∫ x, h x * ∫ x', conj (h x') * ((∏ v, ‖κ v ((x v)⁻¹ * x' v)‖ ^ 2 : ℝ) : ℂ) ∂Measure.pi μ ∂Measure.pi μ =
      qf (fun v => KernelFormMatrix (μ v) (e v) (ε v) (c v)) (fun β => conj (∫ x, h x * conj (tb ε β x) ∂Measure.pi μ)) := by
  set hh' : (∀ v, Fin (d₂ v)) → ℂ := fun β => ∫ x, h x * conj (tb ε β x) ∂Measure.pi μ with hhd
  set HP : (∀ v, Fin (d₂ v)) × (∀ v, Fin (d₂ v)) → ℂ := fun p => ∏ v, KernelFormMatrix (μ v) (e v) (ε v) (c v) (p.1 v) (p.2 v) with hHP
  simp_rw [kernel_exp c κ hk]
  have htc := continuous_tb (G := G) hε
  have hinner : ∀ x, ∫ x', conj (h x') * ∑ p : (∀ v, Fin (d₂ v)) × (∀ v, Fin (d₂ v)),
      (∏ v, KernelFormMatrix (μ v) (e v) (ε v) (c v) (p.1 v) (p.2 v)) * conj (tb ε p.1 x) * tb ε p.2 x' ∂Measure.pi μ =
      ∑ p : (∀ v, Fin (d₂ v)) × (∀ v, Fin (d₂ v)), HP p * conj (tb ε p.1 x) * conj (hh' p.2) := by
    intro x
    have e1 : ∀ x', conj (h x') * ∑ p : (∀ v, Fin (d₂ v)) × (∀ v, Fin (d₂ v)),
        (∏ v, KernelFormMatrix (μ v) (e v) (ε v) (c v) (p.1 v) (p.2 v)) * conj (tb ε p.1 x) * tb ε p.2 x' =
        ∑ p : (∀ v, Fin (d₂ v)) × (∀ v, Fin (d₂ v)), (HP p * conj (tb ε p.1 x)) * (conj (h x') * tb ε p.2 x') := by
      intro x'; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by rw [hHP]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e1)]
    rw [integral_finsetSum _ (fun p _ => (integrable_of_continuous_compact₃ (show Continuous fun x' => conj (h x') * tb ε p.2 x' from
      (Complex.continuous_conj.comp hh).mul (htc p.2))).const_mul _)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul]; congr 1
    rw [hhd, ← integral_conj]; simp
  simp_rw [hinner]
  have e2 : ∀ x, h x * ∑ p : (∀ v, Fin (d₂ v)) × (∀ v, Fin (d₂ v)), HP p * conj (tb ε p.1 x) * conj (hh' p.2) =
      ∑ p : (∀ v, Fin (d₂ v)) × (∀ v, Fin (d₂ v)), (HP p * conj (hh' p.2)) * (h x * conj (tb ε p.1 x)) := by
    intro x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e2)]
  rw [integral_finsetSum _ (fun p _ => (integrable_of_continuous_compact₃ (show Continuous fun x => h x * conj (tb ε p.1 x) from
      hh.mul (Complex.continuous_conj.comp (htc p.1)))).const_mul _)]
  unfold qf
  rw [← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_const_mul]
  simp only [RCLike.star_def, Complex.conj_conj, hHP]
  simp only [hhd]; ring

lemma trunc_bound
    (hgb : ∀ v, IsGradedOrthonormalBasis (μ v) (E v) L (d v) (e v) (j v)) (hgb₂ : ∀ v, IsGradedOrthonormalBasis (μ v) (E v) L₂ (d₂ v) (ε v) (ι v)) (hL : 2 * L ≤ L₂)
    (hmul : ∀ v k k', ∀ f ∈ E v k, ∀ f' ∈ E v k', f * f' ∈ E v (k + k'))
    (hcj : ∀ v k, ∀ f ∈ E v k, star f ∈ E v k) (hzero : ∀ v, E v 0 = Submodule.span ℂ {1})
    (c : ∀ v, Fin (d v) → ℝ) (hc0 : ∀ v a, 0 ≤ c v a) (w : V → ℕ → ℝ) (hw : ∀ v a, c v a ^ 2 = w v (j v a))
    (κ : ∀ v, G v → ℂ) (hκ : ∀ v x x', κ v (x⁻¹ * x') = ∑ a, ((c v a : ℝ) : ℂ) * conj (e v a x) * e v a x')
    (hconv : ∀ v k, ∀ f ∈ E v k, (fun x => ∫ x', ((‖κ v (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) * f x' ∂μ v) ∈ E v k)
    (Λ : V → ℕ → ℝ) (hΛ0 : ∀ v, Λ v 0 = ∑ a, c v a ^ 2)
    (hbd : ∀ v m, 0 < m → 0 < Λ v m ∧ ∀ h : G v → ℂ, Continuous h → (∀ f ∈ E v (m - 1), ∫ x, h x * f x ∂μ v = 0) →
      ∫ x, ‖∫ x', ((‖κ v (x⁻¹ * x')‖ ^ 2 : ℝ) : ℂ) * h x' ∂μ v‖ ^ 2 ∂μ v ≤ Λ v m ^ 2 * ∫ x, ‖h x‖ ^ 2 ∂μ v)
    (h : (∀ v, G v) → ℂ) (hh : Continuous h) (Y₃ B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ β : ∀ v, Fin (d₂ v), Y₃ < len q ι β → ∏ v, Λ v (ι v (β v)) ≤ B)
    (horth : ∀ f ∈ BoundedLengthSpan q E Y₃, ∫ x, h x * f x ∂Measure.pi μ = 0) :
    ‖∫ x, h x * ∫ x', conj (h x') * ((∏ v, ‖κ v ((x v)⁻¹ * x' v)‖ ^ 2 : ℝ) : ℂ) ∂Measure.pi μ ∂Measure.pi μ‖ ≤
      B * ∫ x, ‖h x‖ ^ 2 ∂Measure.pi μ := by
  have hk := fun v => norm_sq_kernel_eq_hermitian_sum (hgb v) (hgb₂ v) hL (hmul v) (hcj v) (c v) (κ v) (hκ v)
  rw [Q_eq c κ hk (fun v m => (hgb₂ v).econt m) h hh]
  set hh' : (∀ v, Fin (d₂ v)) → ℂ := fun β => ∫ x, h x * conj (tb ε β x) ∂Measure.pi μ with hhd
  set Z : (∀ v, Fin (d₂ v)) → ℂ := fun β => conj (hh' β) with hZ
  set H : ∀ v, Fin (d₂ v) → Fin (d₂ v) → ℂ := fun v => KernelFormMatrix (μ v) (e v) (ε v) (c v) with hH
  have hΛnn : ∀ v m, 0 ≤ Λ v m := by
    intro v m; rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [hΛ0]; exact Finset.sum_nonneg fun a _ => sq_nonneg _
    · exact (hbd v m hm).1.le
  have hHpsd : ∀ v, (Matrix.of (H v)).PosSemidef := fun v => HH_posSemidef (c v) (hc0 v)
  have hDH : ∀ v, (Matrix.of fun x y => (if x = y then ((Λ v (ι v x) : ℝ) : ℂ) else 0) - H v x y).PosSemidef := fun v =>
    posSemidef_diagonal_sub_of_blocks (H v) (ι v) (Λ v) (fun a a' => hermitian_star_HH_swap (c v) a a')
      (fun a a' hne => HH_eq_zero_of_block_ne (hgb v) (hgb₂ v) hL (hmul v) (hcj v) (c v) (κ v) (hκ v) (hconv v) a a' hne)
      (fun m z hz => re_quadratic_form_HH_le (hgb v) (hgb₂ v) hL (hmul v) (hcj v) (c v) (κ v) (hκ v) (hconv v) (w v) (hw v) (hzero v)
        (Λ v) (hΛ0 v) (hbd v) m z hz)
  have hDpsd : ∀ v, (Matrix.of fun x y => if x = y then ((Λ v (ι v x) : ℝ) : ℂ) else 0).PosSemidef :=
    fun v => posSemidef_ite_diagonal (fun m => Λ v (ι v m)) (fun m => hΛnn v _)
  have hle := quadraticForm_le_of_posSemidef_sub H (fun v x y => if x = y then ((Λ v (ι v x) : ℝ) : ℂ) else 0) hHpsd hDH hDpsd Z
  have hnn : 0 ≤ qf H Z := by
    choose m u hu using fun v => exists_gram_of_posSemidef _ (hHpsd v)
    exact qf_nonneg_of_gram H m u (fun v a a' => by simpa using hu v a a') Z
  rw [qf_diagonal_eq_sum (fun v m => Λ v (ι v m))] at hle
  rw [norm_eq_re_of_nonneg hnn]
  have h1 : (qf H Z).re ≤ ∑ β, (∏ v, Λ v (ι v (β v))) * ‖Z β‖ ^ 2 := by
    have := (Complex.le_def.mp hle).1; rwa [Complex.ofReal_re] at this
  refine h1.trans ?_
  have h2 : ∀ β, (∏ v, Λ v (ι v (β v))) * ‖Z β‖ ^ 2 ≤ B * ‖hh' β‖ ^ 2 := by
    intro β
    have hZn : ‖Z β‖ = ‖hh' β‖ := Complex.norm_conj _
    rw [hZn]
    by_cases hlen : Y₃ < len q ι β
    · exact mul_le_mul_of_nonneg_right (hB β hlen) (sq_nonneg _)
    · have h0 : hh' β = 0 := by
        apply horth
        exact lenG_mono (not_lt.mp hlen) (conj_tensorBasis_mem_lenG (fun v a => ((hgb₂ v).deg a).2) hcj β)
      rw [h0]; simp
  refine (Finset.sum_le_sum fun β _ => h2 β).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hB0
  exact bessel (tb ε) (continuous_tb (fun v m => (hgb₂ v).econt m)) (tb_orthonormal (fun v a b => (hgb₂ v).orth a b)) h hh

end tglob

end ArtinGaloisProofs.A6Kern
