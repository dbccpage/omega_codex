import Mathlib
section
open scoped InnerProductSpace
open Filter Topology
noncomputable section
namespace TwistedTraceFormula
namespace S
section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}
def IsCommutingNormalFamily (N : Fin m → H →L[ℂ] H) : Prop := ∀ i j, N i * N j = N j * N i ∧ N i * star (N j) = star (N j) * N i
def JointApproxPointSpectrum₂ (N : Fin m → H →L[ℂ] H) : Set (Fin m → ℂ) :=
  {x | ∀ ε > 0, ∃ u : H, ‖u‖ = 1 ∧ ∑ i, ‖N i u - x i • u‖ < ε}
def CommutesWithFamily (N : Fin m → H →L[ℂ] H) (B : H →L[ℂ] H) : Prop :=
  ∀ i, B * N i = N i * B ∧ B * star (N i) = star (N i) * B
structure IsJointFunctionalCalculus (N : Fin m → H →L[ℂ] H) (Ψ : ((Fin m → ℂ) → ℂ) → H →L[ℂ] H) : Prop where
  coord : ∀ i, Ψ (fun x => x i) = N i
  one : Ψ 1 = 1
  add : ∀ f g, Continuous f → Continuous g → Ψ (f + g) = Ψ f + Ψ g
  mul : ∀ f g, Continuous f → Continuous g → Ψ (f * g) = Ψ f * Ψ g
  smul : ∀ (c : ℂ) f, Continuous f → Ψ (c • f) = c • Ψ f
  star : ∀ f, Continuous f → Ψ (star f) = star (Ψ f)
  norm : ∀ f, Continuous f → ∀ C, 0 ≤ C → (∀ x ∈ JointApproxPointSpectrum₂ N, ‖f x‖ ≤ C) → ‖Ψ f‖ ≤ C
  comm : ∀ B, CommutesWithFamily N B → ∀ f, Continuous f → B * Ψ f = Ψ f * B
def InSpectralSubspace (Ψ : ((Fin m → ℂ) → ℂ) → H →L[ℂ] H) (O : Set (Fin m → ℂ)) (v : H) : Prop :=
  ∃ f, Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ O ∧ Ψ f v = v
def IsHilbertSchmidt₂ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (J : K →L[ℂ] H) : Prop :=
  ∃ (ι : Type) (b : HilbertBasis ι ℂ K), Summable fun i => ‖J (b i)‖ ^ 2
end
def JointFunctionalCalculusExists : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (m : ℕ)
  (N : Fin m → H →L[ℂ] H), IsCommutingNormalFamily N → IsCompact (JointApproxPointSpectrum₂ N) ∧ (∀ x ∈ JointApproxPointSpectrum₂ N, ∀ i, ‖x i‖ ≤ ‖N i‖) ∧
    (Nontrivial H → (JointApproxPointSpectrum₂ N).Nonempty) ∧ ∃ Ψ, IsJointFunctionalCalculus N Ψ
def PartBd : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (m : ℕ)
  (N : Fin m → H →L[ℂ] H) Ψ, IsCommutingNormalFamily N → IsJointFunctionalCalculus N Ψ → ∀ A : H →L[ℂ] H, CommutesWithFamily N A → ∀ (r : ℕ)
  (O : Fin r → Set (Fin m → ℂ)) (c : ℝ), 0 ≤ c → (∀ j, IsOpen (O j)) → JointApproxPointSpectrum₂ N ⊆ ⋃ j, O j →
  (∀ j v, InSpectralSubspace Ψ (O j) v → ‖A v‖ ≤ c * ‖v‖) → ‖A‖ ≤ c
def GenEig : Prop := ∀ (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K] (m : ℕ)
  (N : Fin m → H →L[ℂ] H) (J : K →L[ℂ] H) (M : Fin m → K →L[ℂ] K), IsCommutingNormalFamily N → IsHilbertSchmidt₂ J → Dense (Set.range J) →
  (∀ i, (star (N i)).comp J = J.comp (M i)) → ∀ x ∈ JointApproxPointSpectrum₂ N, ∀ ε > 0, ∃ x' ∈ JointApproxPointSpectrum₂ N, ‖x' - x‖ < ε ∧
    ∃ f : K →L[ℂ] ℂ, f ≠ 0 ∧ (∀ c, J c = 0 → f c = 0) ∧ ∀ i c, f (M i c) = star (x' i) * f c
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open MeasureTheory Filter Topology
noncomputable section
namespace TwistedTraceFormula
namespace S
abbrev L2 (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (r : ℕ) := Lp (EuclideanSpace ℂ (Fin r)) 2 μ
def JSs {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {m : ℕ} (𝒞 : Submodule ℂ V)
    (K : Fin m → V →L[ℂ] V) : Set (Fin m → ℂ) :=
  {x | ∀ ε > 0, ∃ u ∈ 𝒞, ‖u‖ = 1 ∧ ∑ i, ‖K i u - x i • u‖ < ε}
def HasKer {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {r : ℕ} (A : L2 Y μ r →L[ℂ] L2 Y μ r)
    (a : Y → Y → Fin r → Fin r → ℂ) : Prop :=
  ∀ g : L2 Y μ r, ∀ᵐ y ∂μ, ∀ p, (A g : Y → EuclideanSpace ℂ (Fin r)) y p = ∫ y', ∑ q, a y y' p q * g y' q ∂μ
def KernelGeneralisedEigenfunction : Prop := ∀ (Y : Type) [MeasurableSpace Y] (μ : Measure Y) [SigmaFinite μ] (r m : ℕ)
  (𝒞 : Submodule ℂ (L2 Y μ r)) (K : Fin m → L2 Y μ r →L[ℂ] L2 Y μ r)
  (a : Fin m → Y → Y → Fin r → Fin r → ℂ) (i₀ : Fin m) (w : Y → ℝ) (C : ℝ), IsClosed (𝒞 : Set (L2 Y μ r)) → IsCommutingNormalFamily K →
  (∀ i c, c ∈ 𝒞 → K i c ∈ 𝒞) → (∀ i c, c ∈ 𝒞 → star (K i) c ∈ 𝒞) →
  (∀ i, HasKer (K i) (a i)) → (∀ i, Measurable fun p : Y × Y => a i p.1 p.2) → Measurable w → (∀ y, 0 < w y) →
  Integrable (fun p : Y × Y => w p.1 ^ 2 * ∑ k, ∑ l, ‖a i₀ p.1 p.2 k l‖ ^ 2) (μ.prod μ) →
  (∀ i y y', a i y y' ≠ 0 → w y' ≤ C * w y) →
  ∀ x ∈ JSs 𝒞 K, x i₀ ≠ 0 → ∀ ε > 0, ∃ x' ∈ JSs 𝒞 K, ‖x' - x‖ < ε ∧
    ∃ F : Y → Fin r → ℂ, Measurable F ∧ ¬ (F =ᵐ[μ] 0) ∧ Integrable (fun y => w y ^ 2 * ∑ k, ‖F y k‖ ^ 2) μ ∧
      (∀ i, ∀ᵐ y ∂μ, ∀ p, ∫ y', ∑ q, a i y y' p q * F y' q ∂μ = x' i * F y p) ∧
      ∀ g : L2 Y μ r, g ∈ 𝒞ᗮ → Integrable (fun y => (∑ k, ‖(g : Y → EuclideanSpace ℂ (Fin r)) y k‖ ^ 2) / w y ^ 2) μ →
        ∫ y, ∑ k, (starRingEnd ℂ) ((g : Y → EuclideanSpace ℂ (Fin r)) y k) * F y k ∂μ = 0
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open Filter Topology Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace OperatorRestriction
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def res (K : Submodule ℂ H) (A : H →L[ℂ] H) (hA : ∀ x ∈ K, A x ∈ K) : K →L[ℂ] K :=
  (A.comp K.subtypeL).codRestrict K (fun x => hA x x.2)

theorem res_apply (K : Submodule ℂ H) (A : H →L[ℂ] H) (hA : ∀ x ∈ K, A x ∈ K) (x : K) :
    (res K A hA x : H) = A x := rfl

theorem norm_res_le (K : Submodule ℂ H) (A : H →L[ℂ] H) (hA : ∀ x ∈ K, A x ∈ K) : ‖res K A hA‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    rw [← Submodule.norm_coe, res_apply, ← Submodule.norm_coe x]; exact A.le_opNorm x

theorem star_res (K : Submodule ℂ H) [CompleteSpace K] (A : H →L[ℂ] H) (hA : ∀ x ∈ K, A x ∈ K)
    (hA' : ∀ x ∈ K, star A x ∈ K) : star (res K A hA) = res K (star A) hA' := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [Submodule.coe_inner, Submodule.coe_inner, res_apply, res_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

theorem sa_res (K : Submodule ℂ H) [CompleteSpace K] {A : H →L[ℂ] H} (hs : IsSelfAdjoint A)
    (hA : ∀ x ∈ K, A x ∈ K) : IsSelfAdjoint (res K A hA) := by
  have h' : ∀ x ∈ K, star A x ∈ K := by rw [hs.star_eq]; exact hA
  unfold IsSelfAdjoint
  rw [star_res K A hA h']
  congr 1

theorem im_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E}
    (hA : IsSelfAdjoint A) {u : E} (hu : ‖u‖ = 1) (z : ℂ) : |z.im| ≤ ‖A u - z • u‖ := by
  have h1 : (⟪u, A u⟫_ℂ).im = 0 := by
    have h2 : starRingEnd ℂ ⟪u, A u⟫_ℂ = ⟪u, A u⟫_ℂ := by
      rw [inner_conj_symm]; exact hA.isSymmetric u u
    exact Complex.conj_eq_iff_im.1 h2
  have h3 : ⟪u, A u - z • u⟫_ℂ = ⟪u, A u⟫_ℂ - z := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]; simp
  have h4 : |z.im| = |(⟪u, A u - z • u⟫_ℂ).im| := by
    rw [h3, Complex.sub_im, h1, zero_sub, abs_neg]
  rw [h4]
  refine (Complex.abs_im_le_norm _).trans ?_
  refine (norm_inner_le_norm u _).trans ?_
  rw [hu, one_mul]

theorem re_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E}
    (hA : IsSelfAdjoint A) {u : E} (hu : ‖u‖ = 1) (z : ℂ) : ‖A u - (z.re : ℂ) • u‖ ≤ 2 * ‖A u - z • u‖ := by
  have : A u - (z.re : ℂ) • u = (A u - z • u) + ((z.im : ℂ) * Complex.I) • u := by
    have hz : ((z.re : ℂ)) = z - (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [hz, sub_smul]; abel
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hu, mul_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  linarith [im_le hA hu z]

section psi
variable {K : Submodule ℂ H} [CompleteSpace K] {m : ℕ} {N : Fin m → K →L[ℂ] K}
  {Ψ : ((Fin m → ℂ) → ℂ) → K →L[ℂ] K} {j : Fin m} {R : H →L[ℂ] H}

theorem cont_re (q : ℝ → ℝ) (hq : Continuous q) :
    Continuous fun y : Fin m → ℂ => ((q (y j).re : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (hq.comp (Complex.continuous_re.comp (continuous_apply j)))

theorem psi_re (hΨ : IsJointFunctionalCalculus N Ψ) (hsa : IsSelfAdjoint (N j)) : Ψ (fun y => ((y j).re : ℂ)) = N j := by
  have hc : Continuous fun y : Fin m → ℂ => y j := continuous_apply j
  have : (fun y : Fin m → ℂ => ((y j).re : ℂ)) = (1 / 2 : ℂ) • ((fun y => y j) + star (fun y => y j)) := by
    funext y; rw [Complex.re_eq_add_conj]; simp [Pi.star_apply]; ring
  have hs : Continuous (star (fun y : Fin m → ℂ => y j)) := continuous_star.comp hc
  rw [this, hΨ.smul _ _ (hc.add hs), hΨ.add _ _ hc hs, hΨ.star _ hc, hΨ.coord, hsa.star_eq, ← two_smul ℂ (N j), smul_smul]
  norm_num

theorem psi_poly (hΨ : IsJointFunctionalCalculus N Ψ) (hRK : ∀ x ∈ K, R x ∈ K) (hNj : N j = res K R hRK) (hR : IsSelfAdjoint R)
    (q : ℝ[X]) : ∀ v : K, (Ψ (fun y => ((q.eval (y j).re : ℝ) : ℂ)) v : H) = Polynomial.aeval R q (v : H) := by
  have hsa : IsSelfAdjoint (N j) := hNj ▸ sa_res K hR hRK
  induction q using Polynomial.induction_on with
  | C a =>
    intro v
    have : (fun y : Fin m → ℂ => ((eval (y j).re (Polynomial.C a) : ℝ) : ℂ)) = (a : ℂ) • 1 := by
      funext y; simp
    rw [this, hΨ.smul (a : ℂ) 1 continuous_const, hΨ.one]
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      Submodule.coe_smul, Complex.coe_smul]
  | add p q hp hq =>
    intro v
    have : (fun y : Fin m → ℂ => ((eval (y j).re (p + q) : ℝ) : ℂ)) =
        (fun y => ((eval (y j).re p : ℝ) : ℂ)) + (fun y => ((eval (y j).re q : ℝ) : ℂ)) := by
      funext y; simp
    rw [this, hΨ.add _ _ (cont_re _ p.continuous) (cont_re _ q.continuous), ContinuousLinearMap.add_apply,
      Submodule.coe_add, hp, hq, map_add, ContinuousLinearMap.add_apply]
  | monomial n a ih =>
    intro v
    have : (fun y : Fin m → ℂ => ((eval (y j).re (Polynomial.C a * X ^ (n + 1)) : ℝ) : ℂ)) =
        (fun y => ((eval (y j).re (Polynomial.C a * X ^ n) : ℝ) : ℂ)) * (fun y => ((y j).re : ℂ)) := by
      funext y; simp [pow_succ]; ring
    rw [this, hΨ.mul (fun y => ((eval (y j).re (Polynomial.C a * X ^ n) : ℝ) : ℂ)) (fun y => ((y j).re : ℂ))
      (cont_re _ (Polynomial.continuous _)) (cont_re _ continuous_id),
      psi_re hΨ hsa, ContinuousLinearMap.mul_apply, ih, hNj, res_apply, pow_succ, ← mul_assoc,
      map_mul (Polynomial.aeval R) (Polynomial.C a * X ^ n) X, Polynomial.aeval_X, ContinuousLinearMap.mul_apply]
end psi
end OperatorRestriction
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open Filter Topology Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace OperatorRestriction
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Submodule ℂ H} [CompleteSpace K] {m : ℕ} {N : Fin m → K →L[ℂ] K}
  {Ψ : ((Fin m → ℂ) → ℂ) → K →L[ℂ] K} {j : Fin m} {R : H →L[ℂ] H}

theorem psi_cfc (hΨ : IsJointFunctionalCalculus N Ψ) (hRK : ∀ x ∈ K, R x ∈ K) (hNj : N j = res K R hRK) (hR : IsSelfAdjoint R)
    (hJS : ∀ y ∈ JointApproxPointSpectrum₂ N, ‖y j‖ ≤ ‖N j‖) (g : ℝ → ℝ) (hg : Continuous g) (v : K) :
    (Ψ (fun y => ((g (y j).re : ℝ) : ℂ)) v : H) = cfc g R (v : H) := by
  set M := ‖R‖
  have hNM : ‖N j‖ ≤ M := hNj ▸ norm_res_le K R hRK
  have key : ∀ ε > 0, ‖(Ψ (fun y => ((g (y j).re : ℝ) : ℂ)) v : H) - cfc g R (v : H)‖ ≤ 2 * ε * ‖v‖ := by
    intro ε hε
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-M) M g hg.continuousOn ε hε
    have cg := cont_re (m := m) (j := j) g hg
    have cq := cont_re (m := m) (j := j) _ q.continuous
    have h1 : ‖(Ψ (fun y => ((g (y j).re : ℝ) : ℂ)) v : H) - Ψ (fun y => ((q.eval (y j).re : ℝ) : ℂ)) v‖ ≤
        ε * ‖v‖ := by
      rw [← Submodule.coe_sub, Submodule.norm_coe, ← ContinuousLinearMap.sub_apply]
      have hsub : Ψ (fun y => ((g (y j).re : ℝ) : ℂ)) - Ψ (fun y => ((q.eval (y j).re : ℝ) : ℂ)) =
          Ψ ((fun y => ((g (y j).re : ℝ) : ℂ)) + (-1 : ℂ) • (fun y => ((q.eval (y j).re : ℝ) : ℂ))) := by
        rw [hΨ.add _ _ cg (cq.const_smul _), hΨ.smul _ _ cq, neg_one_smul, sub_eq_add_neg]
      rw [hsub]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine hΨ.norm _ (cg.add (cq.const_smul _)) ε hε.le fun y hy => ?_
      have hy1 : |(y j).re| ≤ M := (Complex.abs_re_le_norm _).trans ((hJS y hy).trans hNM)
      have := hq (y j).re (abs_le.1 hy1)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, ← sub_eq_add_neg]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact this.le
    have h2 : (Ψ (fun y => ((q.eval (y j).re : ℝ) : ℂ)) v : H) = cfc (fun t => q.eval t) R (v : H) := by
      rw [psi_poly hΨ hRK hNj hR q v, cfc_polynomial q R hR]
    have h3 : ‖cfc g R (v : H) - cfc (fun t => q.eval t) R (v : H)‖ ≤ ε * ‖v‖ := by
      rw [← ContinuousLinearMap.sub_apply, ← cfc_sub g (fun t => q.eval t) R hg.continuousOn
        q.continuous.continuousOn, ← Submodule.norm_coe v]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine norm_cfc_le hε.le fun x hx => ?_
      have hx1 := spectrum.subset_closedBall_norm_mul R hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx1
      have hx2 : |x| ≤ M := by
        rw [← Real.norm_eq_abs]
        exact hx1.trans (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (hq x (abs_le.1 hx2)).le
    rw [h2] at h1
    calc _ ≤ ‖(Ψ (fun y => ((g (y j).re : ℝ) : ℂ)) v : H) - cfc (fun t => q.eval t) R (v : H)‖ +
          ‖cfc g R (v : H) - cfc (fun t => q.eval t) R (v : H)‖ := by
          rw [← norm_neg (cfc g R (v : H) - _)]
          refine (norm_add_le _ _).trans_eq' ?_
          congr 1; abel
      _ ≤ ε * ‖v‖ + ε * ‖v‖ := add_le_add h1 h3
      _ = 2 * ε * ‖v‖ := by ring
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hv : 0 < 2 * (‖v‖ + 1) := by positivity
  refine (key (ε / (2 * (‖v‖ + 1))) (div_pos hε hv)).trans ?_
  rw [zero_add, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hv]
  nlinarith [norm_nonneg v]
end OperatorRestriction
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace OperatorRestriction
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Submodule ℂ H} [CompleteSpace K] {m : ℕ}

theorem res_comm {A B : H →L[ℂ] H} (hA : ∀ x ∈ K, A x ∈ K) (hB : ∀ x ∈ K, B x ∈ K)
    (h : ∀ x ∈ K, A (B x) = B (A x)) : res K A hA * res K B hB = res K B hB * res K A hA := by
  ext x
  simp only [ContinuousLinearMap.mul_apply]
  rw [res_apply, res_apply, res_apply, res_apply]
  exact h x x.2

theorem commutingNormal_restrict_of_commute (G : Fin m → H →L[ℂ] H) (hG : ∀ j, ∀ x ∈ K, G j x ∈ K) (hG' : ∀ j, ∀ x ∈ K, star (G j) x ∈ K)
    (hc : ∀ j j', ∀ x ∈ K, G j (G j' x) = G j' (G j x) ∧ G j (star (G j') x) = star (G j') (G j x)) :
    IsCommutingNormalFamily (fun j => res K (G j) (hG j)) := by
  intro j j'
  refine ⟨res_comm _ _ fun x hx => (hc j j' x hx).1, ?_⟩
  rw [star_res K (G j') (hG j') (hG' j')]
  exact res_comm _ _ fun x hx => (hc j j' x hx).2

theorem cm_res (G : Fin m → H →L[ℂ] H) (hG : ∀ j, ∀ x ∈ K, G j x ∈ K) (hG' : ∀ j, ∀ x ∈ K, star (G j) x ∈ K)
    {A : H →L[ℂ] H} (hA : ∀ x ∈ K, A x ∈ K)
    (hc : ∀ j, ∀ x ∈ K, A (G j x) = G j (A x) ∧ A (star (G j) x) = star (G j) (A x)) :
    CommutesWithFamily (fun j => res K (G j) (hG j)) (res K A hA) := by
  intro j
  refine ⟨res_comm _ _ fun x hx => (hc j x hx).1, ?_⟩
  simp only
  rw [star_res K (G j) (hG j) (hG' j)]
  exact res_comm _ _ fun x hx => (hc j x hx).2
end OperatorRestriction
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace OperatorRestriction
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Submodule ℂ H} [CompleteSpace K] {m : ℕ} {N : Fin m → K →L[ℂ] K}
  {Ψ : ((Fin m → ℂ) → ℂ) → K →L[ℂ] K}

theorem cont_poly {Q : Type} (it : Q → Fin m) (P : MvPolynomial Q ℂ) :
    Continuous fun y : Fin m → ℂ => MvPolynomial.eval (fun q => y (it q)) P :=
  (MvPolynomial.continuous_eval P).comp (continuous_pi fun q => continuous_apply (it q))

theorem psi_mvpoly (hΨ : IsJointFunctionalCalculus N Ψ) {Q : Type} (it : Q → Fin m) (Top : MvPolynomial Q ℂ → H →L[ℂ] H)
    (hX : ∀ q (v : K), Top (MvPolynomial.X q) v = (N (it q) v : H))
    (hmul : ∀ P P', ∀ x ∈ K, Top (P * P') x = Top P (Top P' x))
    (hadd : ∀ P P', ∀ x ∈ K, Top (P + P') x = Top P x + Top P' x)
    (hC : ∀ a, ∀ x ∈ K, Top (MvPolynomial.C a) x = a • x) (P : MvPolynomial Q ℂ) :
    ∀ v : K, (Ψ (fun y => MvPolynomial.eval (fun q => y (it q)) P) v : H) = Top P v := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro v
    have : (fun y : Fin m → ℂ => MvPolynomial.eval (fun q => y (it q)) (MvPolynomial.C a)) = a • 1 := by
      funext y; simp
    rw [this, hΨ.smul a 1 continuous_const, hΨ.one, hC a v v.2]
    simp
  | add p q hp hq =>
    intro v
    have : (fun y : Fin m → ℂ => MvPolynomial.eval (fun q => y (it q)) (p + q)) =
        (fun y => MvPolynomial.eval (fun q => y (it q)) p) + (fun y => MvPolynomial.eval (fun q => y (it q)) q) := by
      funext y; simp
    rw [this, hΨ.add _ _ (cont_poly it p) (cont_poly it q), ContinuousLinearMap.add_apply, Submodule.coe_add,
      hp, hq, hadd p q v v.2]
  | mul_X p n ih =>
    intro v
    have : (fun y : Fin m → ℂ => MvPolynomial.eval (fun q => y (it q)) (p * MvPolynomial.X n)) =
        (fun y => MvPolynomial.eval (fun q => y (it q)) p) * (fun y => y (it n)) := by
      funext y; simp
    rw [this, hΨ.mul _ _ (cont_poly it p) (continuous_apply _), hΨ.coord, ContinuousLinearMap.mul_apply, ih,
      hmul p _ v v.2, hX n v]

theorem res_pow_apply (A : H →L[ℂ] H) (hA : ∀ x ∈ K, A x ∈ K) (a : ℕ) (v : K) :
    (((res K A hA) ^ a) v : H) = (A ^ a) v := by
  induction a generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ContinuousLinearMap.mul_apply, ih, res_apply,
      ContinuousLinearMap.mul_apply]

theorem res_prod_apply {I : Type} (L : I → H →L[ℂ] H) (hL : ∀ i, ∀ x ∈ K, L i x ∈ K) (a : ℕ) (l : List I)
    (v : K) : ((l.map fun i => res K (L i) (hL i) ^ a).prod v : H) = (l.map fun i => L i ^ a).prod v := by
  induction l generalizing v with
  | nil => simp
  | cons j l ih => rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply, res_pow_apply, ih,
      List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply]

theorem norm_eval_lt_on_jointApproxPointSpectrum {I Q : Type} [Fintype I] [Fintype Q] (ir : I → Fin m) (it : Q → Fin m)
    (hsum : ∀ c : Fin m → ℝ, ∑ j, c j = ∑ i, c (ir i) + ∑ q, c (it q))
    (R : I → H →L[ℂ] H) (T : Q → H →L[ℂ] H) (hNR : ∀ i (v : K), (N (ir i) v : H) = R i v)
    (hNT : ∀ q (v : K), (N (it q) v : H) = T q v) (hsa : ∀ i, IsSelfAdjoint (N (ir i)))
    (P : MvPolynomial Q ℂ) {r₁ δ₀ η : ℝ} (hδ : 0 < δ₀)
    (hloc : ∀ u ∈ K, ‖u‖ = 1 → ∀ (r : I → ℝ) (t : Q → ℂ), (∀ i, r₁ ≤ r i) →
      ∑ i, ‖R i u - (r i : ℂ) • u‖ + ∑ q, ‖T q u - t q • u‖ ≤ δ₀ → ‖MvPolynomial.eval t P‖ < η) :
    ∀ y ∈ JointApproxPointSpectrum₂ N, (∀ i, r₁ < (y (ir i)).re) → ‖MvPolynomial.eval (fun q => y (it q)) P‖ < η := by
  intro y hy hr
  obtain ⟨u, hu, hs⟩ := hy (δ₀ / 2) (by positivity)
  refine hloc u u.2 (by rw [Submodule.norm_coe]; exact hu) (fun i => (y (ir i)).re) (fun q => y (it q))
    (fun i => (hr i).le) ?_
  have h1 : ∀ i, ‖R i u - (((y (ir i)).re : ℝ) : ℂ) • (u : H)‖ ≤ 2 * ‖N (ir i) u - y (ir i) • u‖ := by
    intro i
    rw [← hNR, ← Submodule.coe_smul, ← Submodule.coe_sub, Submodule.norm_coe]
    exact re_le (hsa i) hu _
  have h2 : ∀ q, ‖T q u - y (it q) • (u : H)‖ = ‖N (it q) u - y (it q) • u‖ := by
    intro q
    rw [← hNT, ← Submodule.coe_smul, ← Submodule.coe_sub, Submodule.norm_coe]
  rw [hsum] at hs
  have h3 : ∑ i, ‖R i u - (((y (ir i)).re : ℝ) : ℂ) • (u : H)‖ ≤ ∑ i, 2 * ‖N (ir i) u - y (ir i) • u‖ :=
    Finset.sum_le_sum fun i _ => h1 i
  simp only [h2]
  have h4 : 0 ≤ ∑ q, ‖N (it q) u - y (it q) • u‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [← Finset.mul_sum] at h3
  linarith
end OperatorRestriction
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace OperatorRestriction
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}
  {N : Fin m → H →L[ℂ] H} {Ψ : ((Fin m → ℂ) → ℂ) → H →L[ℂ] H}

theorem psi_zero (hΨ : IsJointFunctionalCalculus N Ψ) : Ψ 0 = 0 := by
  have h := hΨ.smul 0 1 continuous_const
  rw [zero_smul, zero_smul] at h
  exact h

theorem psi_comm (hΨ : IsJointFunctionalCalculus N Ψ) {f g : (Fin m → ℂ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Ψ f * Ψ g = Ψ g * Ψ f := by
  rw [← hΨ.mul f g hf hg, ← hΨ.mul g f hg hf, mul_comm]

theorem cm_psi (hΨ : IsJointFunctionalCalculus N Ψ) {f : (Fin m → ℂ) → ℂ} (hf : Continuous f) : CommutesWithFamily N (Ψ f) := by
  intro i
  have hc : Continuous fun x : Fin m → ℂ => x i := continuous_apply i
  refine ⟨?_, ?_⟩
  · rw [← hΨ.coord i]; exact psi_comm hΨ hf hc
  · rw [← hΨ.coord i, ← hΨ.star _ hc]; exact psi_comm hΨ hf (continuous_star.comp hc)

theorem cm_mul {A B : H →L[ℂ] H} (hA : CommutesWithFamily N A) (hB : CommutesWithFamily N B) : CommutesWithFamily N (A * B) := by
  intro i
  refine ⟨?_, ?_⟩
  · rw [mul_assoc, (hB i).1, ← mul_assoc, (hA i).1, mul_assoc]
  · rw [mul_assoc, (hB i).2, ← mul_assoc, (hA i).2, mul_assoc]

theorem cm_one : CommutesWithFamily N (1 : H →L[ℂ] H) := fun i => by simp

theorem cm_pow {A : H →L[ℂ] H} (hA : CommutesWithFamily N A) (a : ℕ) : CommutesWithFamily N (A ^ a) := by
  induction a with
  | zero => rw [pow_zero]; exact cm_one
  | succ k ih => rw [pow_succ]; exact cm_mul ih hA

theorem cm_prod {I : Type} {L : I → H →L[ℂ] H} (hL : ∀ i, CommutesWithFamily N (L i)) (a : ℕ) (l : List I) :
    CommutesWithFamily N (l.map fun i => L i ^ a).prod := by
  induction l with
  | nil => simpa using cm_one
  | cons j l ih => rw [List.map_cons, List.prod_cons]; exact cm_mul (cm_pow (hL j) a) ih

theorem psi_fix (hΨ : IsJointFunctionalCalculus N Ψ) {f h : (Fin m → ℂ) → ℂ} (hf : Continuous f) (hh : Continuous h) (hhf : h * f = f)
    {v : H} (hv : Ψ f v = v) : Ψ h v = v := by
  conv_lhs => rw [← hv]
  rw [← ContinuousLinearMap.mul_apply, ← hΨ.mul h f hh hf, hhf, hv]

theorem pow_le_of {A : H →L[ℂ] H} {W : Set H} {ρ : ℝ} (hρ : 0 ≤ ρ) (hW : ∀ w ∈ W, A w ∈ W)
    (hA : ∀ w ∈ W, ‖A w‖ ≤ ρ * ‖w‖) (a : ℕ) : ∀ w ∈ W, ‖(A ^ a) w‖ ≤ ρ ^ a * ‖w‖ ∧ (A ^ a) w ∈ W := by
  induction a with
  | zero => intro w hw; simp [hw]
  | succ k ih =>
    intro w hw
    obtain ⟨h1, h2⟩ := ih w hw
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    refine ⟨(hA _ h2).trans ?_, hW _ h2⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hρ

theorem norm_pow_apply_le_of_norm_le_one {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) (a : ℕ) (w : H) : ‖(A ^ a) w‖ ≤ ‖w‖ := by
  have := (pow_le_of (A := A) (W := Set.univ) zero_le_one (fun _ _ => trivial)
    (fun w _ => (A.le_opNorm w).trans (by nlinarith [norm_nonneg w])) a) w trivial
  simpa using this.1

theorem norm_list_prod_pow_apply_le {I : Type} {L : I → H →L[ℂ] H} (hL : ∀ i, ‖L i‖ ≤ 1) (a : ℕ) (l : List I) (w : H) :
    ‖(l.map fun i => L i ^ a).prod w‖ ≤ ‖w‖ := by
  induction l generalizing w with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply]
    exact (norm_pow_apply_le_of_norm_le_one (hL j) a _).trans (ih w)

theorem pow_mem {A : H →L[ℂ] H} {W : Set H} (hW : ∀ w ∈ W, A w ∈ W) (a : ℕ) : ∀ w ∈ W, (A ^ a) w ∈ W := by
  induction a with
  | zero => intro w hw; simpa using hw
  | succ k ih => intro w hw; rw [pow_succ', ContinuousLinearMap.mul_apply]; exact hW _ (ih w hw)

theorem prod_mem {I : Type} {L : I → H →L[ℂ] H} {W : Set H} (hW : ∀ j, ∀ w ∈ W, L j w ∈ W) (a : ℕ)
    (l : List I) : ∀ w ∈ W, (l.map fun i => L i ^ a).prod w ∈ W := by
  induction l with
  | nil => intro w hw; simpa using hw
  | cons j l ih =>
    intro w hw; rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply]
    exact pow_mem (hW j) a _ (ih w hw)

theorem prod_contr {I : Type} {L : I → H →L[ℂ] H} (hL : ∀ i, ‖L i‖ ≤ 1) {W : Set H}
    (hW : ∀ j, ∀ w ∈ W, L j w ∈ W) {ρ : ℝ} (hρ : 0 ≤ ρ) {i : I} (hi : ∀ w ∈ W, ‖L i w‖ ≤ ρ * ‖w‖) (a : ℕ)
    (l : List I) (hil : i ∈ l) : ∀ w ∈ W, ‖(l.map fun i => L i ^ a).prod w‖ ≤ ρ ^ a * ‖w‖ := by
  induction l with
  | nil => simp at hil
  | cons j l ih =>
    intro w hw
    rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply]
    by_cases h : i ∈ l
    · exact (norm_pow_apply_le_of_norm_le_one (hL j) a _).trans (ih h w hw)
    · have hij : i = j := by simpa [h] using hil
      subst hij
      refine ((pow_le_of hρ (hW i) hi a _ (prod_mem hW a l w hw)).1).trans ?_
      exact mul_le_mul_of_nonneg_left (norm_list_prod_pow_apply_le hL a l w) (pow_nonneg hρ a)

theorem norm_functionalCalculus_le_of_inSpectralSubspace (hΨ : IsJointFunctionalCalculus N Ψ) {Ph : (Fin m → ℂ) → ℂ} (hPh : Continuous Ph) {O : Set (Fin m → ℂ)} (hO : IsOpen O)
    {η : ℝ} (hη : 0 ≤ η) (hPO : ∀ x ∈ O, ‖Ph x‖ < η) {v : H} (hv : InSpectralSubspace Ψ O v) : ‖Ψ Ph v‖ ≤ η * ‖v‖ := by
  obtain ⟨f, hfc, hfs, hfO, hfv⟩ := hv
  obtain ⟨φ, h1, h0, -, h01⟩ := exists_continuous_one_zero_of_isCompact hfs (isClosed_compl_iff.2 hO)
    (Set.disjoint_compl_right_iff_subset.2 hfO)
  set h : (Fin m → ℂ) → ℂ := fun x => Ph x * (φ x : ℂ) with hh
  have hhc : Continuous h := hPh.mul (Complex.continuous_ofReal.comp φ.continuous)
  have hhf : h * f = Ph * f := by
    funext x
    simp only [Pi.mul_apply, h]
    by_cases hx : x ∈ tsupport f
    · rw [h1 hx]; simp
    · have : f x = 0 := by
        by_contra hne; exact hx (subset_tsupport _ hne)
      simp [this]
  have key : Ψ h v = Ψ Ph v := by
    conv_lhs => rw [← hfv]
    rw [← ContinuousLinearMap.mul_apply, ← hΨ.mul _ _ hhc hfc, hhf, hΨ.mul _ _ hPh hfc,
      ContinuousLinearMap.mul_apply, hfv]
  rw [← key]
  refine ((Ψ h).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  refine hΨ.norm h hhc η hη fun x _ => ?_
  simp only [h, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hx : x ∈ O
  · have h2 := hPO x hx
    have h3 := h01 x
    have : |φ x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
    calc ‖Ph x‖ * |φ x| ≤ η * 1 := mul_le_mul h2.le this (abs_nonneg _) hη
      _ = η := mul_one η
  · have : φ x = 0 := h0 hx
    simp [this, hη]

theorem exists_cutoff_fixing_of_inSpectralSubspace (hΨ : IsJointFunctionalCalculus N Ψ) {i0 : Fin m} {θ : ℝ} {v : H} (hv : InSpectralSubspace Ψ {x | (x i0).re < θ} v) :
    ∃ f, Continuous f ∧ Ψ f v = v ∧ ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, g t ≠ 0 → t ≤ θ) ∧
      ∀ w, Ψ f w = w → Ψ (fun x => (g (x i0).re : ℂ)) w = w := by
  obtain ⟨f, hfc, hfs, hfO, hfv⟩ := hv
  refine ⟨f, hfc, hfv, ?_⟩
  have hre : Continuous fun x : Fin m → ℂ => (x i0).re := Complex.continuous_re.comp (continuous_apply i0)
  rcases (tsupport f).eq_empty_or_nonempty with he | hne
  · have hf0 : f = 0 := by
      funext x; by_contra hne; have := subset_tsupport f hne; rw [he] at this; exact this
    refine ⟨fun _ => 0, continuous_const, fun t ht => absurd rfl ht, fun w hw => ?_⟩
    have : w = 0 := by rw [← hw, hf0, psi_zero hΨ]; rfl
    simp [this]
  obtain ⟨x0, hx0, hmax⟩ := IsCompact.exists_isMaxOn hfs hne hre.continuousOn
  set M := (x0 i0).re
  have hM : M < θ := hfO hx0
  refine ⟨fun t => max 0 (min 1 ((θ - t) / (θ - M))), ?_, ?_, ?_⟩
  · exact continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const _))
  · intro t ht
    by_contra hlt
    rw [not_le] at hlt
    apply ht
    have : (θ - t) / (θ - M) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    exact max_eq_left ((min_le_right _ _).trans this.le)
  · intro w hw
    refine psi_fix hΨ hfc ?_ ?_ hw
    · exact Complex.continuous_ofReal.comp ((continuous_const.max (continuous_const.min
        ((continuous_const.sub continuous_id).div_const _))).comp hre)
    · funext x
      simp only [Pi.mul_apply]
      by_cases hx : x ∈ tsupport f
      · have hxM : (x i0).re ≤ M := hmax hx
        have : 1 ≤ (θ - (x i0).re) / (θ - M) := (one_le_div (by linarith)).2 (by linarith)
        rw [min_eq_left this, max_eq_right zero_le_one]; simp
      · have : f x = 0 := by
          by_contra hne; exact hx (subset_tsupport _ hne)
        simp [this]
end OperatorRestriction
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace OperatorRestriction
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}
  {N : Fin m → H →L[ℂ] H} {Ψ : ((Fin m → ℂ) → ℂ) → H →L[ℂ] H}

theorem core (hPB : PartBd) (hN : IsCommutingNormalFamily N) (hΨ : IsJointFunctionalCalculus N Ψ) {I : Type} [Fintype I] (ir : I → Fin m)
    {Ph : (Fin m → ℂ) → ℂ} (hPh : Continuous Ph) {η θ₀ θ ρ : ℝ} (hη : 0 < η) (hθ : θ₀ < θ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hloc : ∀ x ∈ JointApproxPointSpectrum₂ N, (∀ i, θ₀ < (x (ir i)).re) → ‖Ph x‖ < η)
    (L : I → H →L[ℂ] H) (hLc : ∀ i, CommutesWithFamily N (L i)) (hL1 : ∀ i, ‖L i‖ ≤ 1)
    (hcon : ∀ i (g : ℝ → ℝ), Continuous g → (∀ t, g t ≠ 0 → t ≤ θ) → ∀ v,
      ‖L i (Ψ (fun x => (g (x (ir i)).re : ℂ)) v)‖ ≤ ρ * ‖Ψ (fun x => (g (x (ir i)).re : ℂ)) v‖) :
    ∃ a : ℕ, ∀ l : List I, (∀ i, i ∈ l) → ‖(l.map fun i => L i ^ a).prod * Ψ Ph‖ ≤ η := by
  have hT0 : 0 < ‖Ψ Ph‖ + 1 := by positivity
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (div_pos hη hT0) hρ1
  have ha' : ρ ^ a * ‖Ψ Ph‖ ≤ η := by
    rw [lt_div_iff₀ hT0] at ha
    nlinarith [pow_nonneg hρ0 a]
  refine ⟨a, fun l hl => ?_⟩
  set O₀ : Set (Fin m → ℂ) := {x | ‖Ph x‖ < η} ∩ ⋂ i, {x | θ₀ < (x (ir i)).re} with hO₀
  let Oo : Option I → Set (Fin m → ℂ) := fun o => match o with
    | none => O₀
    | some i => {x | (x (ir i)).re < θ}
  let e := Fintype.equivFin (Option I)
  have hre : ∀ i : I, Continuous fun x : Fin m → ℂ => (x (ir i)).re := fun i =>
    Complex.continuous_re.comp (continuous_apply _)
  have hO0 : IsOpen O₀ := (isOpen_lt (continuous_norm.comp hPh) continuous_const).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hre i))
  refine hPB H m N Ψ hN hΨ _ (cm_mul (cm_prod hLc a l) (cm_psi hΨ hPh)) _ (fun j => Oo (e.symm j)) η hη.le
    ?_ ?_ ?_
  · intro j
    generalize e.symm j = o
    cases o with
    | none => exact hO0
    | some i => exact isOpen_lt (hre i) continuous_const
  · intro x hx
    by_cases h : ∃ i, (x (ir i)).re < θ
    · obtain ⟨i, hi⟩ := h
      exact Set.mem_iUnion.2 ⟨e (some i), by simpa [Oo] using hi⟩
    · push Not at h
      have h2 : ∀ i, θ₀ < (x (ir i)).re := fun i => lt_of_lt_of_le hθ (h i)
      refine Set.mem_iUnion.2 ⟨e none, ?_⟩
      simp only [Equiv.symm_apply_apply, Oo, hO₀]
      exact ⟨hloc x hx h2, Set.mem_iInter.2 h2⟩
  · intro j v hv
    generalize e.symm j = o at hv
    rw [ContinuousLinearMap.mul_apply]
    cases o with
    | none =>
      refine (norm_list_prod_pow_apply_le hL1 a l _).trans ?_
      exact norm_functionalCalculus_le_of_inSpectralSubspace hΨ hPh hO0 hη.le (fun x hx => hx.1) hv
    | some i =>
      obtain ⟨f, hfc, hfv, g, hg, hgθ, hfix⟩ := exists_cutoff_fixing_of_inSpectralSubspace hΨ hv
      have hW : ∀ j, ∀ w ∈ {w : H | Ψ f w = w}, L j w ∈ {w : H | Ψ f w = w} := by
        intro j w hw
        simp only [Set.mem_setOf_eq] at hw ⊢
        rw [← ContinuousLinearMap.mul_apply, ← hΨ.comm (L j) (hLc j) f hfc, ContinuousLinearMap.mul_apply, hw]
      have hTW : Ψ f (Ψ Ph v) = Ψ Ph v := by
        rw [← ContinuousLinearMap.mul_apply, psi_comm hΨ hfc hPh, ContinuousLinearMap.mul_apply, hfv]
      have hi : ∀ w ∈ {w : H | Ψ f w = w}, ‖L i w‖ ≤ ρ * ‖w‖ := by
        intro w hw
        have := hcon i g hg hgθ w
        rwa [hfix w hw] at this
      refine (prod_contr hL1 hW hρ0 hi a l (hl i) _ hTW).trans ?_
      calc ρ ^ a * ‖Ψ Ph v‖ ≤ ρ ^ a * (‖Ψ Ph‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((Ψ Ph).le_opNorm v) (pow_nonneg hρ0 a)
        _ ≤ η * ‖v‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ha' (norm_nonneg v)
end OperatorRestriction
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace OperatorRestriction
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem absMain (hJ : JointFunctionalCalculusExists) (hPB : PartBd) (K : Submodule ℂ H) [CompleteSpace K] {I Q : Type} [Fintype I]
    [Fintype Q] (R : I → H →L[ℂ] H) (T : Q → H →L[ℂ] H) (hR : ∀ i, IsSelfAdjoint (R i))
    (hRK : ∀ i, ∀ x ∈ K, R i x ∈ K) (hTK : ∀ q, ∀ x ∈ K, T q x ∈ K) (hTK' : ∀ q, ∀ x ∈ K, star (T q) x ∈ K)
    (hRR : ∀ i j, ∀ x ∈ K, R i (R j x) = R j (R i x))
    (hRT : ∀ i q, ∀ x ∈ K, R i (T q x) = T q (R i x) ∧ R i (star (T q) x) = star (T q) (R i x))
    (hTT : ∀ p q, ∀ x ∈ K, T p (T q x) = T q (T p x) ∧ T p (star (T q) x) = star (T q) (T p x))
    (Top : MvPolynomial Q ℂ → H →L[ℂ] H) (hX : ∀ q, Top (MvPolynomial.X q) = T q)
    (hmul : ∀ P P', ∀ x ∈ K, Top (P * P') x = Top P (Top P' x))
    (hadd : ∀ P P', ∀ x ∈ K, Top (P + P') x = Top P x + Top P' x)
    (hC : ∀ a, ∀ x ∈ K, Top (MvPolynomial.C a) x = a • x)
    (P : MvPolynomial Q ℂ) {r₁ δ₀ η θ ρ : ℝ} (hδ : 0 < δ₀) (hη : 0 < η) (hθ : r₁ < θ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1)
    (hloc : ∀ u ∈ K, ‖u‖ = 1 → ∀ (r : I → ℝ) (t : Q → ℂ), (∀ i, r₁ ≤ r i) →
      ∑ i, ‖R i u - (r i : ℂ) • u‖ + ∑ q, ‖T q u - t q • u‖ ≤ δ₀ → ‖MvPolynomial.eval t P‖ < η)
    (L : I → H →L[ℂ] H) (hLK : ∀ i, ∀ x ∈ K, L i x ∈ K) (hLR : ∀ i j, ∀ x ∈ K, L i (R j x) = R j (L i x))
    (hLT : ∀ i q, ∀ x ∈ K, L i (T q x) = T q (L i x) ∧ L i (star (T q) x) = star (T q) (L i x))
    (hL1 : ∀ i, ∀ x ∈ K, ‖L i x‖ ≤ ‖x‖)
    (hcon : ∀ i (g : ℝ → ℝ), Continuous g → (∀ t, g t ≠ 0 → t ≤ θ) → ∀ x ∈ K,
      ‖L i (cfc g (R i) x)‖ ≤ ρ * ‖cfc g (R i) x‖) :
    ∃ a : ℕ, (∀ x ∈ K, Top P x ∈ K) ∧ ∀ l : List I, (∀ i, i ∈ l) → ∀ x ∈ K, (l.map fun i => L i ^ a).prod (Top P x) ∈ K ∧
      ‖(l.map fun i => L i ^ a).prod (Top P x)‖ ≤ η * ‖x‖ := by
  classical
  let e := Fintype.equivFin (I ⊕ Q)
  let F : I ⊕ Q → H →L[ℂ] H := Sum.elim R T
  have hFs : ∀ s, ∀ x ∈ K, F s x ∈ K := by
    rintro (i | q)
    · exact hRK i
    · exact hTK q
  have hFs' : ∀ s, ∀ x ∈ K, star (F s) x ∈ K := by
    rintro (i | q)
    · simp only [F, Sum.elim_inl]; rw [(hR i).star_eq]; exact hRK i
    · exact hTK' q
  have hcs : ∀ s s', ∀ x ∈ K, F s (F s' x) = F s' (F s x) ∧ F s (star (F s') x) = star (F s') (F s x) := by
    rintro (i | p) (j | q) x hx <;> simp only [F, Sum.elim_inl, Sum.elim_inr]
    · rw [(hR j).star_eq]; exact ⟨hRR i j x hx, hRR i j x hx⟩
    · exact hRT i q x hx
    · rw [(hR j).star_eq]; exact ⟨(hRT j p x hx).1.symm, (hRT j p x hx).1.symm⟩
    · exact hTT p q x hx
  have hLs : ∀ i s, ∀ x ∈ K, L i (F s x) = F s (L i x) ∧ L i (star (F s) x) = star (F s) (L i x) := by
    rintro i (j | q) x hx <;> simp only [F, Sum.elim_inl, Sum.elim_inr]
    · rw [(hR j).star_eq]; exact ⟨hLR i j x hx, hLR i j x hx⟩
    · exact hLT i q x hx
  let G : Fin (Fintype.card (I ⊕ Q)) → H →L[ℂ] H := fun j => F (e.symm j)
  have hG : ∀ j, ∀ x ∈ K, G j x ∈ K := fun j => hFs _
  let N := fun j => res K (G j) (hG j)
  have hN : IsCommutingNormalFamily N := commutingNormal_restrict_of_commute G hG (fun j => hFs' _) (fun j j' => hcs _ _)
  obtain ⟨-, hJSb, -, Ψ, hΨ⟩ := hJ K _ N hN
  have hNR : ∀ i (v : K), (N (e (Sum.inl i)) v : H) = R i v := by
    intro i v; simp only [N, G, res_apply, Equiv.symm_apply_apply, F, Sum.elim_inl]
  have hNT : ∀ q (v : K), (N (e (Sum.inr q)) v : H) = T q v := by
    intro q v; simp only [N, G, res_apply, Equiv.symm_apply_apply, F, Sum.elim_inr]
  have hNRe : ∀ i, N (e (Sum.inl i)) = res K (R i) (hRK i) := fun i =>
    ContinuousLinearMap.ext fun v => Subtype.ext (by rw [hNR, res_apply])
  have hsa : ∀ i, IsSelfAdjoint (N (e (Sum.inl i))) := fun i => by rw [hNRe]; exact sa_res K (hR i) (hRK i)
  have hXv : ∀ q (v : K), Top (MvPolynomial.X q) v = (N (e (Sum.inr q)) v : H) := fun q v => by rw [hX, hNT]
  have hpm := psi_mvpoly hΨ (fun q => e (Sum.inr q)) Top hXv hmul hadd hC P
  have hTopK : ∀ x ∈ K, Top P x ∈ K := fun x hx => by rw [← hpm ⟨x, hx⟩]; exact Subtype.prop _
  have hsum : ∀ c : Fin (Fintype.card (I ⊕ Q)) → ℝ, ∑ j, c j = ∑ i, c (e (Sum.inl i)) + ∑ q, c (e (Sum.inr q)) := by
    intro c; rw [← e.sum_comp, Fintype.sum_sum_type]
  have hloc' := norm_eval_lt_on_jointApproxPointSpectrum (N := N) (fun i => e (Sum.inl i)) (fun q => e (Sum.inr q)) hsum R T hNR hNT hsa P hδ hloc
  have hLc : ∀ i, CommutesWithFamily N (res K (L i) (hLK i)) := fun i =>
    cm_res G hG (fun j => hFs' _) (hLK i) (fun j x hx => hLs i _ x hx)
  have hL1' : ∀ i, ‖res K (L i) (hLK i)‖ ≤ 1 := fun i =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul, ← Submodule.norm_coe, res_apply, ← Submodule.norm_coe v]; exact hL1 i v v.2
  have hcon' : ∀ i (g : ℝ → ℝ), Continuous g → (∀ t, g t ≠ 0 → t ≤ θ) → ∀ v,
      ‖res K (L i) (hLK i) (Ψ (fun x => (g (x (e (Sum.inl i))).re : ℂ)) v)‖ ≤
        ρ * ‖Ψ (fun x => (g (x (e (Sum.inl i))).re : ℂ)) v‖ := by
    intro i g hg hgθ v
    have hpc := psi_cfc hΨ (hRK i) (hNRe i) (hR i) (fun y hy => hJSb y hy _) g hg v
    rw [← Submodule.norm_coe, res_apply, hpc, ← Submodule.norm_coe (Ψ _ v), hpc]
    exact hcon i g hg hgθ v v.2
  obtain ⟨a, ha⟩ := core hPB hN hΨ (fun i => e (Sum.inl i)) (cont_poly (fun q => e (Sum.inr q)) P) hη hθ hρ0
    hρ1 hloc' (fun i => res K (L i) (hLK i)) hLc hL1' hcon'
  refine ⟨a, hTopK, fun l hl x hx => ?_⟩
  have key : (l.map fun i => L i ^ a).prod (Top P x) =
      ((((l.map fun i => res K (L i) (hLK i) ^ a).prod *
        Ψ (fun y => MvPolynomial.eval (fun q => y (e (Sum.inr q))) P)) ⟨x, hx⟩ : K) : H) := by
    rw [ContinuousLinearMap.mul_apply, res_prod_apply L hLK a l, hpm]
  rw [key]
  refine ⟨Subtype.prop _, ?_⟩
  rw [Submodule.norm_coe]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (ha l hl) (norm_nonneg _)
end OperatorRestriction
end S
end TwistedTraceFormula
end
end
section
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace JointFunctionalCalculus
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m : ℕ}

theorem norm_le_of_mem_jointApproxPointSpectrum {N : Fin m → H →L[ℂ] H} {x : Fin m → ℂ} (hx : x ∈ JointApproxPointSpectrum₂ N) (i : Fin m) :
    ‖x i‖ ≤ ‖N i‖ := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨u, hu, h⟩ := hx ε hε
  have h1 : ‖N i u - x i • u‖ ≤ ∑ j, ‖N j u - x j • u‖ :=
    Finset.single_le_sum (f := fun j => ‖N j u - x j • u‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ i)
  have h2 : ‖x i • u‖ ≤ ‖N i u‖ + ‖N i u - x i • u‖ := by
    have := norm_sub_le (N i u) (N i u - x i • u)
    simpa using this
  have h3 : ‖N i u‖ ≤ ‖N i‖ := by simpa [hu] using (N i).le_opNorm u
  rw [norm_smul, hu, mul_one] at h2
  linarith

theorem jointSpectrum_closed (N : Fin m → H →L[ℂ] H) : IsClosed (JointApproxPointSpectrum₂ N) := by
  refine isClosed_of_closure_subset fun x hx ε hε => ?_
  have hd : (0 : ℝ) < ε / (2 * (m + 1)) := by positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx _ hd
  obtain ⟨u, hu, h⟩ := hy (ε / 2) (by positivity)
  refine ⟨u, hu, ?_⟩
  have key : ∀ i, ‖N i u - x i • u‖ ≤ ‖N i u - y i • u‖ + ε / (2 * (m + 1)) := by
    intro i
    have e : N i u - x i • u = (N i u - y i • u) + (y i - x i) • u := by rw [sub_smul]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, hu, mul_one, ← dist_eq_norm]
    have := dist_le_pi_dist y x i
    rw [dist_comm] at hxy
    linarith
  have hm : (m : ℝ) * (ε / (2 * (m + 1))) ≤ ε / 2 := by
    rw [show (m : ℝ) * (ε / (2 * (m + 1))) = ε / 2 * (m / (m + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  calc ∑ i, ‖N i u - x i • u‖ ≤ ∑ i, (‖N i u - y i • u‖ + ε / (2 * (m + 1))) :=
        Finset.sum_le_sum fun i _ => key i
    _ = ∑ i, ‖N i u - y i • u‖ + m * (ε / (2 * (m + 1))) := by
        simp [Finset.sum_add_distrib]
    _ < ε := by linarith

theorem jointSpectrum_compact (N : Fin m → H →L[ℂ] H) : IsCompact (JointApproxPointSpectrum₂ N) := by
  refine Metric.isCompact_of_isClosed_isBounded (jointSpectrum_closed N) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨∑ i, ‖N i‖, fun x hx => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_le_of_mem_jointApproxPointSpectrum hx i).trans ?_
  exact Finset.single_le_sum (f := fun j => ‖N j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)

end JointFunctionalCalculus
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace JointFunctionalCalculus
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}

abbrev Alg (N : Fin m → H →L[ℂ] H) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  (StarAlgebra.adjoin ℂ (Set.range N)).topologicalClosure

theorem alg_isClosed (N : Fin m → H →L[ℂ] H) : IsClosed ((Alg N : Set (H →L[ℂ] H))) :=
  StarSubalgebra.isClosed_topologicalClosure _

instance algCStar (N : Fin m → H →L[ℂ] H) : CStarAlgebra (Alg N) :=
  StarSubalgebra.cstarAlgebra _ (h_closed := alg_isClosed N)

theorem adj_comm {N : Fin m → H →L[ℂ] H} (hN : IsCommutingNormalFamily N) (x y : StarAlgebra.adjoin ℂ (Set.range N)) :
    x * y = y * x := by
  have := StarAlgebra.isMulCommutative_adjoin ℂ (s := Set.range N)
    (by rintro _ ⟨i, rfl⟩; exact ⟨(hN i i).2.symm⟩)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact (hN i j).1)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact (hN i j).2)
  exact this.is_comm.comm x y

theorem alg_comm {N : Fin m → H →L[ℂ] H} (hN : IsCommutingNormalFamily N) (x y : Alg N) : x * y = y * x := by
  let _ := StarSubalgebra.commRingTopologicalClosure _ (adj_comm hN)
  exact mul_comm x y

instance algComm (N : Fin m → H →L[ℂ] H) [Fact (IsCommutingNormalFamily N)] : CommCStarAlgebra (Alg N) where
  mul_comm := alg_comm Fact.out

theorem mem_alg (N : Fin m → H →L[ℂ] H) (i : Fin m) : N i ∈ Alg N :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)

def gen (N : Fin m → H →L[ℂ] H) (i : Fin m) : Alg N := ⟨N i, mem_alg N i⟩

theorem comm_alg {N : Fin m → H →L[ℂ] H} {B : H →L[ℂ] H} (hB : CommutesWithFamily N B) (a : Alg N) :
    B * a = a * B := by
  have h1 : Alg N ≤ StarSubalgebra.centralizer ℂ {B} :=
    StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le (by
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
      rintro g rfl
      refine ⟨(hB i).1, ?_⟩
      have := congrArg star (hB i).2
      simp only [star_mul, star_star] at this
      exact this.symm)) (Set.isClosed_centralizer _)
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 (h1 a.2) B rfl).1

end JointFunctionalCalculus
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open RCLike
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace JointFunctionalCalculus
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}

def ShiftedOperator (N : Fin m → H →L[ℂ] H) (x : Fin m → ℂ) (i : Fin m) : H →L[ℂ] H :=
  N i - algebraMap ℂ _ (x i)

theorem shiftedOperator_apply (N : Fin m → H →L[ℂ] H) (x : Fin m → ℂ) (i : Fin m) (u : H) :
    ShiftedOperator N x i u = N i u - x i • u := by
  simp [ShiftedOperator, Algebra.algebraMap_eq_smul_one]

theorem t_inner (N : Fin m → H →L[ℂ] H) (x : Fin m → ℂ) (u : H) :
    re ⟪(∑ i, star (ShiftedOperator N x i) * ShiftedOperator N x i) u, u⟫_ℂ = ∑ i, ‖N i u - x i • u‖ ^ 2 := by
  simp only [ContinuousLinearMap.sum_apply, sum_inner, map_sum, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq, shiftedOperator_apply]

theorem t_sa (N : Fin m → H →L[ℂ] H) (x : Fin m → ℂ) :
    IsSelfAdjoint (∑ i, star (ShiftedOperator N x i) * ShiftedOperator N x i) :=
  isSelfAdjoint_sum _ fun i _ => IsSelfAdjoint.star_mul_self _

theorem mem_jointApproxPointSpectrum_of_zero_mem_spectrum {N : Fin m → H →L[ℂ] H} {x : Fin m → ℂ}
    (h0 : (0 : ℂ) ∈ spectrum ℂ (∑ i, star (ShiftedOperator N x i) * ShiftedOperator N x i)) : x ∈ JointApproxPointSpectrum₂ N := by
  by_contra hx
  simp only [JointApproxPointSpectrum₂, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_lt] at hx
  obtain ⟨ε, hε, hu⟩ := hx
  have hs : ∀ u : H, ε * ‖u‖ ≤ ∑ i, ‖N i u - x i • u‖ := by
    intro u
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have h1 := hu ((‖u‖⁻¹ : ℂ) • u) (by rw [norm_smul]; simp [hn.ne'])
    have e : ∀ i, ‖N i ((‖u‖⁻¹ : ℂ) • u) - x i • (‖u‖⁻¹ : ℂ) • u‖ = ‖u‖⁻¹ * ‖N i u - x i • u‖ := by
      intro i
      rw [map_smul, smul_comm (x i), ← smul_sub, norm_smul]
      simp
    simp only [e, ← Finset.mul_sum] at h1
    rw [le_inv_mul_iff₀ hn] at h1
    linarith
  have hq : ∀ u : H, (ε ^ 2 / (m + 1)) * ‖u‖ ^ 2 ≤ re ⟪(∑ i, star (ShiftedOperator N x i) * ShiftedOperator N x i) u, u⟫_ℂ := by
    intro u
    rw [t_inner]
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖N i u - x i • u‖)
    have h2 : (ε * ‖u‖) ^ 2 ≤ (∑ i, ‖N i u - x i • u‖) ^ 2 := pow_le_pow_left₀ (by positivity) (hs u) 2
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h3 : 0 ≤ ∑ i, ‖N i u - x i • u‖ ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [mul_pow] at h2
    nlinarith
  have hpos : algebraMap ℝ (H →L[ℂ] H) (ε ^ 2 / (m + 1)) ≤ ∑ i, star (ShiftedOperator N x i) * ShiftedOperator N x i := by
    rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨(t_sa N x).sub (IsSelfAdjoint.algebraMap _ (.all _)), fun u => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, IsScalarTower.algebraMap_apply ℝ ℂ,
      Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.sub_apply, inner_sub_left, map_sub,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    have := hq u
    have e : re ⟪((ε ^ 2 / (m + 1) : ℝ) : ℂ) • u, u⟫_ℂ = ε ^ 2 / (m + 1) * ‖u‖ ^ 2 := by
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
      simp
      norm_cast
      ring
    rw [Complex.coe_algebraMap, e]
    linarith
  have h0' : (0 : ℝ) ∈ spectrum ℝ (∑ i, star (ShiftedOperator N x i) * ShiftedOperator N x i) :=
    (spectrum.algebraMap_mem_iff ℂ).1 (by simpa using h0)
  have := (algebraMap_le_iff_le_spectrum (t_sa N x)).1 hpos 0 h0'
  have : 0 < ε ^ 2 / (m + 1) := by positivity
  linarith

end JointFunctionalCalculus
end S
end TwistedTraceFormula
end
end
section
open WeakDual
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace JointFunctionalCalculus
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}
variable (N : Fin m → H →L[ℂ] H) [Fact (IsCommutingNormalFamily N)]

def chiMap (χ : characterSpace ℂ (Alg N)) : Fin m → ℂ := fun i => χ (gen N i)

theorem chiMap_cont : Continuous (chiMap N) :=
  continuous_pi fun i => (gelfandTransform ℂ (Alg N) (gen N i)).continuous

theorem chi_mem (χ : characterSpace ℂ (Alg N)) : chiMap N χ ∈ JointApproxPointSpectrum₂ N := by
  apply mem_jointApproxPointSpectrum_of_zero_mem_spectrum
  let a : Alg N := ∑ i, star (gen N i - algebraMap ℂ _ (chiMap N χ i)) *
    (gen N i - algebraMap ℂ _ (chiMap N χ i))
  have ha : (a : H →L[ℂ] H) = ∑ i, star (ShiftedOperator N (chiMap N χ) i) * ShiftedOperator N (chiMap N χ) i := by
    simp [a, ShiftedOperator, gen]
  have hc : ∀ c : ℂ, χ (algebraMap ℂ (Alg N) c) = c := fun c => AlgHomClass.commutes χ c
  have hχ : χ a = 0 := by simp [a, map_sum, map_mul, map_star, map_sub, chiMap, hc]
  rw [← ha, ← StarSubalgebra.spectrum_eq (Alg N) (hS := alg_isClosed N), ← hχ]
  exact WeakDual.CharacterSpace.apply_mem_spectrum χ a

open scoped Classical in
def Psi (f : (Fin m → ℂ) → ℂ) : H →L[ℂ] H :=
  if hf : Continuous f then
    (((gelfandStarTransform (Alg N)).symm ⟨f ∘ chiMap N, hf.comp (chiMap_cont N)⟩ : Alg N) :
      H →L[ℂ] H)
  else 0

theorem psi_eq (f : (Fin m → ℂ) → ℂ) (hf : Continuous f) :
    Psi N f = (((gelfandStarTransform (Alg N)).symm ⟨f ∘ chiMap N, hf.comp (chiMap_cont N)⟩ :
      Alg N) : H →L[ℂ] H) := dif_pos hf

def cm (f : (Fin m → ℂ) → ℂ) (hf : Continuous f) : C(characterSpace ℂ (Alg N), ℂ) :=
  ⟨f ∘ chiMap N, hf.comp (chiMap_cont N)⟩

theorem psi_cm (f : (Fin m → ℂ) → ℂ) (hf : Continuous f) :
    Psi N f = (((gelfandStarTransform (Alg N)).symm (cm N f hf) : Alg N) : H →L[ℂ] H) :=
  psi_eq N f hf

theorem isJointFunctionalCalculus_psi : IsJointFunctionalCalculus N (Psi N) where
  coord i := by
    rw [psi_cm N _ (continuous_apply i)]
    have : cm N (fun x : Fin m → ℂ => x i) (continuous_apply i) =
        gelfandStarTransform (Alg N) (gen N i) := by
      ext χ; rfl
    rw [this, StarAlgEquiv.symm_apply_apply]; rfl
  one := by
    rw [psi_cm N 1 continuous_const]
    have : cm N 1 continuous_const = 1 := by ext χ; rfl
    rw [this, map_one]; rfl
  add f g hf hg := by
    have : cm N (f + g) (hf.add hg) = cm N f hf + cm N g hg := by ext χ; rfl
    simp only [psi_cm N _ (hf.add hg), psi_cm N _ hf, psi_cm N _ hg, this, map_add]
    rfl
  mul f g hf hg := by
    have : cm N (f * g) (hf.mul hg) = cm N f hf * cm N g hg := by ext χ; rfl
    simp only [psi_cm N _ (hf.mul hg), psi_cm N _ hf, psi_cm N _ hg, this, map_mul]
    rfl
  smul c f hf := by
    have : cm N (c • f) (hf.const_smul c) = c • cm N f hf := by ext χ; rfl
    simp only [psi_cm N _ (hf.const_smul c), psi_cm N _ hf, this, map_smul]
    rfl
  star f hf := by
    have hs : Continuous (star f) := hf.star
    have : cm N (star f) hs = star (cm N f hf) := by ext χ; rfl
    simp only [psi_cm N (star f) hs, psi_cm N _ hf, this, map_star]
    rfl
  norm f hf C hC hb := by
    rw [psi_cm N f hf]
    have h2 : gelfandTransform ℂ (Alg N) ((gelfandStarTransform (Alg N)).symm (cm N f hf)) =
        cm N f hf := (gelfandStarTransform (Alg N)).apply_symm_apply _
    have h1 : ‖gelfandTransform ℂ (Alg N) ((gelfandStarTransform (Alg N)).symm (cm N f hf))‖ =
        ‖(gelfandStarTransform (Alg N)).symm (cm N f hf)‖ :=
      (gelfandTransform_isometry (Alg N)).norm_map_of_map_zero (map_zero _) _
    have h3 : ‖cm N f hf‖ ≤ C := (ContinuousMap.norm_le _ hC).2 fun χ => hb _ (chi_mem N χ)
    calc ‖(((gelfandStarTransform (Alg N)).symm (cm N f hf) : Alg N) : H →L[ℂ] H)‖
        = ‖(gelfandStarTransform (Alg N)).symm (cm N f hf)‖ := rfl
      _ = ‖cm N f hf‖ := h1.symm.trans (congrArg norm h2)
      _ ≤ C := h3
  comm B hB f hf := by
    rw [psi_eq N f hf]
    exact comm_alg hB _

end JointFunctionalCalculus

theorem jointFunctionalCalculusExists_holds : JointFunctionalCalculusExists := by
  intro H _ _ _ m N hN
  have : Fact (IsCommutingNormalFamily N) := ⟨hN⟩
  refine ⟨JointFunctionalCalculus.jointSpectrum_compact N, fun x hx i => JointFunctionalCalculus.norm_le_of_mem_jointApproxPointSpectrum hx i, fun _ => ?_, JointFunctionalCalculus.Psi N, JointFunctionalCalculus.isJointFunctionalCalculus_psi N⟩
  obtain ⟨z, hz⟩ := spectrum.nonempty (1 : JointFunctionalCalculus.Alg N)
  obtain ⟨χ, -⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.1 hz
  exact ⟨_, JointFunctionalCalculus.chi_mem N χ⟩

end S
end TwistedTraceFormula

end
end
section
open scoped InnerProductSpace
open Filter Topology Set
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace JointSpectrumPartition
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}

theorem norm_le_add_one_of_mem_jointApproxPointSpectrum (N : Fin m → H →L[ℂ] H) {x : Fin m → ℂ} (hx : x ∈ JointApproxPointSpectrum₂ N) (i : Fin m) :
    ‖x i‖ ≤ ‖N i‖ + 1 := by
  obtain ⟨u, hu, h⟩ := hx 1 one_pos
  have h1 : ‖N i u - x i • u‖ ≤ ∑ i, ‖N i u - x i • u‖ :=
    Finset.single_le_sum (f := fun i => ‖N i u - x i • u‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  have h2 : ‖N i u‖ ≤ ‖N i‖ := by simpa [hu] using (N i).le_opNorm u
  have h3 : ‖x i • u‖ = ‖x i‖ := by simp [norm_smul, hu]
  have h4 : ‖x i • u‖ ≤ ‖N i u‖ + ‖N i u - x i • u‖ := by
    have := norm_sub_le (N i u) (N i u - x i • u)
    simpa using this
  linarith

theorem jointSpectrum_closed (N : Fin m → H →L[ℂ] H) : IsClosed (JointApproxPointSpectrum₂ N) := by
  refine isClosed_of_closure_subset fun x hx ε hε => ?_
  have hδ : 0 < ε / (2 * ((m : ℝ) + 1)) := by positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx _ hδ
  obtain ⟨u, hu, h⟩ := hy (ε / 2) (by positivity)
  refine ⟨u, hu, ?_⟩
  have key : ∀ i, ‖N i u - x i • u‖ ≤ ‖N i u - y i • u‖ + ε / (2 * ((m : ℝ) + 1)) := by
    intro i
    have e : N i u - x i • u = (N i u - y i • u) + (y i - x i) • u := by
      rw [sub_smul]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have : ‖(y i - x i) • u‖ ≤ ε / (2 * ((m : ℝ) + 1)) := by
      rw [norm_smul, hu, mul_one, ← dist_eq_norm, dist_comm]
      exact ((dist_le_pi_dist x y i).trans_lt hxy).le
    linarith
  have hm : (m : ℝ) * (ε / (2 * ((m : ℝ) + 1))) ≤ ε / 2 := by
    have e : (m : ℝ) * (ε / (2 * ((m : ℝ) + 1))) = ε / 2 * ((m : ℝ) / ((m : ℝ) + 1)) := by
      field_simp
    have h1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    rw [e]
    nlinarith
  calc ∑ i, ‖N i u - x i • u‖ ≤ ∑ i, (‖N i u - y i • u‖ + ε / (2 * ((m : ℝ) + 1))) :=
        Finset.sum_le_sum fun i _ => key i
    _ = ∑ i, ‖N i u - y i • u‖ + (m : ℝ) * (ε / (2 * ((m : ℝ) + 1))) := by
        simp [Finset.sum_add_distrib]
    _ < ε := by linarith

theorem jointSpectrum_compact (N : Fin m → H →L[ℂ] H) : IsCompact (JointApproxPointSpectrum₂ N) := by
  refine Metric.isCompact_of_isClosed_isBounded (jointSpectrum_closed N) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨∑ i, (‖N i‖ + 1), fun x hx => ?_⟩
  have h0 : 0 ≤ ∑ i, (‖N i‖ + 1) := Finset.sum_nonneg fun _ _ => by positivity
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => (norm_le_add_one_of_mem_jointApproxPointSpectrum N hx i).trans ?_
  exact Finset.single_le_sum (f := fun i => ‖N i‖ + 1) (fun _ _ => by positivity)
    (Finset.mem_univ i)

variable {N : Fin m → H →L[ℂ] H} {Ψ : ((Fin m → ℂ) → ℂ) → H →L[ℂ] H}

theorem psi_sum (hF : IsJointFunctionalCalculus N Ψ) {ι : Type} (s : Finset ι) (f : ι → (Fin m → ℂ) → ℂ)
    (hf : ∀ i, Continuous (f i)) : Ψ (∑ i ∈ s, f i) = ∑ i ∈ s, Ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := hF.smul 0 0 continuous_const
    simpa using this
  | insert a s ha ih =>
    have hc : Continuous (∑ i ∈ s, f i) := by
      have := continuous_finsetSum s (fun i _ => hf i)
      convert this using 1
      ext x
      simp
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hF.add _ _ (hf a) hc, ih]

theorem psi_congr (hF : IsJointFunctionalCalculus N Ψ) {f g : (Fin m → ℂ) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ JointApproxPointSpectrum₂ N, f x = g x) : Ψ f = Ψ g := by
  have hc : Continuous ((-1 : ℂ) • g) := hg.const_smul _
  have h0 := hF.norm (f + (-1 : ℂ) • g) (hf.add hc) 0 le_rfl (fun x hx => by simp [h x hx])
  rw [hF.add _ _ hf hc, hF.smul _ _ hg] at h0
  have h1 := norm_le_zero_iff.1 h0
  have h2 : Ψ f - Ψ g = 0 := by simpa [sub_eq_add_neg] using h1
  exact sub_eq_zero.1 h2

theorem inSpectralSubspace_of (hF : IsJointFunctionalCalculus N Ψ) {ρ : (Fin m → ℂ) → ℂ} (hρ : Continuous ρ)
    (hcs : HasCompactSupport ρ) {U : Set (Fin m → ℂ)} (hU : IsOpen U) (hs : tsupport ρ ⊆ U)
    (v : H) : InSpectralSubspace Ψ U (Ψ ρ v) := by
  obtain ⟨g, h1, h2, h3, _⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hcs hU hs
  have hφ : Continuous (fun x => ((g x : ℝ) : ℂ)) := Complex.continuous_ofReal.comp g.continuous
  have hsub : Function.support (fun x => ((g x : ℝ) : ℂ)) ⊆ Function.support g := by
    intro x hx h
    exact hx (by simp [h])
  refine ⟨fun x => ((g x : ℝ) : ℂ), hφ, HasCompactSupport.mono (show HasCompactSupport g from h2) hsub,
    (closure_mono hsub).trans h3, ?_⟩
  have e : (fun x => ((g x : ℝ) : ℂ)) * ρ = ρ := by
    funext x
    by_cases hx : x ∈ tsupport ρ
    · have : g x = 1 := h1 hx
      simp [this]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have := hF.mul _ _ hφ hρ
  rw [e] at this
  rw [← ContinuousLinearMap.mul_apply, ← this]

theorem norm_sq_sum {r : ℕ} (T : Fin r → H →L[ℂ] H) (hs : ∀ j, star (T j) = T j)
    (h1 : ∑ j, T j * T j = 1) (w : H) : ‖w‖ ^ 2 = ∑ j, ‖T j w‖ ^ 2 := by
  have e : (⟪w, w⟫_ℂ) = ∑ j, ⟪T j w, T j w⟫_ℂ := by
    have h2 : w = ∑ j, T j (T j w) := by
      have := congrArg (fun B : H →L[ℂ] H => B w) h1
      simpa [ContinuousLinearMap.sum_apply] using this.symm
    have h3 : ∀ j, ⟪T j w, T j w⟫_ℂ = ⟪w, T j (T j w)⟫_ℂ := by
      intro j
      have h4 := ContinuousLinearMap.adjoint_inner_left (T j) (T j w) w
      have h5 : ContinuousLinearMap.adjoint (T j) = T j := by
        rw [← ContinuousLinearMap.star_eq_adjoint]; exact hs j
      rwa [h5] at h4
    simp_rw [h3]
    rw [← inner_sum, ← h2]
  have e2 := congrArg (RCLike.re (K := ℂ)) e
  rw [map_sum] at e2
  simp_rw [inner_self_eq_norm_sq (𝕜 := ℂ)] at e2
  exact e2

end JointSpectrumPartition

open JointSpectrumPartition in
theorem partBd : PartBd := by
  intro H _ _ _ m N Ψ _ hF A hA r O c hc hO hcov hloc
  obtain ⟨f, hsup, hsum, hI, hcs⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact hO (jointSpectrum_compact N) hcov
  let ρ : Fin r → (Fin m → ℂ) → ℂ := fun j x => ((Real.sqrt (f j x) : ℝ) : ℂ)
  have hρc : ∀ j, Continuous (ρ j) := fun j =>
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (f j).continuous)
  have hstar : ∀ j, star (ρ j) = ρ j := fun j => by
    funext x
    simp [ρ]
  have hsub : ∀ j, Function.support (ρ j) ⊆ Function.support (f j) := by
    intro j x hx h
    exact hx (by simp [ρ, h])
  have hρs : ∀ j, HasCompactSupport (ρ j) := fun j => (hcs j).mono (hsub j)
  have hρt : ∀ j, tsupport (ρ j) ⊆ O j := fun j => (closure_mono (hsub j)).trans (hsup j)
  have hTs : ∀ j, star (Ψ (ρ j)) = Ψ (ρ j) := fun j => by
    rw [← hF.star _ (hρc j), hstar]
  have hTT : ∑ j, Ψ (ρ j) * Ψ (ρ j) = 1 := by
    have e1 : ∀ j, Ψ (ρ j) * Ψ (ρ j) = Ψ (ρ j * ρ j) := fun j => (hF.mul _ _ (hρc j) (hρc j)).symm
    have hcm : ∀ j, Continuous (ρ j * ρ j) := fun j => (hρc j).mul (hρc j)
    simp_rw [e1]
    rw [← psi_sum hF Finset.univ _ hcm, ← hF.one]
    have hcs' : Continuous (∑ j, ρ j * ρ j) := by
      have := continuous_finsetSum Finset.univ (fun j _ => hcm j)
      convert this using 1
      ext x
      simp
    refine psi_congr hF hcs' continuous_const fun x hx => ?_
    have h1 : ∑ j, f j x = 1 := by
      have := hsum hx
      simpa [ContinuousMap.coe_sum] using this
    have h2 : ∀ j, ρ j x * ρ j x = ((f j x : ℝ) : ℂ) := fun j => by
      simp only [ρ]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hI j x).1]
    simp only [Finset.sum_apply, Pi.mul_apply, h2, Pi.one_apply]
    exact_mod_cast h1
  have hcomm : ∀ j v, Ψ (ρ j) (A v) = A (Ψ (ρ j) v) := fun j v => by
    have := congrArg (fun B : H →L[ℂ] H => B v) (hF.comm A hA (ρ j) (hρc j))
    exact this.symm
  have key := norm_sq_sum (fun j => Ψ (ρ j)) hTs hTT
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  have h : ‖A v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
    rw [key (A v), mul_pow, key v, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hcomm, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hloc j _ (inSpectralSubspace_of hF (hρc j) (hρs j) (hO j) (hρt j) v)) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace G
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}
  {N : Fin m → H →L[ℂ] H} {Ψ : ((Fin m → ℂ) → ℂ) → H →L[ℂ] H}

def L (g : (Fin m → ℂ) → ℝ) : (Fin m → ℂ) → ℂ := fun z => (g z : ℂ)

def R (Ψ : ((Fin m → ℂ) → ℂ) → H →L[ℂ] H) (g : (Fin m → ℂ) → ℝ) (y : H) : ℝ :=
  (⟪y, Ψ (L g) y⟫_ℂ).re

theorem cL {g : (Fin m → ℂ) → ℝ} (hg : Continuous g) : Continuous (L g) :=
  Complex.continuous_ofReal.comp hg

theorem psi_zero (hF : IsJointFunctionalCalculus N Ψ) : Ψ 0 = 0 := by
  have := hF.smul 0 1 continuous_const
  simpa using this

theorem psi_sum (hF : IsJointFunctionalCalculus N Ψ) {ι : Type} (s : Finset ι) (f : ι → (Fin m → ℂ) → ℂ)
    (hf : ∀ i, Continuous (f i)) : Ψ (∑ i ∈ s, f i) = ∑ i ∈ s, Ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using psi_zero hF
  | insert a s ha ih =>
    have hc : Continuous (∑ i ∈ s, f i) := by
      rw [show (∑ i ∈ s, f i) = fun z => ∑ i ∈ s, f i z from by funext z; simp]
      exact continuous_finset_sum _ fun i _ => hf i
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hF.add _ _ (hf a) hc, ih]

theorem norm_sq (hF : IsJointFunctionalCalculus N Ψ) {w : (Fin m → ℂ) → ℂ} (hw : Continuous w) (y : H) :
    ‖Ψ w y‖ ^ 2 = R Ψ (fun z => ‖w z‖ ^ 2) y := by
  have h1 : L (fun z => ‖w z‖ ^ 2) = star w * w := by
    funext z
    simp only [L, Pi.mul_apply, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
    push_cast; rfl
  unfold R
  rw [h1, hF.mul _ _ (show Continuous (star w) from hw.star) hw, hF.star _ hw, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

theorem R_add (hF : IsJointFunctionalCalculus N Ψ) {g h : (Fin m → ℂ) → ℝ} (hg : Continuous g) (hh : Continuous h) (y : H) :
    R Ψ (g + h) y = R Ψ g y + R Ψ h y := by
  unfold R
  rw [show L (g + h) = L g + L h by funext z; simp [L], hF.add _ _ (cL hg) (cL hh)]
  simp [inner_add_right]

theorem R_smul (hF : IsJointFunctionalCalculus N Ψ) (r : ℝ) {g : (Fin m → ℂ) → ℝ} (hg : Continuous g) (y : H) :
    R Ψ (r • g) y = r * R Ψ g y := by
  unfold R
  rw [show L (r • g) = (r : ℂ) • L g by funext z; simp [L], hF.smul _ _ (cL hg)]
  simp [inner_smul_right]

theorem R_sum (hF : IsJointFunctionalCalculus N Ψ) {ι : Type} (s : Finset ι) (g : ι → (Fin m → ℂ) → ℝ)
    (hg : ∀ i, Continuous (g i)) (y : H) : R Ψ (∑ i ∈ s, g i) y = ∑ i ∈ s, R Ψ (g i) y := by
  unfold R
  rw [show L (∑ i ∈ s, g i) = ∑ i ∈ s, L (g i) by funext z; simp [L], psi_sum hF s _ (fun i => cL (hg i))]
  simp [inner_sum]

theorem R_eq (hF : IsJointFunctionalCalculus N Ψ) {g : (Fin m → ℂ) → ℝ} (hg : Continuous g) (h0 : ∀ z, 0 ≤ g z) (y : H) :
    R Ψ g y = ‖Ψ (L fun z => Real.sqrt (g z)) y‖ ^ 2 := by
  rw [norm_sq hF (cL hg.sqrt)]
  congr 1; funext z
  simp [L, Complex.norm_real, Real.sq_sqrt (h0 z)]

theorem R_nonneg (hF : IsJointFunctionalCalculus N Ψ) {g : (Fin m → ℂ) → ℝ} (hg : Continuous g) (h0 : ∀ z, 0 ≤ g z) (y : H) :
    0 ≤ R Ψ g y := by
  rw [R_eq hF hg h0]; positivity

theorem R_mono (hF : IsJointFunctionalCalculus N Ψ) {g h : (Fin m → ℂ) → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hle : ∀ z, g z ≤ h z) (y : H) : R Ψ g y ≤ R Ψ h y := by
  have := R_add hF hg (hh.sub hg) y
  rw [show g + (h - g) = h by funext z; simp] at this
  rw [this]
  have := R_nonneg hF (hh.sub hg) (fun z => by simp [hle z]) y
  linarith

theorem norm_le (hF : IsJointFunctionalCalculus N Ψ) {w₁ w₂ : (Fin m → ℂ) → ℂ} (h₁ : Continuous w₁) (h₂ : Continuous w₂)
    {δ : ℝ} (hδ : 0 ≤ δ) (hle : ∀ z, ‖w₁ z‖ ≤ δ * ‖w₂ z‖) (y : H) : ‖Ψ w₁ y‖ ≤ δ * ‖Ψ w₂ y‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, norm_sq hF h₁, norm_sq hF h₂, ← R_smul hF _ (by fun_prop)]
  refine R_mono hF (by fun_prop) (by fun_prop) (fun z => ?_) y
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hle z) 2

theorem psi_eq_zero (hF : IsJointFunctionalCalculus N Ψ) {w : (Fin m → ℂ) → ℂ} (hw : Continuous w)
    (h0 : ∀ z ∈ JointApproxPointSpectrum₂ N, w z = 0) : Ψ w = 0 :=
  norm_le_zero_iff.mp (hF.norm w hw 0 le_rfl (fun z hz => by simp [h0 z hz]))

theorem hs_bound {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type}
    (b : HilbertBasis ι ℂ K) (T : K →L[ℂ] H) (hs : Summable fun i => ‖T (b i)‖ ^ 2) (a : K) :
    ‖T a‖ ≤ Real.sqrt (∑' i, ‖T (b i)‖ ^ 2) * ‖a‖ := by
  have hadj : ∀ y, ‖(ContinuousLinearMap.adjoint T) y‖ ≤ Real.sqrt (∑' i, ‖T (b i)‖ ^ 2) * ‖y‖ := by
    intro y
    have h1 := (b.hasSum_inner_mul_inner (ContinuousLinearMap.adjoint T y)
      (ContinuousLinearMap.adjoint T y)).mapL Complex.reCLM
    have h3 : ‖ContinuousLinearMap.adjoint T y‖ ^ 2 ≤ (∑' i, ‖T (b i)‖ ^ 2) * ‖y‖ ^ 2 := by
      have e : Complex.reCLM ⟪ContinuousLinearMap.adjoint T y, ContinuousLinearMap.adjoint T y⟫_ℂ
          = ‖ContinuousLinearMap.adjoint T y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [← e]
      refine hasSum_le (fun i => ?_) h1 ((hs.hasSum).mul_right (‖y‖ ^ 2))
      simp only [Complex.reCLM_apply, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_right]
      rw [← inner_conj_symm (T (b i)) y, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, ← mul_pow, mul_comm ‖T (b i)‖]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) _ _) 2
    rw [← Real.sqrt_sq (norm_nonneg (ContinuousLinearMap.adjoint T y)), ← Real.sqrt_sq (norm_nonneg y),
      ← Real.sqrt_mul (tsum_nonneg fun i => by positivity)]
    exact Real.sqrt_le_sqrt h3
  have hT : ‖T‖ ≤ Real.sqrt (∑' i, ‖T (b i)‖ ^ 2) := by
    rw [← ContinuousLinearMap.adjoint.norm_map T]
    exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hadj
  exact (T.le_opNorm a).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg a))

end G
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace G
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}
  {N : Fin m → H →L[ℂ] H} {Ψ : ((Fin m → ℂ) → ℂ) → H →L[ℂ] H}

theorem R_const (hF : IsJointFunctionalCalculus N Ψ) (κ : ℝ) (y : H) : R Ψ (fun _ => κ) y = κ * ‖y‖ ^ 2 := by
  unfold R
  rw [show L (fun _ : Fin m → ℂ => κ) = (κ : ℂ) • (1 : (Fin m → ℂ) → ℂ) by funext z; simp [L],
    hF.smul (κ : ℂ) (1 : (Fin m → ℂ) → ℂ) continuous_one, hF.one]
  simp [inner_self_eq_norm_sq_to_K]
  first | exact Or.inl rfl | (left; norm_cast)

theorem psi_coord (hF : IsJointFunctionalCalculus N Ψ) (x : Fin m → ℂ) (i : Fin m) (u : H) :
    Ψ (fun z => z i - x i) u = N i u - x i • u := by
  have h := hF.add (fun z => z i) ((-x i) • (1 : (Fin m → ℂ) → ℂ)) (continuous_apply i) (continuous_one.const_smul _)
  rw [show (fun z : Fin m → ℂ => z i) + (-x i) • (1 : (Fin m → ℂ) → ℂ) = fun z => z i - x i by
    funext z; simp [sub_eq_add_neg], hF.smul _ _ continuous_one, hF.one, hF.coord] at h
  rw [h]; simp [sub_eq_add_neg]

def bump (x : Fin m → ℂ) (r : ℝ) (z : Fin m → ℂ) : ℝ := max 0 (1 - (∑ i, ‖z i - x i‖ ^ 2) / r ^ 2)

theorem bump_cont (x : Fin m → ℂ) (r : ℝ) : Continuous (bump x r) := by
  unfold bump; fun_prop

theorem bump_tsupport (x : Fin m → ℂ) {r : ℝ} (hr : 0 < r) : tsupport (bump x r) ⊆ Metric.closedBall x r := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  have h1 : (∑ i, ‖z i - x i‖ ^ 2) < r ^ 2 := by
    by_contra h
    apply hz
    have : 1 - (∑ i, ‖z i - x i‖ ^ 2) / r ^ 2 ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]; linarith
    simp [bump, this]
  refine (dist_pi_lt_iff hr).mpr (fun i => ?_) |>.le
  rw [dist_eq_norm]
  have := Finset.single_le_sum (f := fun i => ‖z i - x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (z i - x i)]

theorem bump_ne (hF : IsJointFunctionalCalculus N Ψ) {x : Fin m → ℂ} (hx : x ∈ JointApproxPointSpectrum₂ N) {r : ℝ} (hr : 0 < r) :
    Ψ (L (bump x r)) ≠ 0 := by
  intro h0
  set κ := min (r ^ 2 / 2) (1 / 4) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨u, hu1, hu⟩ := hx (Real.sqrt κ) (Real.sqrt_pos.mpr hκ0)
  set φ : (Fin m → ℂ) → ℝ := (∑ i, fun z => ‖z i - x i‖ ^ 2) + fun z => ‖L (bump x r) z‖ ^ 2 with hφ
  have hc : ∀ i, Continuous fun z : Fin m → ℂ => z i - x i := fun i => by fun_prop
  have hlow : ∀ z, κ ≤ φ z := by
    intro z
    simp only [hφ, Pi.add_apply, Finset.sum_apply, L, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hd : 0 ≤ ∑ i, ‖z i - x i‖ ^ 2 := by positivity
    by_cases h : r ^ 2 / 2 ≤ ∑ i, ‖z i - x i‖ ^ 2
    · have := min_le_left (r ^ 2 / 2) (1 / 4); nlinarith [sq_nonneg (bump x r z)]
    · have hb : 1 / 2 ≤ bump x r z := by
        refine le_trans ?_ (le_max_right _ _)
        rw [le_sub_comm, div_le_iff₀ (by positivity)]; push_neg at h; nlinarith
      have := min_le_right (r ^ 2 / 2) (1 / 4); nlinarith
  have hcφ : Continuous φ := by
    rw [hφ]; refine Continuous.add ?_ ((cL (bump_cont x r)).norm.pow 2)
    rw [show (∑ i, fun z : Fin m → ℂ => ‖z i - x i‖ ^ 2) = fun z => ∑ i, ‖z i - x i‖ ^ 2 by
      funext z; simp]
    fun_prop
  have hcd : Continuous (∑ i, fun z : Fin m → ℂ => ‖z i - x i‖ ^ 2) := by
    rw [show (∑ i, fun z : Fin m → ℂ => ‖z i - x i‖ ^ 2) = fun z => ∑ i, ‖z i - x i‖ ^ 2 by
      funext z; simp]
    fun_prop
  have hcb : Continuous (fun z => ‖L (bump x r) z‖ ^ 2) := (cL (bump_cont x r)).norm.pow 2
  have h1 := R_mono hF continuous_const hcφ hlow u
  rw [R_const hF, hu1, hφ, R_add hF hcd hcb,
    R_sum hF Finset.univ (fun i z => ‖z i - x i‖ ^ 2) (fun i => (hc i).norm.pow 2), ← norm_sq hF (cL (bump_cont x r)), h0] at h1
  simp only [ContinuousLinearMap.zero_apply, norm_zero] at h1
  have h2 : ∀ i, R Ψ (fun z => ‖z i - x i‖ ^ 2) u = ‖N i u - x i • u‖ ^ 2 := fun i => by
    rw [← norm_sq hF (hc i), psi_coord hF]
  simp only [h2] at h1
  set S := ∑ i, ‖N i u - x i • u‖
  have h3 : ∑ i, ‖N i u - x i • u‖ ^ 2 ≤ S * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := Finset.single_le_sum (f := fun i => ‖N i u - x i • u‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (N i u - x i • u)]
  have h4 : S ^ 2 < κ := (Real.lt_sqrt (by positivity)).mp hu
  nlinarith

end G
end S
end TwistedTraceFormula
end
end
