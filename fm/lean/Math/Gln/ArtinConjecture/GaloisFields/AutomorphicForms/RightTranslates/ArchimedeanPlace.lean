import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RightTranslates.CommutingFactors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.DerivativeStability
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RightTranslatePreservesGood
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

def LieLin (k : Type) [Field k] [NumberField k] [IsTotallyComplex k] (r : ℕ) (w : InfinitePlace k) : Prop :=
  ∀ F : RamanujanSelberg.G k r → ℂ, (∀ a : LieAlgebraBasisIndex k r, a.1 = w → Continuous (RamanujanSelberg.lie (complexPlaceInclusion₂ w) a.X F) ∧
      ∀ g, DifferentiableAt ℝ (fun t : ℝ => F (g * complexPlaceInclusion₂ w (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0) →
    ∀ (Y : Matrix (Fin r) (Fin r) ℂ) (g : RamanujanSelberg.G k r),
      HasDerivAt (fun t : ℝ => F (g * complexPlaceInclusion₂ w (Matrix.isUnit_exp ((t : ℂ) • Y)).unit))
        (∑ i, ∑ j, (((Y i j).re : ℂ) * RamanujanSelberg.lie (complexPlaceInclusion₂ w) (Matrix.single i j 1) F g +
          ((Y i j).im : ℂ) * RamanujanSelberg.lie (complexPlaceInclusion₂ w) (Matrix.single i j Complex.I) F g)) 0

theorem X_false (w : InfinitePlace k) (i j : Fin r) : LieAlgebraBasisIndex.X ((w, i, j, false) : LieAlgebraBasisIndex k r) = Matrix.single i j 1 := by
  simp [LieAlgebraBasisIndex.X]
theorem X_true (w : InfinitePlace k) (i j : Fin r) : LieAlgebraBasisIndex.X ((w, i, j, true) : LieAlgebraBasisIndex k r) = Matrix.single i j Complex.I := by
  simp [LieAlgebraBasisIndex.X]

section
variable (w : InfinitePlace k) (N : GL (Fin r) ℂ) (φ : RamanujanSelberg.G k r → ℂ)

def TranslatedDerivativeSpan : Submodule ℂ (RamanujanSelberg.G k r → ℂ) :=
  Submodule.span ℂ (Set.range fun l : List (LieAlgebraBasisIndex k r) => fun x => der l φ (x * complexPlaceInclusion₂ w N))

theorem gen_mem (l : List (LieAlgebraBasisIndex k r)) : (fun x => der l φ (x * complexPlaceInclusion₂ w N)) ∈ TranslatedDerivativeSpan w N φ :=
  Submodule.subset_span ⟨l, rfl⟩

theorem gen_deriv (hL : LieLin k r w) (hφ : IsSmoothAtInfinity₃ φ) (a : LieAlgebraBasisIndex k r) (l : List (LieAlgebraBasisIndex k r)) :
    ∃ G' ∈ TranslatedDerivativeSpan w N φ, ∀ x, HasDerivAt (fun t : ℝ => der l φ (x * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit * complexPlaceInclusion₂ w N))
      (G' x) 0 := by
  by_cases ha : a.1 = w
  · obtain ⟨p, i, j, b⟩ := a
    simp only at ha
    subst ha
    set Y : Matrix (Fin r) (Fin r) ℂ := ((N⁻¹ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) * LieAlgebraBasisIndex.X ((p, i, j, b) : LieAlgebraBasisIndex k r) *
      (N : Matrix (Fin r) (Fin r) ℂ) with hY
    have hyp : ∀ a : LieAlgebraBasisIndex k r, a.1 = p → Continuous (RamanujanSelberg.lie (complexPlaceInclusion₂ p) a.X (der l φ)) ∧
        ∀ g, DifferentiableAt ℝ (fun t : ℝ => der l φ (g * complexPlaceInclusion₂ p (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0 := by
      intro a hap
      subst hap
      exact ⟨(hφ (a :: l)).1, fun g => (hφ l).2 a g⟩
    refine ⟨∑ i, ∑ j, (((Y i j).re : ℂ) • (fun x => der ((p, i, j, false) :: l) φ (x * complexPlaceInclusion₂ p N)) +
        ((Y i j).im : ℂ) • (fun x => der ((p, i, j, true) :: l) φ (x * complexPlaceInclusion₂ p N))), ?_, fun x => ?_⟩
    · refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (gen_mem _ _ _ _)) (Submodule.smul_mem _ _ (gen_mem _ _ _ _))
    · have e : (fun t : ℝ => der l φ (x * complexPlaceInclusion₂ p (Matrix.isUnit_exp ((t : ℂ) • LieAlgebraBasisIndex.X ((p, i, j, b) : LieAlgebraBasisIndex k r))).unit * complexPlaceInclusion₂ p N)) =
          fun t : ℝ => der l φ (x * complexPlaceInclusion₂ p N * complexPlaceInclusion₂ p (Matrix.isUnit_exp ((t : ℂ) • Y)).unit) := by
        funext t
        rw [mul_assoc, jC_mul_jC_eq_mul_conj, ← mul_assoc, exp_conj]
      rw [e]
      have h := hL (der l φ) hyp Y (x * complexPlaceInclusion₂ p N)
      convert h using 1
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [ArtinGaloisProofs.EigenfunctionModule₂.der_cons, ArtinGaloisProofs.EigenfunctionModule₂.der_cons, X_false, X_true]
  · refine ⟨fun x => der (a :: l) φ (x * complexPlaceInclusion₂ w N), gen_mem _ _ _ _, fun x => ?_⟩
    have e : (fun t : ℝ => der l φ (x * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit * complexPlaceInclusion₂ w N)) =
        fun t : ℝ => der l φ (x * complexPlaceInclusion₂ w N * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit) := by
      funext t
      rw [mul_assoc, complexPlaceEmbedding_comm ha, ← mul_assoc]
    rw [e]
    exact ((hφ l).2 a (x * complexPlaceInclusion₂ w N)).hasDerivAt

theorem deriv_span (hL : LieLin k r w) (hφ : IsSmoothAtInfinity₃ φ) (a : LieAlgebraBasisIndex k r) (G : RamanujanSelberg.G k r → ℂ) (hG : G ∈ TranslatedDerivativeSpan w N φ) :
    ∃ G' ∈ TranslatedDerivativeSpan w N φ, ∀ x, HasDerivAt (fun t : ℝ => G (x * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) (G' x) 0 := by
  induction hG using Submodule.span_induction with
  | mem G h =>
    obtain ⟨l, rfl⟩ := h
    exact gen_deriv w N φ hL hφ a l
  | zero => exact ⟨0, Submodule.zero_mem _, fun x => hasDerivAt_const _ _⟩
  | add G₁ G₂ _ _ h₁ h₂ =>
    obtain ⟨G₁', m₁, d₁⟩ := h₁
    obtain ⟨G₂', m₂, d₂⟩ := h₂
    exact ⟨G₁' + G₂', Submodule.add_mem _ m₁ m₂, fun x => (d₁ x).add (d₂ x)⟩
  | smul c G _ h =>
    obtain ⟨G', m, d⟩ := h
    exact ⟨c • G', Submodule.smul_mem _ c m, fun x => (d x).const_mul c⟩

theorem der_mem (hL : LieLin k r w) (hφ : IsSmoothAtInfinity₃ φ) (l : List (LieAlgebraBasisIndex k r)) :
    der l (fun x => φ (x * complexPlaceInclusion₂ w N)) ∈ TranslatedDerivativeSpan w N φ := by
  induction l with
  | nil => exact gen_mem w N φ []
  | cons a l ih =>
    obtain ⟨G', m, d⟩ := deriv_span w N φ hL hφ a _ ih
    have : der (a :: l) (fun x => φ (x * complexPlaceInclusion₂ w N)) = G' := by
      funext x
      rw [ArtinGaloisProofs.EigenfunctionModule₂.der_cons]
      exact (d x).deriv
    rw [this]; exact m

theorem cont_span (hφ : IsSmoothAtInfinity₃ φ) (G : RamanujanSelberg.G k r → ℂ) (hG : G ∈ TranslatedDerivativeSpan w N φ) : Continuous G := by
  induction hG using Submodule.span_induction with
  | mem G h =>
    obtain ⟨l, rfl⟩ := h
    exact (hφ l).1.comp (continuous_mul_const _)
  | zero => exact continuous_const
  | add G₁ G₂ _ _ h₁ h₂ => exact h₁.add h₂
  | smul c G _ h => exact h.const_smul c

theorem growth_span (Ω : Set (RamanujanSelberg.G k r)) (A : ℝ)
    (hA : ∀ l, ∃ C : ℝ, ∀ a ∈ Ω ∪ (fun x => x * complexPlaceInclusion₂ w N) '' Ω, ∀ b ∈ Ω ∪ (fun x => x * complexPlaceInclusion₂ w N) '' Ω, ∀ g, IsArchimedeanElement g →
      ‖der l φ (a * g * b)‖ ≤ C * htI g ^ A)
    (G : RamanujanSelberg.G k r → ℂ) (hG : G ∈ TranslatedDerivativeSpan w N φ) :
    ∃ C : ℝ, ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ g, IsArchimedeanElement g → ‖G (a * g * b)‖ ≤ C * htI g ^ A := by
  have hp : ∀ g : RamanujanSelberg.G k r, 0 ≤ htI g ^ A := fun g => Real.rpow_nonneg (le_trans zero_le_one (ArtinGaloisProofs.EigenfunctionModule₂.htI_ge g)) A
  induction hG using Submodule.span_induction with
  | mem G h =>
    obtain ⟨l, rfl⟩ := h
    obtain ⟨C, hC⟩ := hA l
    refine ⟨C, fun a ha b hb g hg => ?_⟩
    have := hC a (Or.inl ha) (b * complexPlaceInclusion₂ w N) (Or.inr ⟨b, hb, rfl⟩) g hg
    simpa only [mul_assoc] using this
  | zero => exact ⟨0, fun a _ b _ g _ => by simp⟩
  | add G₁ G₂ _ _ h₁ h₂ =>
    obtain ⟨C₁, h₁⟩ := h₁
    obtain ⟨C₂, h₂⟩ := h₂
    refine ⟨C₁ + C₂, fun a ha b hb g hg => ?_⟩
    rw [Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ a ha b hb g hg) (h₂ a ha b hb g hg))
  | smul c G _ h =>
    obtain ⟨C, h⟩ := h
    refine ⟨‖c‖ * C, fun a ha b hb g hg => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc ‖c‖ C]
    exact mul_le_mul_of_nonneg_left (h a ha b hb g hg) (norm_nonneg c)

theorem good_rightTranslate_complexPlace (hL : LieLin k r w) (hφ : IsSmoothAutomorphicModerateGrowth φ) : IsSmoothAutomorphicModerateGrowth (fun x => φ (x * complexPlaceInclusion₂ w N)) := by
  obtain ⟨hs, hq, ⟨L, hL0, hLev⟩, hg⟩ := hφ
  refine ⟨fun l => ⟨cont_span w N φ hs _ (der_mem w N φ hL hs l), fun a g => ?_⟩, fun a g => ?_, ⟨L, hL0, ?_⟩, ?_⟩
  · obtain ⟨G', _, d⟩ := deriv_span w N φ hL hs a _ (der_mem w N φ hL hs l)
    exact (d g).differentiableAt
  · show φ (a.1 * g * complexPlaceInclusion₂ w N) = φ (g * complexPlaceInclusion₂ w N)
    rw [mul_assoc]; exact hq a _
  · intro u hu1 hu2 g
    show φ (g * u * complexPlaceInclusion₂ w N) = φ (g * complexPlaceInclusion₂ w N)
    have hc : complexPlaceInclusion₂ w N * u = u * complexPlaceInclusion₂ w N := ArtinGaloisProofs.EigenfunctionModule₂.comm_of _ u (ArtinGaloisProofs.EigenfunctionModule₂.complexPlaceEmbedding_finite_entry _ _) hu1
    rw [mul_assoc, ← hc, ← mul_assoc]
    exact hLev u hu1 hu2 _
  · intro Ω hΩ
    have hΩ' : IsCompact (Ω ∪ (fun x => x * complexPlaceInclusion₂ w N) '' Ω) := hΩ.union (hΩ.image (continuous_mul_const _))
    obtain ⟨A, hA⟩ := hg _ hΩ'
    exact ⟨A, fun l => growth_span w N φ Ω A hA _ (der_mem w N φ hL hs l)⟩

end

end ArtinGaloisProofs.RightTranslatePreservesGood
