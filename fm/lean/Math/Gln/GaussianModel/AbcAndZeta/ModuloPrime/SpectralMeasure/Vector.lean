import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Laws
import Gln.ForMathlib.Polynomial.ProjectiveLine.JetFamily
import Gln.ForMathlib.Probability.Shear
later_mathlib

open Function Discrete CatZeroCone EuclideanCone Matrix MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.SpectralMeasure

open DigitProfile

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  {W : GaussianModel K} [W.IsModP p] (S : SpectralMeasure W p) {n : ℕ}
  {σ τ : Type} [Fintype σ] [Fintype τ] {A A' : σ → DigitProfile}
  {E : SampleSpace → σ → ZMod (p ^ n)} {ϱ : ℝ≥0} {γ δ : Profile}

theorem _root_.Discrete.Uniform.comp_linearEquiv {R σ τ : Type} [Semiring R]
    {E : SampleSpace → σ → R} (hE : Uniform E) (T : (σ → R) ≃ₗ[R] τ → R) : Uniform (T ∘ E) :=
  hE.comp (.of_bijective T.bijective)

theorem inner_piFiltration (A A' : σ → DigitProfile) :
    ⟪S.piFiltration n A, S.piFiltration n A'⟫ =
      ∑ α, ∑ i ∈ .range n, ∫ μ, (A α i μ * A' α i μ : ℝ) ∂S.measure := by
  simp only [piFiltration, CenteredFamily.inner_pi, inner_filtration]

theorem inner_piFiltration_add (B A A' : σ → DigitProfile) :
    ⟪S.piFiltration n B, S.piFiltration n (A + A')⟫ =
      ⟪S.piFiltration n B, S.piFiltration n A⟫ + ⟪S.piFiltration n B, S.piFiltration n A'⟫ := by
  simp [piFiltration, CenteredFamily.inner_pi, inner_filtration_add, Finset.sum_add_distrib]

theorem piFiltration_add (A A' : σ → DigitProfile) :
    S.piFiltration n (A + A') = S.piFiltration n A ∔ S.piFiltration n A' := by
  apply eq_coneAdd_of_inner_eq_add <;> apply inner_piFiltration_add

theorem piFiltration_smul (t : ℝ≥0) (A : σ → DigitProfile) :
    S.piFiltration n (t • A) = t • S.piFiltration n A := by
  apply eq_of_norm_sq_add_norm_sq_le_two_mul_inner
  simp [← inner_self, piFiltration, CenteredFamily.inner_pi, filtration_smul,
    ← Finset.mul_sum, two_mul,
    EuclideanCone.inner_smul_left, EuclideanCone.inner_smul_right]

theorem piFiltration_zero : S.piFiltration (σ := σ) n 0 = 0 := by
  simpa [EuclideanCone.zero_smul] using S.piFiltration_smul (σ := σ) 0 0

variable (E) in
theorem isFlat_range_piFiltration : IsFlat (Set.range (S.piFiltration n · E)) where
  zero_mem := ⟨0, by simp [piFiltration_zero]⟩
  coneAdd_mem := by
    rintro _ _ ⟨A, rfl⟩ ⟨A', rfl⟩
    exact ⟨A + A', by simp [piFiltration_add]⟩
  subset_commutant := by
    rintro _ ⟨B, rfl⟩ _ ⟨A, rfl⟩ _ ⟨A', rfl⟩
    simp only [← CenteredFamily.add_apply, CenteredFamily.inner_apply, ← piFiltration_add,
      inner_piFiltration_add]

theorem piFiltration_one_eq : S.piFiltration (σ := σ) n 1 = 1 :=
  (congrArg CenteredFamily.pi (funext fun _ => S.filtration_one)).trans CenteredFamily.pi_one

theorem piFiltration_single [DecidableEq σ] (α : σ) (a : DigitProfile) (hE : Uniform E) :
    S.piFiltration n (Pi.single α a) E = S.filtration n a (E · α) := by
  simp [piFiltration, Pi.apply_single (fun _ => S.filtration n)
    fun _ => S.filtration_zero, CenteredFamily.pi_single, hE, comp_def]

theorem piFiltration_mono (h : ∀ α, ∀ i < n, A α i ≤ A' α i) :
    S.piFiltration n A ≤ S.piFiltration n A' := by
  classical
  exact CenteredFamily.pi_le_pi fun α => S.filtration_mono (h α)

theorem piFiltration_le_smul_one (h : ∀ α, A α ≤ ϱ • 1) : S.piFiltration n A ≤ ϱ • 1 := by
  simpa only [piFiltration_smul, piFiltration_one_eq] using
    S.piFiltration_mono (n := n) (A' := ϱ • 1) fun α i _ => h α i

instance isSelfAbsorbing_piFiltration (A : σ → DigitProfile) :
    (S.piFiltration n A).IsSelfAbsorbing :=
  ⟨S.piFiltration_mono fun _ _ _ => le_rfl, (exists_le_smul_one A).imp fun _ =>
    S.piFiltration_le_smul_one⟩

variable {S} in
theorem piFiltration_leAlong [DecidableEq σ] [DecidableEq τ] {A' : τ → DigitProfile}
    (T : (σ → ZMod (p ^ n)) →ₗ[ZMod (p ^ n)] τ → ZMod (p ^ n))
    (le : ∀ t s, T.toMatrix' t s ≠ 0 → A' t ≤ A s) :
    (S.piFiltration n A').LeAlong T (S.piFiltration n A) :=
  (CenteredFamily.pi_leAlong_pi_of_entries fun t s ne => CenteredFamily.leAlong_const_mul_of_le
    (S.filtration_mono fun i _ => le t s ne i) _).congr (by simp)

theorem piFiltration_extend [DecidableEq σ] (i : τ ↪ σ) (A : τ → DigitProfile) (hE : Uniform E) :
    S.piFiltration n (Function.extend i A 0) E = S.piFiltration n A fun ω => E ω ∘ i := by
  classical
  let T := LinearMap.funLeft (ZMod (p ^ n)) (ZMod (p ^ n)) i
  have hT : IsBalanced T.toAddMonoidHom := isBalanced_restrict i.injective
  have le : (S.piFiltration n A).LeAlong T (S.piFiltration n (extend i A 0)) :=
    piFiltration_leAlong T fun t s ne => by
      obtain rfl : i t = s := by_contra fun apart => ne (by simp [T, apart])
      rw [i.injective.extend_apply]
  have mass : ⟪1, S.piFiltration n (extend i A 0)⟫ = ⟪1, S.piFiltration n A⟫ := by
    simp only [← S.piFiltration_one_eq, inner_piFiltration]
    exact (Fintype.sum_of_injective i i.injective _ _ (fun s hs => by simp [extend_apply' _ _ _ hs])
      (by simp [i.injective.extend_apply])).symm
  have pullback : (S.piFiltration n A).comap _ hT = S.piFiltration n (extend i A 0) :=
    CenteredFamily.IsSelfAbsorbing.eq_of_le_of_inner_one_le (le.comap_left _ hT rfl)
      (by rw [mass, CenteredFamily.inner_one_comap])
  rw [← pullback]
  exact CenteredFamily.comap_apply _ _ _ hE

variable {S} in
theorem piFiltration_comp_eq_of_eq_mul [DecidableEq σ] (hE : Uniform E)
    (T T' : (σ → ZMod (p ^ n)) ≃ₗ[ZMod (p ^ n)] (σ → ZMod (p ^ n)))
    (mul : ∀ t, A t ≠ 0 → ∃ c, ∀ v, T v t = c * T' v t) :
    S.piFiltration n A (T ∘ E) = S.piFiltration n A (T' ∘ E) := by
  let f := T'.symm.trans T
  have graded (t s) (ne : f.toMatrix' t s ≠ 0) : A t ≤ A s := by
    obtain zero | pos := eq_or_ne (A t) 0
    · simp [zero]
    obtain ⟨c, eq⟩ := mul t pos
    rw [show t = s from by_contra fun apart => ne (by simp [f, eq, apart])]
  have fixed : (S.piFiltration n A).comap f (.of_bijective f.bijective) = S.piFiltration n A :=
    (S.isSelfAbsorbing_piFiltration A).comap_eq_self_of_leAlong
      (piFiltration_leAlong f.toLinearMap graded) _
  conv_rhs => rw [← fixed, CenteredFamily.comap_apply _ _ _ (hE.comp_linearEquiv T')]
  simp [f, comp_def]

end ModP.SpectralMeasure
