import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.HomogeneousElement

noncomputable section
open Classical MvPolynomial

namespace PadicSections.G.FunctionFieldLanglands.MonicLinearCoordinateChange

variable {k : Type} [Field k] {d : ℕ}

def gσ (u : Fin (d + 1) → k) : Fin (d + 1) → MvPolynomial (Fin (d + 1)) k :=
  Fin.cases (C (u 0) * X 0) (fun i => X i.succ + C (u i.succ) * X 0)

def gτ (u : Fin (d + 1) → k) : Fin (d + 1) → MvPolynomial (Fin (d + 1)) k :=
  Fin.cases (C (u 0)⁻¹ * X 0) (fun i => X i.succ - C (u i.succ * (u 0)⁻¹) * X 0)

theorem τσ (u : Fin (d + 1) → k) (hu : u 0 ≠ 0) :
    (aeval (gτ u)).comp (aeval (gσ u)) = AlgHom.id k (MvPolynomial (Fin (d + 1)) k) := by
  apply algHom_ext
  intro j
  cases j using Fin.cases with
  | zero =>
    simp only [AlgHom.comp_apply, aeval_X, gσ, gτ, Fin.cases_zero, map_mul, algHom_C, AlgHom.id_apply,
      algebraMap_eq]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hu, C_1, one_mul]
  | succ i =>
    simp only [AlgHom.comp_apply, aeval_X, gσ, gτ, Fin.cases_succ, Fin.cases_zero, map_add, map_mul,
      algHom_C, AlgHom.id_apply, algebraMap_eq, map_sub]
    have h := congrArg (C : k → MvPolynomial (Fin (d + 1)) k) (inv_mul_cancel₀ hu)
    rw [C_mul, C_1] at h
    ring

theorem στ (u : Fin (d + 1) → k) (hu : u 0 ≠ 0) :
    (aeval (gσ u)).comp (aeval (gτ u)) = AlgHom.id k (MvPolynomial (Fin (d + 1)) k) := by
  apply algHom_ext
  intro j
  cases j using Fin.cases with
  | zero =>
    simp only [AlgHom.comp_apply, aeval_X, gσ, gτ, Fin.cases_zero, map_mul, algHom_C, AlgHom.id_apply,
      algebraMap_eq]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hu, C_1, one_mul]
  | succ i =>
    simp only [AlgHom.comp_apply, aeval_X, gσ, gτ, Fin.cases_succ, Fin.cases_zero, map_sub, map_mul,
      algHom_C, AlgHom.id_apply, algebraMap_eq, map_add]
    have h := congrArg (C : k → MvPolynomial (Fin (d + 1)) k) (inv_mul_cancel₀ hu)
    rw [C_mul, C_1] at h
    linear_combination (-(C (u i.succ) * X 0)) * h

def σ (u : Fin (d + 1) → k) (hu : u 0 ≠ 0) : MvPolynomial (Fin (d + 1)) k ≃ₐ[k] MvPolynomial (Fin (d + 1)) k :=
  AlgEquiv.ofAlgHom (aeval (gσ u)) (aeval (gτ u)) (στ u hu) (τσ u hu)

theorem σ_apply (u : Fin (d + 1) → k) (hu : u 0 ≠ 0) (p : MvPolynomial (Fin (d + 1)) k) :
    σ u hu p = aeval (gσ u) p := rfl

theorem eval0_σ (u : Fin (d + 1) → k) (hu : u 0 ≠ 0) (p : MvPolynomial (Fin (d + 1)) k) :
    eval 0 (σ u hu p) = eval 0 p := by
  rw [σ_apply]
  have : (aeval (0 : Fin (d + 1) → k)).comp (aeval (gσ u)) = aeval 0 := by
    apply algHom_ext
    intro j
    cases j using Fin.cases with
    | zero => simp [gσ]
    | succ i => simp [gσ]
  have h2 := congrArg (fun f : MvPolynomial (Fin (d + 1)) k →ₐ[k] k => f p) this
  simpa [MvPolynomial.coe_aeval_eq_eval] using h2

theorem finSuccEquiv_C_eq_C_C (c : k) : finSuccEquiv k d (C c) = Polynomial.C (C c) := by
  have := (finSuccEquiv k d).commutes c
  simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] using this

theorem line_X (u : Fin (d + 1) → k) (hu : u 0 ≠ 0) (j : Fin (d + 1)) :
    (finSuccEquiv k d (σ u hu (X j))).map (eval (0 : Fin d → k)) =
      Polynomial.C (u j) * Polynomial.X := by
  rw [σ_apply, aeval_X]
  cases j using Fin.cases with
  | zero => simp [gσ, finSuccEquiv_X_zero, finSuccEquiv_C_eq_C_C]
  | succ i => simp [gσ, finSuccEquiv_X_succ, finSuccEquiv_C_eq_C_C, finSuccEquiv_X_zero]

theorem line (u : Fin (d + 1) → k) (hu : u 0 ≠ 0) (p : MvPolynomial (Fin (d + 1)) k) :
    (finSuccEquiv k d (σ u hu p)).map (eval (0 : Fin d → k)) =
      aeval (fun j => Polynomial.C (u j) * Polynomial.X) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [σ_apply, finSuccEquiv_apply]
  | add p q hp hq => rw [map_add, map_add, Polynomial.map_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, hp, map_mul, line_X, aeval_X]

theorem hc_self {p : MvPolynomial (Fin (d + 1)) k} {j : ℕ} (hp : p.IsHomogeneous j) :
    homogeneousComponent j p = p := by
  ext β
  rw [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · exact (hp.coeff_eq_zero h).symm

theorem eq_C_of_hom0 {q : MvPolynomial (Fin d) k} (hq : q.IsHomogeneous 0) : q = C (eval 0 q) := by
  ext β
  rw [CompatibilityTheory.MvPolynomial.coeff_C]
  by_cases h : β = 0
  · subst h; rw [if_pos rfl, MvPolynomial.eval_zero, CompatibilityTheory.MvPolynomial.constantCoeff_eq]
  · rw [if_neg (Ne.symm h)]
    apply hq.coeff_eq_zero
    intro h2
    exact h ((Finsupp.degree_eq_zero_iff β).1 h2)

theorem lead_hom (u : Fin (d + 1) → k) (hu : u 0 ≠ 0) (p : MvPolynomial (Fin (d + 1)) k) (j : ℕ)
    (hp : p.IsHomogeneous j) :
    (finSuccEquiv k d (σ u hu p)).natDegree ≤ j ∧
      (finSuccEquiv k d (σ u hu p)).coeff j = C (eval u p) := by
  have hg : ∀ i, (gσ u i).IsHomogeneous 1 := by
    intro i
    cases i using Fin.cases with
    | zero => exact isHomogeneous_C_mul_X _ _
    | succ i => exact (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)
  have hσp : (σ u hu p).IsHomogeneous j := by
    have := hp.aeval (g := gσ u) hg
    simpa [σ_apply] using this
  refine ⟨?_, ?_⟩
  · rw [natDegree_finSuccEquiv]
    by_cases h0 : σ u hu p = 0
    · rw [h0]; simp
    · exact (degreeOf_le_totalDegree _ _).trans (hσp.totalDegree h0).le
  · have h1 := hσp.finSuccEquiv_coeff_isHomogeneous j 0 (by simp)
    rw [eq_C_of_hom0 h1]
    congr 1
    have h2 := congrArg (fun q : Polynomial k => q.coeff j) (line u hu p)
    simp only [Polynomial.coeff_map] at h2
    rw [h2, PadicSections.G.FunctionFieldLanglands.HomogeneousComponentCoeff.coeff_aeval_C_mul_X_eq_homogeneousComponent₂, hc_self hp]
    rfl

theorem sum_hc (F : MvPolynomial (Fin (d + 1)) k) (D : ℕ) (hD : F.totalDegree ≤ D) :
    ∑ j ∈ Finset.range (D + 1), homogeneousComponent j F = F := by
  conv_rhs => rw [← sum_homogeneousComponent F]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
  intro j _ hj'
  simp only [Finset.mem_range, not_lt] at hj'
  exact homogeneousComponent_eq_zero _ _ (by omega)

theorem lead (u : Fin (d + 1) → k) (hu : u 0 ≠ 0) (F : MvPolynomial (Fin (d + 1)) k) (D : ℕ)
    (hD : F.totalDegree ≤ D) :
    (finSuccEquiv k d (σ u hu F)).natDegree ≤ D ∧
      (finSuccEquiv k d (σ u hu F)).coeff D = C (eval u (homogeneousComponent D F)) := by
  have e : finSuccEquiv k d (σ u hu F) =
      ∑ j ∈ Finset.range (D + 1), finSuccEquiv k d (σ u hu (homogeneousComponent j F)) := by
    conv_lhs => rw [← sum_hc F D hD]
    rw [map_sum, map_sum]
  rw [e]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_), ?_⟩
  · exact (lead_hom u hu _ j (homogeneousComponent_isHomogeneous j F)).1.trans
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single D]
    · exact (lead_hom u hu _ D (homogeneousComponent_isHomogeneous D F)).2
    · intro j hj hjD
      have hjlt : j < D := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hjD
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((lead_hom u hu _ j (homogeneousComponent_isHomogeneous j F)).1.trans_lt hjlt)
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self D)) h

theorem monic_scaled (u : Fin (d + 1) → k) (hu : u 0 ≠ 0) (F : MvPolynomial (Fin (d + 1)) k) (D : ℕ)
    (hD : F.totalDegree ≤ D) (hc0 : eval u (homogeneousComponent D F) ≠ 0) :
    (finSuccEquiv k d (C (eval u (homogeneousComponent D F))⁻¹ * σ u hu F)).Monic := by
  obtain ⟨h1, h2⟩ := lead u hu F D hD
  rw [map_mul, finSuccEquiv_C_eq_C_C]
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one D
  · exact (Polynomial.natDegree_C_mul_le _ _).trans h1
  · rw [Polynomial.coeff_C_mul, h2, ← C_mul, inv_mul_cancel₀ hc0, C_1]

end PadicSections.G.FunctionFieldLanglands.MonicLinearCoordinateChange
