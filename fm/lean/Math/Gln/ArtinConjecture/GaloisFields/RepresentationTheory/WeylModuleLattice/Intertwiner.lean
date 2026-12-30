import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModuleLattice.DominanceNormBound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModuleLattice.MonomialMatrices
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModuleLattice.RationalSpanLattice
set_option autoImplicit false
open scoped Matrix
open WeilDeligneTheory (Mat)
open UnitaryBaseChange.UClH UnitaryTraceComparison.Wt MvPolynomial
noncomputable section
namespace ArtinGaloisProofs.B3weyl
variable {n d : ℕ}

theorem cast_span {ι : Type} (S : Set (ι → ℚ)) (x : ι → ℚ) (hx : x ∈ Submodule.span ℚ S) :
    (fun i => (x i : ℂ)) ∈ Submodule.span ℂ ((fun y : ι → ℚ => fun i => (y i : ℂ)) '' S) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero =>
    have : (fun i => ((0 : ι → ℚ) i : ℂ)) = 0 := by ext i; simp
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (fun i => ((x + y) i : ℂ)) = (fun i => (x i : ℂ)) + fun i => (y i : ℂ) := by ext i; simp
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have : (fun i => ((c • x) i : ℂ)) = (c : ℂ) • fun i => (x i : ℂ) := by ext i; simp
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem exists_rational_polynomial_model {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) :
    ∃ (A Ai : Mat d ℂ) (N : ℕ) (Q : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℚ), A * Ai = 1 ∧ Ai * A = 1 ∧
      ∀ g : GL (Fin n) ℂ, ∀ i j, (A * ξ g * Ai) i j * g.val.det ^ N =
        eval (fun p => g.val p.1 p.2) (map (algebraMap ℚ ℂ) (Q i j)) := by
  obtain ⟨A, Ai, h1, h2, hK⟩ := UnitaryTraceFormula.RationalDefiniteModel.model h
  obtain ⟨N, P, hP⟩ := h.1
  have hP' : ∀ i j, ∀ g : GL (Fin n) ℂ, (A * ξ g * Ai) i j * g.val.det ^ N =
      eval (fun p => g.val p.1 p.2) (∑ k, ∑ l, C (A i k) * P k l * C (Ai l j)) := fun i j g => by
    simp only [Matrix.mul_apply, map_sum, map_mul, eval_C, ← hP, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  choose Q hQ using fun i j => UnitaryTraceFormula.RationalDefiniteModel.rat_poly (hP' i j) (fun g _ hg => hK _ g hg i j)
  refine ⟨A, Ai, N, Q, h1, h2, fun g i j => ?_⟩
  rw [hP' i j g, hQ i j]

theorem supp_bound (Q : Fin d → MvPolynomial (Fin n × Fin n) ℚ) :
    ∃ D : ℕ, ∀ j, ∀ m ∈ (Q j).support, ∀ p, m p ≤ D := by
  refine ⟨∑ j, ∑ m ∈ (Q j).support, ∑ p, m p, fun j m hm p => ?_⟩
  calc m p ≤ ∑ p, m p := Finset.single_le_sum (f := fun p => m p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
    _ ≤ ∑ m ∈ (Q j).support, ∑ p, m p :=
      Finset.single_le_sum (f := fun m : Fin n × Fin n →₀ ℕ => ∑ p, m p) (fun _ _ => Nat.zero_le _) hm
    _ ≤ _ := Finset.single_le_sum (f := fun j => ∑ m ∈ (Q j).support, ∑ p, m p) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)

def RowPolynomial (Q : Fin d → MvPolynomial (Fin n × Fin n) ℚ) (w : Fin d → ℂ) : MvPolynomial (Fin n × Fin n) ℂ :=
  ∑ j, C (w j) * map (algebraMap ℚ ℂ) (Q j)

theorem coeff_Fw_eq_sum (Q : Fin d → MvPolynomial (Fin n × Fin n) ℚ) (w : Fin d → ℂ) (m : Fin n × Fin n →₀ ℕ) :
    coeff m (RowPolynomial Q w) = ∑ j, w j * ((coeff m (Q j) : ℚ) : ℂ) := by
  simp [RowPolynomial, coeff_sum, coeff_C_mul, coeff_map]

theorem exponent_le_of_mem_support_Fw {D : ℕ} (Q : Fin d → MvPolynomial (Fin n × Fin n) ℚ) (hD : ∀ j, ∀ m ∈ (Q j).support, ∀ p, m p ≤ D)
    (w : Fin d → ℂ) : ∀ m ∈ (RowPolynomial Q w).support, ∀ p, m p ≤ D := fun m hm p => by
  rw [CompatibilityTheory.MvPolynomial.mem_support_iff, coeff_Fw_eq_sum] at hm
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have : coeff m (Q j) ≠ 0 := fun e => hj (by simp [e])
  exact hD j m (CompatibilityTheory.MvPolynomial.mem_support_iff.2 this) p

theorem eval_Fw_eq_mulVec_mul_det_pow {ξ : GL (Fin n) ℂ →* Mat d ℂ} {A Ai : Mat d ℂ} {N : ℕ}
    {Q : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℚ}
    (hQ : ∀ g : GL (Fin n) ℂ, ∀ i j, (A * ξ g * Ai) i j * g.val.det ^ N =
      eval (fun p => g.val p.1 p.2) (map (algebraMap ℚ ℂ) (Q i j)))
    (r0 : Fin d) (w : Fin d → ℂ) (x : GL (Fin n) ℂ) :
    eval (fun p => x.val p.1 p.2) (RowPolynomial (Q r0) w) = ((A * ξ x * Ai) *ᵥ w) r0 * x.val.det ^ N := by
  simp only [RowPolynomial, map_sum, map_mul, eval_C, ← hQ, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem det_pow_smul_coeff_eq_mulVec {ξ : GL (Fin n) ℂ →* Mat d ℂ} {A Ai : Mat d ℂ} {N : ℕ}
    {Q : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℚ} (hAi : Ai * A = 1)
    (hQ : ∀ g : GL (Fin n) ℂ, ∀ i j, (A * ξ g * Ai) i j * g.val.det ^ N =
      eval (fun p => g.val p.1 p.2) (map (algebraMap ℚ ℂ) (Q i j)))
    (r0 : Fin d) {D : ℕ} (hD : ∀ j, ∀ m ∈ (Q r0 j).support, ∀ p, m p ≤ D)
    (g : GL (Fin n) ℂ) (w : Fin d → ℂ) :
    g.val.det ^ N • (fun β : BoundedExponents₂ n D => coeff (toF β) (RowPolynomial (Q r0) ((A * ξ g * Ai) *ᵥ w))) =
      Tm D g.val *ᵥ (fun β => coeff (toF β) (RowPolynomial (Q r0) w)) := by
  have hz : C (g.val.det ^ N) * RowPolynomial (Q r0) ((A * ξ g * Ai) *ᵥ w) - bind₁ (sub g.val) (RowPolynomial (Q r0) w) = 0 := by
    refine poly_zero fun x => ?_
    rw [map_sub, map_mul, eval_C, eval_Fw_eq_mulVec_mul_det_pow hQ, eval_bind]
    have e1 : (fun p : Fin n × Fin n => eval (fun q => x.val q.1 q.2) (sub g.val p)) =
        fun p => (x * g).val p.1 p.2 := by
      funext p; rw [eval_sub]; rfl
    rw [e1, eval_Fw_eq_mulVec_mul_det_pow hQ, Units.val_mul, Matrix.det_mul, map_mul]
    have e2 : A * (ξ x * ξ g) * Ai = (A * ξ x * Ai) * (A * ξ g * Ai) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Ai A, hAi, Matrix.one_mul]
    rw [e2, ← Matrix.mulVec_mulVec (M := A * ξ x * Ai) (N := A * ξ g * Ai)]
    ring
  ext γ
  have := congrArg (coeff (toF γ)) (sub_eq_zero.1 hz)
  rw [CompatibilityTheory.MvPolynomial.coeff_C_mul, coeff_bind _ (exponent_le_of_mem_support_Fw (Q r0) hD w)] at this
  simpa using this

end ArtinGaloisProofs.B3weyl
