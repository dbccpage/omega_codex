import Gln.ForMathlib.LinearAlgebra.Spectrum.Diagonalizable
import Gln.ForMathlib.LinearAlgebra.Spectrum.Semisimple
import Gln.ForMathlib.LinearAlgebra.BlockMatrix.TensorPower
import Gln.ForMathlib.LinearAlgebra.BaseChange.MatrixSpan
import Gln.ForMathlib.LinearAlgebra.Subspace.Avoidance
import Gln.ForMathlib.LinearAlgebra.Rank.Basic
import Gln.ForMathlib.LinearAlgebra.Nilpotent.Basic
import Gln.ForMathlib.Polynomial.Homogeneous.Direction
import Gln.ForMathlib.CommutativeAlgebra.Submodule.Powers

open Polynomial Module

noncomputable section

namespace Matrix

variable {ι K K' : Type} [Fintype ι] [DecidableEq ι] [Field K] [Field K']
    {A B : Matrix ι ι K} {m : ℕ}

abbrev minpolyDegree (A : Matrix ι ι K) : ℕ := (minpoly K A).natDegree

theorem minpolyDegree_le_card : A.minpolyDegree ≤ Fintype.card ι := by
  simpa using natDegree_le_of_dvd A.minpoly_dvd_charpoly A.charpoly_monic.ne_zero

theorem minpolyDegree_conj (W : GL ι K) : (W.1 * A * W⁻¹.1).minpolyDegree = A.minpolyDegree :=
  congrArg natDegree
    (minpoly.algEquiv_eq (MulSemiringAction.toAlgEquiv K _ (ConjAct.toConjAct W)) A)

theorem finrank_adjoin_singleton : finrank K (Algebra.adjoin K {A}) = A.minpolyDegree := by
  have span : .span K (.range fun i : Fin A.minpolyDegree ↦
    A ^ i.1) = (Algebra.adjoin K {A}).toSubmodule := by
    classical
    simpa [Set.range_comp' (A ^ ·), Fin.range_val] using
      Submodule.span_range_natDegree_eq_adjoin (minpoly.monic A.isIntegral) (minpoly.aeval K A)
  rw [← Subalgebra.finrank_toSubmodule, ← span,
    finrank_span_eq_card (linearIndependent_pow A), Fintype.card_fin]

theorem minpolyDegree_le_of_mem_adjoin (mem : B ∈ Algebra.adjoin K {A}) :
    B.minpolyDegree ≤ A.minpolyDegree := by
  simpa only [← finrank_adjoin_singleton] using! Submodule.finrank_mono
    (s := (Algebra.adjoin K {B}).toSubmodule) (t := (Algebra.adjoin K {A}).toSubmodule)
      (Algebra.adjoin_singleton_le mem)

theorem le_minpolyDegree_iff :
    m ≤ A.minpolyDegree ↔ ∃ r : Fin m → ι × ι, det (of fun i j ↦ (A ^ i.1).vec (r j)) ≠ 0 := by
  have independent_iff : m ≤ A.minpolyDegree ↔ LinearIndependent K fun i : Fin m ↦ A ^ i.1 := by
    refine ⟨fun le ↦ (linearIndependent_pow (K := K) A).comp (Fin.castLE le)
      (Fin.castLE_injective le),
      fun independent ↦ ?_⟩
    let a : Algebra.adjoin K {A} := ⟨A, Algebra.self_mem_adjoin_singleton K A⟩
    have inside : LinearIndependent K fun i : Fin m ↦ a ^ i.1 :=
      .of_comp (Subalgebra.val _).toLinearMap independent
    simpa [finrank_adjoin_singleton] using inside.fintype_card_le_finrank
  rw [independent_iff, ← (vecEquiv ι K).toLinearMap.linearIndependent_iff (by simp)]
  exact linearIndependent_iff_exists_det_ne_zero

theorem minpolyDegree_map (φ : K →+* K') : (A.map φ).minpolyDegree = A.minpolyDegree := by
  refine eq_of_forall_le_iff fun m ↦ ?_
  simp only [le_minpolyDegree_iff, ← Matrix.map_pow, ← map_ne_zero φ (a := det _), φ.map_det]
  rfl

section Forms

open MvPolynomial hiding X C eval aeval

theorem exists_isHomogeneous_forall_minpolyDegree_le (A : Matrix ι ι K) :
    ∃ d ≤ Fintype.card ι ^ 2, ∃ P : MvPolynomial (ι × ι) K, P.IsHomogeneous d ∧ P.eval A.vec ≠ 0 ∧
      ∀ B : Matrix ι ι K, P.eval B.vec ≠ 0 → A.minpolyDegree ≤ B.minpolyDegree := by
  set m := A.minpolyDegree
  obtain ⟨r, ne⟩ := le_minpolyDegree_iff.1 (le_refl m)
  let G : Matrix ι ι (MvPolynomial (ι × ι) K) := of fun a b ↦ .X (b, a)
  let P := det (of fun i j ↦ (G ^ i.1).vec (r j))
  have value (B : Matrix ι ι K) : P.eval B.vec = det (of fun i j ↦ (B ^ i.1).vec (r j)) := by
    have generic : (MvPolynomial.eval B.vec).mapMatrix G = B := ext fun _ _ ↦ eval_X _
    conv_rhs => rw [← generic]
    simp only [P, RingHom.map_det, ← map_pow]
    rfl
  have power (i : ℕ) (a b) : ((G ^ i) a b).IsHomogeneous i := by
    induction i generalizing b with
    | zero => by_cases eq : a = b <;> simp [eq, isHomogeneous_one, isHomogeneous_zero]
    | succ i ih => exact pow_succ G i ▸ .sum _ _ _ fun k _ ↦ (ih k).mul (isHomogeneous_X ..)
  have degree_le := calc ∑ i : Fin m, i.1
    _ ≤ m * m := by simpa using Finset.sum_le_card_nsmul .univ _ _ fun (i : Fin m) _ ↦ i.is_le'
    _ ≤ Fintype.card ι ^ 2 := by grw [sq, show m ≤ _ from minpolyDegree_le_card]
  exact ⟨_, degree_le, P, isHomogeneous_det_of_rows fun i j ↦ power .., value A ▸ ne,
    fun B ne ↦ le_minpolyDegree_iff.2 ⟨r, value B ▸ ne⟩⟩

theorem exists_apply_tensorPower_ne_zero (A : Matrix ι ι K) :
    ∃ d ≤ Fintype.card ι ^ 2, ∃ f : Matrix (Fin d → ι) (Fin d → ι) K →ₗ[K] K,
      f (tensorPower _ A) ≠ 0 ∧
      ∀ B : Matrix ι ι K, f (tensorPower _ B) ≠ 0 → A.minpolyDegree ≤ B.minpolyDegree := by
  obtain ⟨d, d_le, P, form, detects⟩ := A.exists_isHomogeneous_forall_minpolyDegree_le
  obtain ⟨c, eq⟩ : ∃ c : (Fin d → ι × ι) → K, ∑ s, c s • ∏ i, .X (s i) = P := by
    rw [← Submodule.mem_span_range_iff_exists_fun, ← Submodule.span_range_pow]
    exact Submodule.mem_span_range_pow_iff.2 ⟨P, form, by simp⟩
  let f := ∑ s, c s • entryLinearMap K K (fun i ↦ (s i).2) fun i ↦ (s i).1
  have value (B) : f (tensorPower _ B) = P.eval B.vec := by simp [f, ← eq, tensorPower]
  exact ⟨d, d_le, f, by simpa only [value] using detects⟩

theorem exists_grid_point_minpolyDegree_maximal [CharZero K] {κ : Type} [Fintype κ]
    (g : (κ → K) →ₗ[K] Matrix ι ι K) (x₀ : κ → K) :
    ∃ k : κ → ℕ, (∀ j, k j ≤ Fintype.card ι ^ 2) ∧
      ∀ x, (g x).minpolyDegree ≤ (g fun j ↦ x₀ j + k j).minpolyDegree := by
  classical
  obtain ⟨x, largest⟩ := Set.Finite.exists_maximalFor' (fun x ↦ (g x).minpolyDegree) .univ
    ((Set.finite_Iic _).subset (Set.forall_mem_image.2 fun _ _ ↦ minpolyDegree_le_card))
    Set.univ_nonempty
  obtain ⟨d, d_le, P, form, ne, detects⟩ := (g x).exists_isHomogeneous_forall_minpolyDegree_le
  let M := LinearMap.toMatrix' ((vecEquiv ι K).toLinearMap ∘ₗ g)
  let Q := bind₁ M.toMvPolynomial P
  have value (y) : Q.eval y = P.eval (g y).vec :=
    (aeval_bind₁ y _ P).trans (by simp +unfoldPartialApp [M, toMvPolynomial_eval_eq_apply, vec])
  have degree_le : Q.totalDegree ≤ Fintype.card ι ^ 2 :=
    (form.aeval _ M.toMvPolynomial_isHomogeneous).totalDegree_le.trans (by simpa)
  obtain ⟨k, k_le, value_ne⟩ := exists_eval_add_natCast_ne_zero (ne_zero_of_map (value x ▸ ne))
    degree_le Nat.cast_injective.injOn x₀
  exact ⟨k, k_le, fun _ ↦ (largest.le trivial).trans (detects _ (value _ ▸ value_ne))⟩

end Forms

variable [CharZero K]

theorem IsDiagonalizable.exists_mem_adjoin_smul_add_of_commute [IsAlgClosed K]
    (hA : A.IsDiagonalizable) (commute : Commute A B) :
    ∃ c : ℕ, A ∈ Algebra.adjoin K {(c : K) • A + B} := by
  let T := spectrum K A ×ˢ spectrum K B
  have finite : T.Finite := A.finite_spectrum.prod B.finite_spectrum
  obtain ⟨c, general⟩ : ∃ c : ℕ, ↑c ∉ T.image2 (fun p q ↦ (q.2 - p.2) / (p.1 - q.1)) T :=
    ((finite.image2 _ finite).preimage Nat.cast_injective.injOn).exists_notMem
  have determined (p q : T) (eq : c * p.1.1 + p.1.2 = c * q.1.1 + q.1.2) : p.1.1 = q.1.1 :=
    by_contra fun ne ↦
    general ⟨p, p.2, q, q.2, div_eq_of_eq_mul (sub_ne_zero.2 ne) (by linear_combination -eq)⟩
  obtain ⟨f, hf⟩ : ∃ f : K → K, (fun p : T ↦ p.1.1) = f ∘ fun p ↦ c * p.1.1 + p.1.2 :=
    (Function.factorsThrough_iff _).1 determined
  have commute' : Commute A ((c : K) • A + B) := ((Commute.refl A).smul_right _).add_right commute
  refine ⟨c, hA.mem_adjoin_of_commute commute' (f := f) fun a μ v ne eigen eigen' ↦ ?_⟩
  have eigen_B : B *ᵥ v = (μ - c * a) • v := by
    simp [sub_smul, ← eigen', add_mulVec, smul_mulVec, eigen, mul_smul]
  simpa using congrFun hf ⟨(a, μ - c * a), mem_spectrum_iff_exists_mulVec_eq.2 ⟨v, ne, eigen⟩,
    mem_spectrum_iff_exists_mulVec_eq.2 ⟨v, ne, eigen_B⟩⟩

theorem mem_adjoin_of_minpolyDegree_smul_add_le (hA : End.IsSemisimple A.mulVecLin)
    (commute : Commute A B)
    (largest : ∀ c : K, (c • A + B).minpolyDegree ≤ A.minpolyDegree) :
    B ∈ Algebra.adjoin K {A} := by
  let φ := algebraMap K (AlgebraicClosure K)
  obtain ⟨c, mem⟩ := (isSemisimple_map φ hA).isDiagonalizable.exists_mem_adjoin_smul_add_of_commute
    (commute.map φ.mapMatrix)
  let C := (c : K) • A + B
  have le : Algebra.adjoin K {A} ≤ Algebra.adjoin K {C} := Algebra.adjoin_singleton_le <|
    mem_adjoin_of_map_mem (K' := AlgebraicClosure K)
      (by simpa [C, Matrix.map_add, Matrix.map_smul'])
  have eq : Algebra.adjoin K {A} = Algebra.adjoin K {C} :=
    Subalgebra.eq_of_le_of_finrank_le le (by simpa only [finrank_adjoin_singleton] using largest c)
  simpa [C] using sub_mem (eq.ge (Algebra.self_mem_adjoin_singleton K C))
    (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton K A) c)

end Matrix
