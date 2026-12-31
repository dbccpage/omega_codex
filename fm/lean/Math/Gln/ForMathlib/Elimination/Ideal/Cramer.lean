import Gln.ForMathlib.Elimination.Size
import Gln.ForMathlib.LinearAlgebra.Determinant.Cramer
import Gln.ForMathlib.LinearAlgebra.SmallEntries.Relations
import Gln.ForMathlib.Polynomial.Homogeneous.Direction

namespace Size

open MvPolynomial Set

variable {k : Type*} [Field k] {σ : GrowthScale} {s g g' n : ℕ}

theorem card_support_le_of_totalDegree_le {R τ : Type*} [CommSemiring R] [Fintype τ]
    {P : MvPolynomial τ R}
    (card : Fintype.card τ ≤ σ.dim s) (deg : P.totalDegree ≤ σ s) : P.support.card ≤ σ (s + 2) :=
  (card_support_le_pow_of_totalDegree_le deg).trans <|
    GrowthScale.pow_le_size_succ_of_le_dim (GrowthScale.add_le le_rfl (σ.one_le s))
      (σ.le_dim_of_level_le card s.le_succ)

theorem mem_smallPolysOver_coeffs {R τ : Type*} [CommRing R] [Fintype τ] {P : MvPolynomial τ R}
    (card : Fintype.card τ ≤ σ s) (degree_le : P.totalDegree ≤ σ s) :
    P ∈ smallPolysOver (σ (s + 2)) P.coeffs τ := by
  refine mem_smallPolysOver_of_coeff card degree_le fun m ↦ ?_
  obtain zero | ne := eq_or_ne (P.coeff m) 0
  · exact zero.symm ▸ zero_mem_smallPolyValues
  · exact mem_smallPolyValues_of_mem (coeff_mem_coeffs m ne)

theorem mem_smallPolysOver_of_support_subset {R τ : Type*} [CommRing R] [Fintype τ]
    {P Q : MvPolynomial τ R} {U : Set R}
    (card : Fintype.card τ ≤ σ s) (degree : P.totalDegree ≤ σ s) (support : Q.support ⊆ P.support)
    (coeff_mem : ∀ m, Q.coeff m ∈ U) : Q ∈ smallPolysOver (σ (s + 2)) U τ :=
  mem_smallPolysOver_of_coeff card ((totalDegree_le_of_support_subset support).trans degree)
    fun m ↦ mem_smallPolyValues_of_mem (coeff_mem m)

section Cramer

variable {K ι : Type*} [Field K] {S : Set K}

theorem hasSmallLinearRelations_pi (ρ : Type*) (le : 2 * g ^ 2 ≤ g') :
    HasSmallLinearRelations g (smallPolyValues g' S)
      {f : ρ → K | ∀ r, f r ∈ smallPolyValues g S} := by
  refine ⟨zero_mem_smallPolyValues, fun m hm v hv free c hc ↦ ?_⟩
  obtain ⟨J, ne⟩ :=
    (Matrix.of v).transpose.exists_submatrix_id_det_ne_zero (Matrix.mulVec_injective_iff.2 free)
  let M := (Matrix.of v).submatrix id J
  have det_mem {N : Matrix (Fin m) (Fin m) K} (hN : ∀ i j,
    N i j ∈ smallPolyValues g S) : N.det ∈ smallPolyValues g' S :=
    smallPolyValues_mono
      (by nlinarith : m * (g + m) ≤ g') subset_rfl (det_mem_smallPolyValues_mul hN)
  refine ⟨M.det, det_mem fun i j ↦ hv i _, M.det_transpose ▸ ne, fun i ↦ ?_⟩
  have row (j) : (∑ l, c l • M l) j ∈ smallPolyValues g S := by
    simpa [M] using neg_mem_smallPolyValues (hc (J j))
  have eq : (M.updateRow i (∑ l, c l • M l)).det = M.det * c i :=
    (M.det_updateRow_sum i c).trans (mul_comm ..)
  exact eq ▸ det_mem fun l j ↦ M.updateRow_apply ▸ ite_mem.2 ⟨fun _ ↦ row j, fun _ ↦ hv l _⟩

theorem _root_.GrowthScale.two_mul_sq_le (σ : GrowthScale) (s : ℕ) : 2 * σ s ^ 2 ≤ σ (s + 2) :=
  GrowthScale.mul_le (σ.two_le _) (GrowthScale.pow_le_size_succ_of_le_dim le_rfl (σ.two_le_dim s))

theorem hasSmallLinearRelations_smallPolysOver (le : 2 * g ^ 2 ≤ g') :
    HasSmallLinearRelations g (smallPolyValues g' S) (smallPolysOver g S ι) :=
  ((hasSmallLinearRelations_pi _ le).preimage (.pi (lcoeff K)) fun _ _ eq ↦
    MvPolynomial.ext _ _ (congrFun eq)).mono
    subset_rfl fun _ ↦ coeff_mem_smallPolyValues

theorem _root_.HasSmallLinearRelations.of_boundedFractions {A : Type*} [AddCommGroup A] [Module K A]
    {V : Set A}
    (rel : HasSmallLinearRelations n (boundedFractions (σ s) S) V) (lt : n < σ s) :
    HasSmallLinearRelations n (smallPolyValues (σ (s + 2)) S) V := by
  refine ⟨zero_mem_smallPolyValues, fun m hm v hv free c hc ↦ ?_⟩
  obtain ⟨q, hq, ne, multiple⟩ := rel.exists_mul_mem m hm v hv free c hc
  obtain ⟨N, -, N_ne, clears⟩ :=
    exists_mul_mem_smallPolyValues_of_mem_boundedFractions (y := (Option.elim · q (q * c ·)))
    (by simp; omega) (Option.rec hq multiple)
  exact ⟨N * q, clears none, mul_ne_zero N_ne ne, fun i ↦ mul_assoc N q _ ▸ clears (some i)⟩

theorem exists_solution_mem_smallPolyValues {κ ρ : Type*} [Fintype κ]
    {v : κ → ρ → K} (card : Fintype.card κ ≤ σ s) (hv : ∀ k j, v k j ∈ smallPolyValues (σ s) S)
    {x : κ → K} (solves : ∀ j, ∑ k, x k * v k j = 0) {k₀ : κ} (ne_zero : x k₀ ≠ 0) :
    ∃ c : κ → K,
    (∀ k, c k ∈ smallPolyValues (σ (s + 2)) S) ∧ c k₀ ≠ 0 ∧ ∀ j, ∑ k, c k * v k j = 0 := by
  have spanned := (hasSmallLinearRelations_pi ρ (σ.two_mul_sq_le s)).mem_span
    (Nat.le_succ_of_le card) hv (x := x) (funext fun j ↦ by simpa using solves j)
  obtain ⟨c, ⟨small, eq⟩, ne⟩ :=
    Submodule.exists_apply_ne_zero_of_mem_span spanned (LinearMap.proj k₀) ne_zero
  exact ⟨c, small, ne, fun j ↦ by simpa using congrFun eq j⟩

end Cramer

section Equations

variable {A ι : Type*} [CommRing A] [Algebra k A] {S : Set k} {W : Set A} {w : ι → A}
    {P : MvPolynomial ι k}

theorem _root_.MvPolynomial.aeval_pi_apply {ρ : Type*} (w : ι → ρ → k) (P : MvPolynomial ι k)
    (r : ρ) : aeval w P r = eval (w · r) P :=
  comp_aeval_apply w (Pi.evalAlgHom k _ r) P

section Monomials

variable {R : Type*} [CommRing R] [Algebra R A] {P : MvPolynomial ι R}

theorem aeval_monomial_mem_smallPolyValues (hw : range w ⊆ W) (deg : P.totalDegree ≤ g)
    {m : ι →₀ ℕ} (hm : m ∈ P.support) : aeval w (monomial m (1 : R)) ∈ smallPolyValues g W :=
  map_mem_smallPolyValues (aeval w) (by simpa [MapsTo, range_subset_iff] using hw) <| zero_add g ▸
    monomial_mem_smallPolysOver_add (S := ∅) one_mem_smallPolyValues
      ((le_totalDegree hm).trans deg)

open Submodule in
theorem aeval_mem_span_smallPolyValues (degree : P.totalDegree ≤ g) :
    aeval w P ∈ span R (smallPolyValues g (range w)) :=
  span_mono (forall_mem_image.2 (forall_mem_image.2 fun _ ↦
    aeval_monomial_mem_smallPolyValues subset_rfl degree)) <|
    apply_mem_span_image_of_mem_span (aeval w).toLinearMap
      ((basisMonomials ι R).mem_span_repr_support P)

end Monomials

variable [Fintype ι]

section Kernel

variable {M : Type*} [AddCommGroup M] [Module k M] {V : Set M} {t : ℕ}
  {L : MvPolynomial ι k →ₗ[k] M}

theorem _root_.HasSmallLinearRelations.mem_span_smallPolysOver
    (rel : HasSmallLinearRelations (σ (s + 2)) (smallPolyValues (σ t) S) V) (le : s ≤ t)
    (card : Fintype.card ι ≤ σ.dim s) (deg : P.totalDegree ≤ σ s)
    (monomials : ∀ m ∈ P.support, L (monomial m 1) ∈ V) (zero : L P = 0) :
    P ∈ Submodule.span k
      {Q ∈ smallPolysOver (σ (t + 2)) S ι | Q.support ⊆ P.support ∧ L Q = 0} := by
  refine Submodule.span_mono ?_ <| rel.mem_span_small_ker_of_map_eq_zero (basisMonomials ι k) L
    (Nat.le_succ_of_le (card_support_le_of_totalDegree_le card deg))
    (fun m hm ↦ monomials m (mem_support_iff.2 hm)) zero
  rintro Q ⟨coeff_mem : ∀ m, Q.coeff m ∈ smallPolyValues (σ t) S, support, Q_zero⟩
  have degree : Q.totalDegree ≤ σ t :=
    σ.le_size_of_level_le ((totalDegree_le_of_support_subset support).trans deg) le
  exact ⟨mem_smallPolysOver_of_coeff (σ.le_size_of_le_dim card le) degree coeff_mem,
    support, Q_zero⟩

theorem _root_.HasSmallLinearRelations.eval_eq_zero
    (rel : HasSmallLinearRelations (σ (s + 2)) (smallPolyValues (σ t) S) V) (le : s ≤ t)
    (card : Fintype.card ι ≤ σ.dim s) (monomials : ∀ m, m.degree = n → L (monomial m 1) ∈ V)
    (hP : P.IsHomogeneous n) (hn : n ≤ σ s) (zero : L P = 0) {x : ι → k}
    (equations : ∀ Q ∈ smallPolysOver (σ (t + 2)) S ι, Q.IsHomogeneous n → L Q = 0 → eval x Q = 0) :
    eval x P = 0 := by
  have spanned := rel.mem_span_smallPolysOver le card (hP.totalDegree_le.trans hn)
    (fun m hm ↦ monomials m (of_not_not (mt hP.coeff_eq_zero (mem_support_iff.1 hm)))) zero
  refine LinearMap.eqOn_span (f := (aeval x).toLinearMap) (g := 0) ?_ spanned
  exact fun Q ⟨small, support, Q_zero⟩ ↦ equations Q small (hP.of_support_subset support) Q_zero

end Kernel

theorem mem_span_of_mem_vanishingIdeal {D : Set (ι → k)} (hD : ∀ y ∈ D, ∀ i, y i ∈ S)
    (card : Fintype.card ι ≤ σ.dim s) (deg : P.totalDegree ≤ σ s) (hP : P ∈ vanishingIdeal k D) :
    P ∈ Submodule.span k
      {Q ∈ smallPolysOver (σ (s + 8)) S ι | Q.support ⊆ P.support ∧ Q ∈ vanishingIdeal k D} := by
  let L : MvPolynomial ι k →ₗ[k] D → k := .pi fun y ↦ (aeval y.1).toLinearMap
  have kernel (Q) : Q ∈ vanishingIdeal k D ↔ L Q = 0 := by
    simp [L, _root_.funext_iff, mem_vanishingIdeal_iff]
  have cramer : HasSmallLinearRelations (σ (s + 2)) (smallPolyValues (σ (s + 6)) S)
      {f : D → k | ∀ y, f y ∈ smallPolyValues (σ (s + 2)) S} :=
    hasSmallLinearRelations_pi D ((σ.two_mul_sq_le _).trans (σ.mono (by omega)))
  simp only [kernel] at hP ⊢
  exact cramer.mem_span_smallPolysOver le_self_add card deg (fun _ hm y ↦
    aeval_monomial_mem_smallPolyValues (range_subset_iff.2 (hD y y.2))
      (σ.le_size_of_level_le deg le_self_add) hm) hP

end Equations

end Size
