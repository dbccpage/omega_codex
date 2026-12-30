import Gln.ArtinConjecture.GaloisFields.Lattices.CoefficientLattices.LatticeIsomorphism
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.LatticeSpanEmbeddingMatrix

theorem norm_p_lt (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by
  have h := PadicComplex.norm_extends' (p := p) (p : ℚ_[p])
  have h2 : (p : ℂ_[p]) = (((algebraMap ℚ_[p] (PadicAlgCl p)) (p : ℚ_[p]) : PadicAlgCl p) : ℂ_[p]) := by simp
  rw [h2, h, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem exists_pow_small (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (x : ι → ℂ_[p]) :
    ∃ a : ℕ, ∀ i, ‖(p : ℂ_[p]) ^ a * x i‖ ≤ 1 := by
  have hp := norm_p_lt p
  have hp0 : 0 ≤ ‖(p : ℂ_[p])‖ := norm_nonneg _
  have h1 : ∀ i, ∃ a : ℕ, ‖(p : ℂ_[p])‖ ^ a * ‖x i‖ ≤ 1 := by
    intro i
    by_cases hx : x i = 0
    · exact ⟨0, by simp [hx]⟩
    · have hx' : 0 < ‖x i‖ := norm_pos_iff.2 hx
      obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hx') hp
      refine ⟨a, ?_⟩
      calc ‖(p : ℂ_[p])‖ ^ a * ‖x i‖ ≤ ‖x i‖⁻¹ * ‖x i‖ :=
            mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)
        _ = 1 := inv_mul_cancel₀ hx'.ne'
  choose a ha using h1
  refine ⟨∑ i, a i, fun i => ?_⟩
  rw [norm_mul, norm_pow]
  calc ‖(p : ℂ_[p])‖ ^ (∑ j, a j) * ‖x i‖ ≤ ‖(p : ℂ_[p])‖ ^ a i * ‖x i‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact pow_le_pow_of_le_one hp0 hp.le
          (Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i))
    _ ≤ 1 := ha i

section dec
variable {E L : Type} [Field E] [Field L] [Algebra E L]

def comp {κ : Type} (b : Module.Basis κ E L) {r c : Type} (A : Matrix r c L) (i : κ) : Matrix r c E :=
  Matrix.of fun a c => b.repr (A a c) i

theorem comp_mul_left {κ : Type} (b : Module.Basis κ E L) {r k c : Type} [Fintype k] (P : Matrix r k E)
    (A : Matrix k c L) (i : κ) : comp b (P.map (algebraMap E L) * A) i = P * comp b A i := by
  ext a c
  simp only [comp, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem comp_mul_right {κ : Type} (b : Module.Basis κ E L) {r k c : Type} [Fintype k] (A : Matrix r k L)
    (Q : Matrix k c E) (i : κ) : comp b (A * Q.map (algebraMap E L)) i = comp b A i * Q := by
  ext a c
  simp only [comp, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem sum_comp {κ : Type} (b : Module.Basis κ E L) {r s : Type} [Fintype r] [Fintype s] (A : Matrix r s L) :
    ∃ T : Finset κ, A = ∑ i ∈ T, b i • (comp b A i).map (algebraMap E L) := by
  classical
  refine ⟨Finset.univ.biUnion (fun ac : r × s => (b.repr (A ac.1 ac.2)).support), ?_⟩
  ext a c
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.map_apply, comp, Matrix.of_apply, smul_eq_mul]
  conv_lhs => rw [← b.linearCombination_repr (A a c)]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (s := Finset.univ.biUnion
    (fun ac : r × s => (b.repr (A ac.1 ac.2)).support))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_comm]
  · intro i hi
    exact Finset.mem_biUnion.2 ⟨(a, c), Finset.mem_univ _, hi⟩
  · intro i _
    exact zero_smul _ _

theorem exists_det_ne {κ : Type} [Infinite E] {n : Type} [Fintype n] [DecidableEq n] (C : κ → Matrix n n E)
    (T : Finset κ) (lam : κ → L) (h : (∑ i ∈ T, lam i • (C i).map (algebraMap E L)).det ≠ 0) :
    ∃ t : κ → E, (∑ i ∈ T, t i • C i).det ≠ 0 := by
  by_contra hc
  push Not at hc
  let F : MvPolynomial κ E := (∑ i ∈ T, (MvPolynomial.X i : MvPolynomial κ E) • (C i).map MvPolynomial.C).det
  have hF : F = 0 := by
    apply MvPolynomial.funext
    intro t
    rw [map_zero, ← hc t, RingHom.map_det]
    congr 1
    ext a c
    simp [Matrix.sum_apply]
  apply h
  have h2 := congrArg (MvPolynomial.eval₂Hom (algebraMap E L) lam) hF
  rw [map_zero, RingHom.map_det] at h2
  rw [← h2]
  congr 1
  ext a c
  simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
end dec

theorem intertwinerIntegralDescent_core : ArtinGalois.CoefficientLatticeShape.IntertwinerIntegralDescent := by
  unfold ArtinGalois.CoefficientLatticeShape.IntertwinerIntegralDescent
  intro p _ O I n n' P Q hO hP hQ hA0
  obtain ⟨A, A', h1, h2, hA⟩ := hA0
  obtain ⟨E, -, hE⟩ := hO
  have hnn : n = n' := by
    have e := Matrix.toLinearEquivRight'OfInv h2 h1
    simpa using e.finrank_eq
  subst hnn
  have hPE : ∀ j a b, P j a b ∈ E := fun j a b => ((hE _).1 (hP j a b)).1
  have hQE : ∀ j a b, Q j a b ∈ E := fun j a b => ((hE _).1 (hQ j a b)).1
  let PE : I → Matrix (Fin n) (Fin n) E := fun j => Matrix.of fun a b => ⟨P j a b, hPE j a b⟩
  let QE : I → Matrix (Fin n) (Fin n) E := fun j => Matrix.of fun a b => ⟨Q j a b, hQE j a b⟩
  have hPm : ∀ j, (PE j).map (algebraMap E ℂ_[p]) = P j := fun j => by ext a b; rfl
  have hQm : ∀ j, (QE j).map (algebraMap E ℂ_[p]) = Q j := fun j => by ext a b; rfl
  let bE := Module.Basis.ofVectorSpace E ℂ_[p]
  obtain ⟨T, hT⟩ := sum_comp bE A
  have hC : ∀ i j, PE j * comp bE A i = comp bE A i * QE j := by
    intro i j
    rw [← comp_mul_left, ← comp_mul_right, hPm, hQm, hA j]
  have hdet : A.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  rw [hT] at hdet
  have : Infinite E := Infinite.of_injective (algebraMap ℚ_[p] E) (algebraMap ℚ_[p] E).injective
  obtain ⟨t, ht⟩ := exists_det_ne (comp bE A) T (fun i => bE i) hdet
  obtain ⟨M0, hM0d⟩ : ∃ M0, M0 = ∑ i ∈ T, t i • comp bE A i := ⟨_, rfl⟩
  rw [← hM0d] at ht
  have hM0 : ∀ j, PE j * M0 = M0 * QE j := by
    intro j
    simp only [hM0d, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hC]
  have hu : IsUnit M0.det := isUnit_iff_ne_zero.2 ht
  have hi1 : M0 * M0⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hi2 : M0⁻¹ * M0 = 1 := Matrix.nonsing_inv_mul _ hu
  obtain ⟨a, ha⟩ := exists_pow_small p (fun x : (Fin n × Fin n) ⊕ (Fin n × Fin n) =>
    Sum.elim (fun y => ((M0 y.1 y.2 : E) : ℂ_[p])) (fun y => ((M0⁻¹ y.1 y.2 : E) : ℂ_[p])) x)
  have hpE : (p : ℂ_[p]) ∈ E := natCast_mem E p
  refine ⟨a + a, (p : ℂ_[p]) ^ a • M0.map (algebraMap E ℂ_[p]),
    (p : ℂ_[p]) ^ a • M0⁻¹.map (algebraMap E ℂ_[p]), ?_, ?_, ?_, ?_⟩
  · intro i j
    constructor
    · rw [hE]
      refine ⟨mul_mem (pow_mem hpE _) (M0 i j).2, ha (Sum.inl (i, j))⟩
    · rw [hE]
      refine ⟨mul_mem (pow_mem hpE _) (M0⁻¹ j i).2, ha (Sum.inr (j, i))⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, hi1, smul_smul, ← pow_add,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, hi2, smul_smul, ← pow_add,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · intro j
    rw [Matrix.mul_smul, Matrix.smul_mul, ← hPm, ← hQm, ← Matrix.map_mul, ← Matrix.map_mul, hM0]

end ArtinGaloisProofs.LatticeSpanEmbeddingMatrix
