import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Defs

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {K : Type} [Field K]
private theorem ker_aeval_prod_le_span_eigenvectors {V : Type} [AddCommGroup V] [Module K V] (f : Module.End K V) (s : Finset K) :
    LinearMap.ker (aeval f (∏ k ∈ s, (X - C k))) ≤ Submodule.span K {x | ∃ k : K, f x = k • x} := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x hx; simp at hx; simp [hx]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime]
    · refine sup_le (fun x hx => Submodule.subset_span ⟨a, ?_⟩) ih
      simpa [sub_eq_zero] using hx
    · refine IsCoprime.prod_right fun k hk => isCoprime_X_sub_C_of_isUnit_sub ?_
      exact (sub_ne_zero.2 (fun e : a = k => ha (e ▸ hk))).isUnit
theorem aeval_mul_eq_mul_aeval_of_semiconj {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A] {a b u : A} (h : a * u = u * b) (g : R[X]) : aeval a g * u = u * aeval b g := by
  have hp : ∀ m : ℕ, a ^ m * u = u * b ^ m := fun m => (SemiconjBy.pow_right (show SemiconjBy u b a from h.symm) m).eq.symm
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mul, mul_add, hp, hq]
  | monomial m c => simp [aeval_monomial, ← Algebra.smul_def, hp]
theorem charpoly_eq_of_mul_GL_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) K} (P : GL (Fin n) K) (h : A * P = P * B) : A.charpoly = B.charpoly := by
  have : A = P * B * (P⁻¹ : GL (Fin n) K) := by rw [← h, mul_assoc, Units.mul_inv, mul_one]
  rw [this, Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
private theorem exists_perm_of_prod_X_sub_C_eq {n : ℕ} {v w : Fin n → K} (h : ∏ i, (X - C (v i)) = ∏ i, (X - C (w i))) : ∃ σ : Fin n ≃ Fin n, ∀ i, v (σ i) = w i := by
  classical
  have r : ∀ v : Fin n → K, (∏ i, (X - C (v i))).roots = Finset.univ.val.map v := fun v => by
    rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map v), Multiset.map_map]; rfl
  have e : Finset.univ.val.map v = Finset.univ.val.map w := by rw [← r, ← r, h]
  have c : ∀ c, Fintype.card {i // w i = c} = Fintype.card {i // v i = c} := fun c => by
    have := congrArg (Multiset.count c) e
    rw [Multiset.count_map, Multiset.count_map] at this
    simp only [Fintype.card_subtype, eq_comm (b := c)]
    exact this.symm
  exact ⟨Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (c a), fun i => Equiv.ofFiberEquiv_map _ i⟩
private theorem exists_diagonalization_of_eigenbasis {n : ℕ} (Θ : Matrix (Fin n) (Fin n) K) (b : Module.Basis (Fin n) K (Fin n → K)) (v : Fin n → K) (h : ∀ i, Θ.mulVec (b i) = v i • b i) :
    ∃ P : GL (Fin n) K, Θ * P = P * Matrix.diagonal v := by
  have := Module.Basis.invertibleToMatrix (Pi.basisFun K (Fin n)) b
  refine ⟨unitOfInvertible ((Pi.basisFun K (Fin n)).toMatrix b), ?_⟩
  ext i j
  have := congrFun (h j) i
  simp only [val_unitOfInvertible, Matrix.mul_diagonal]
  simpa [Matrix.mul_apply, Module.Basis.toMatrix_apply, Matrix.mulVec, dotProduct, mul_comm] using this
end
theorem ld_holds₂ : IntegralEigenbasisCriterion := by
  classical
  intro K _ _ n w Θ
  have cz : ∀ k : ℤ, (k : K[X]) = C (k : K) := fun k => by simp
  simp only [cz]
  constructor
  · rintro ⟨P, h⟩
    refine ⟨by rw [charpoly_eq_of_mul_GL_eq P h, Matrix.charpoly_diagonal], ?_⟩
    have e := aeval_mul_eq_mul_aeval_of_semiconj h (∏ k ∈ Finset.univ.image w, (X - C (k : K)))
    have z : aeval (Matrix.diagonal fun i => (w i : K)) (∏ k ∈ Finset.univ.image w, (X - C (k : K))) = 0 := by
      have := aeval_algHom_apply (Matrix.diagonalAlgHom (n := Fin n) (α := K) K) (fun i => (w i : K)) (∏ k ∈ Finset.univ.image w, (X - C (k : K)))
      refine this.trans ?_
      convert map_zero (Matrix.diagonalAlgHom (n := Fin n) (α := K) K)
      funext i
      rw [map_prod, Finset.prod_apply]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem w (Finset.mem_univ i)) (by simp)
    rw [z, mul_zero] at e
    exact (Units.mul_left_eq_zero P).1 e
  · rintro ⟨h1, h2⟩
    have sp : Submodule.span K {x | ∃ k : K, Matrix.toLinAlgEquiv' Θ x = k • x} = ⊤ := by
      refine top_le_iff.1 (le_trans ?_ (ker_aeval_prod_le_span_eigenvectors _ ((Finset.univ.image w).image (Int.cast : ℤ → K))))
      rw [Finset.prod_image (fun a _ b _ e => Int.cast_injective e), aeval_algHom_apply, h2, map_zero, LinearMap.ker_zero]
    obtain ⟨t, ts, tsp, tl⟩ := exists_linearIndependent K {x | ∃ k : K, Matrix.toLinAlgEquiv' Θ x = k • x}
    let b0 : Module.Basis t K (Fin n → K) := Module.Basis.mk tl (by rw [Subtype.range_coe, tsp, sp])
    let b := b0.reindex (b0.indexEquiv (Pi.basisFun K (Fin n)))
    have hb : ∀ i, ∃ k : K, Θ.mulVec (b i) = k • b i := fun i => by
      have : b i ∈ t := by simp [b, b0]
      simpa [Matrix.toLinAlgEquiv'_apply] using ts this
    choose v hv using hb
    obtain ⟨P, hP⟩ := exists_diagonalization_of_eigenbasis Θ b v hv
    obtain ⟨σ, hσ⟩ := exists_perm_of_prod_X_sub_C_eq (v := v) (w := fun i => (w i : K)) (by rw [← h1, charpoly_eq_of_mul_GL_eq P hP, Matrix.charpoly_diagonal])
    exact exists_diagonalization_of_eigenbasis Θ (b.reindex σ.symm) _ fun i => by simp [hv, hσ]
end ProPGrothendieck.SenTheoryCharts
