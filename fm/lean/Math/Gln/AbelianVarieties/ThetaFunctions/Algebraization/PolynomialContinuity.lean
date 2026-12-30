import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.Defs

namespace ThetaAlgebraization

open CategoryTheory AlgebraicGeometry Limits MvPolynomial Five ThetaGeometricPoints
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : Qb →+* ℂ} {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ}
  {K F : Fld}
set_option linter.unusedSectionVars false
namespace HomogeneousPolynomialScaling

open Filter Topology

theorem scale {A Ω σ M : Type} [CommRing A] [CommRing Ω] [AddCommMonoid M] (e : A →+* Ω)
    {w : σ → M} (φ : Multiplicative M →* Ω) (x : σ → Ω) {p : MvPolynomial σ A} {d : M}
    (h : IsWeightedHomogeneous w p d) :
    eval₂ e (fun s => φ (.ofAdd (w s)) * x s) p = φ (.ofAdd d) * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← h (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum, ofAdd_sum, map_prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ofAdd_nsmul, map_pow]
  ring

noncomputable def pw {J Ω : Type} [CommRing Ω] (c : J → Ω) : Multiplicative (J →₀ ℕ) →* Ω where
  toFun d := d.toAdd.prod fun j n => c j ^ n
  map_one' := rfl
  map_mul' _ _ := Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem scale₁ {A Ω J : Type} {ι : J → Type} [CommRing A] [Field Ω] (e : A →+* Ω) {c : J → Ω}
    (hc : ∀ j, c j ≠ 0) (d : J →₀ ℕ) : ∃ t : Ω, t ≠ 0 ∧ ∀ (x : (Σ j, ι j) → Ω)
      (p : MvPolynomial (Σ j, ι j) A),
      IsWeightedHomogeneous (fun s : Σ j, ι j => Finsupp.single s.1 1) p d →
      eval₂ e (fun s => c s.1 * x s) p = t * eval₂ e x p :=
  ⟨pw c (.ofAdd d), Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hc j), fun x p h => by
    rw [← scale e (pw c) x h]
    congr 1
    funext s
    exact congrArg (· * x s) ((Finsupp.prod_single_index (h := fun j n => c j ^ n)
      (pow_zero _)).trans (pow_one _)).symm⟩

theorem scale₂ {A Ω σ : Type} [CommRing A] [CommRing Ω] (e : A →+* Ω) (c : Ω) (x : σ → Ω)
    {p : MvPolynomial σ A} {d : ℕ} (h : p.IsHomogeneous d) :
    eval₂ e (c • x) p = c ^ d * eval₂ e x p := by
  have := scale e (powersHom Ω c) x h
  simp only [powersHom_apply, toAdd_ofAdd, Pi.one_apply, pow_one] at this
  exact this

theorem ev_map {A Ω σ : Type} [CommRing A] [CommRing Ω] (e : A →+* Ω) (x : σ → A)
    (p : MvPolynomial σ A) : eval₂ e (fun s => e (x s)) p = e (eval x p) :=
  (eval₂_comp_left e (RingHom.id _) x p).symm

theorem exists_parts {A Ω σ : Type} [Field A] [Field Ω] (e : A →+* Ω) :
    ∃ (B : Type) (l : B → Ω →+ A) (π : B → MvPolynomial σ Ω → MvPolynomial σ A),
      (∀ b a x, l b (e a * x) = a * l b x) ∧ (∀ b p m, (π b p).coeff m = l b (p.coeff m)) ∧
      (∀ b p w, eval w (π b p) = l b (eval (fun s => e (w s)) p)) ∧
      ∀ p x, (∀ b, eval₂ e x (π b p) = 0) → eval x p = 0 := by
  classical
  let _ := e.toAlgebra
  let B := Module.Basis.ofVectorSpace A Ω
  have l1 : ∀ b a x, B.coord b (e a * x) = a * B.coord b x := fun b a x => by
    rw [← smul_eq_mul a, ← map_smul, Algebra.smul_def]; rfl
  refine ⟨_, fun b => (B.coord b).toAddMonoidHom,
    fun b p => ∑ m ∈ p.support, monomial m (B.coord b (p.coeff m)), l1, fun b p m => ?_,
    fun b p w => ?_, fun p x h => ?_⟩
  · simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with c
    · rfl
    · rw [not_not.1 c, map_zero]
  · rw [map_sum, eval_eq, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [eval_monomial, ← map_pow, ← map_prod]
    rw [mul_comm (p.coeff m), LinearMap.toAddMonoidHom_coe, l1, mul_comm]
    rfl
  · let S := p.support.biUnion fun m => (B.repr (p.coeff m)).support
    have k : ∀ m ∈ p.support, p.coeff m = ∑ b ∈ S, e (B.coord b (p.coeff m)) * B b := fun m hm => by
      conv_lhs => rw [← B.linearCombination_repr (p.coeff m), Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
          (fun m => (B.repr (p.coeff m)).support) hm) (fun i a => a • B i) fun _ _ => zero_smul _ _]
      exact Finset.sum_congr rfl fun b _ => Algebra.smul_def _ _
    rw [eval_eq, Finset.sum_congr rfl fun m hm => by rw [k m hm, Finset.sum_mul], Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have := congrArg (· * B b) (h b)
    simp only [eval₂_sum, eval₂_monomial, zero_mul, Finset.sum_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun m _ => mul_right_comm _ _ _

theorem cont {A σ X : Type} [CommRing A] [TopologicalSpace X] (e : A →+* ℂ) {g : X → σ → ℂ}
    (hg : ∀ s, Continuous fun x => g x s) (p : MvPolynomial σ A) :
    Continuous fun x => eval₂ e (g x) p := by
  simp only [eval₂_eq]
  fun_prop

end HomogeneousPolynomialScaling

open HomogeneousPolynomialScaling Filter Topology
end ThetaAlgebraization
