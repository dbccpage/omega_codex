import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
theorem galois_exists_primitive_element_conjugates_perm (R F Ω : Type) [CommRing R] [Field F] [Field Ω] [Algebra R F] [Algebra F Ω] [Algebra R Ω] [IsScalarTower R F Ω] [IsGalois F Ω]
    [IsDomain R] [FaithfulSMul R F] [Algebra.IsAlgebraic R F] {S : Set Ω} (hS : S.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → Ω ≃ₐ[F] Ω) (o : ι) (γ : Ω), s o = 1 ∧ (∀ i, IsIntegral R (s i γ)) ∧ Function.Injective (s · γ) ∧ γ ∈ adjoin F S ∧
      ∀ σ : Ω ≃ₐ[F] Ω, ∃ e : ι ≃ ι, ∀ i, ∀ f ∈ adjoin F S, σ (s i f) = s (e i) f := by
  classical
  have := hS.to_subtype
  have : FiniteDimensional F (adjoin F S) := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F (adjoin F S)
  have : Algebra.IsAlgebraic R Ω := Algebra.IsAlgebraic.trans R F Ω
  obtain ⟨r, r0, hr⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) (α : Ω)).exists_integral_multiple
  have l : ∀ φ : adjoin F S →ₐ[F] Ω, ∃ s : Ω ≃ₐ[F] Ω, (∀ x : adjoin F S, s x = φ x) ∧ (φ = (adjoin F S).val → s = 1) := fun φ => by
    by_cases h : φ = (adjoin F S).val
    · exact ⟨1, fun x => by simp [h], fun _ => rfl⟩
    · exact ⟨AlgEquiv.ofBijective (φ.liftNormal Ω) (Algebra.IsAlgebraic.algHom_bijective _), fun x => φ.liftNormal_commutes Ω x, fun e => (h e).elim⟩
  choose s hs h1 using l
  have m : r • (α : Ω) = algebraMap R F r • (α : Ω) := (algebraMap_smul F r _).symm
  refine ⟨_, inferInstance, s, _, r • (α : Ω), h1 _ rfl, fun i => hr.map ((s i).restrictScalars R).toAlgHom, fun i j e => ?_, m ▸ smul_mem _ α.2, fun σ => ?_⟩
  · simp only [m, map_smul, hs] at e
    have e' := smul_right_injective Ω (by simpa using r0) e
    have := (Field.primitive_element_iff_algHom_eq_of_eval' F Ω (fun x => by
      rw [IntermediateField.minpoly_eq]; exact Normal.splits (F := F) inferInstance (x : Ω)) α).1 hα
    exact this e'
  · refine ⟨AlgEquiv.arrowCongr AlgEquiv.refl σ, fun i f hf => ?_⟩
    rw [hs _ ⟨f, hf⟩, hs _ ⟨f, hf⟩]; rfl
def indicatorRootPolynomial {A ι : Type} [CommRing A] [Fintype ι] (a g : ι → A) : A[X] := ∏ i, (C (a i) * X + C (1 - a i - a i * g i))
theorem map_coeff_indicatorRootPolynomial {A A' ι : Type} [CommRing A] [CommRing A'] [Fintype ι] (a g : ι → A) (f : A →+* A') (k : ℕ) :
    f ((indicatorRootPolynomial a g).coeff k) = (indicatorRootPolynomial (f ∘ a) (f ∘ g)).coeff k := by
  rw [← coeff_map]; simp [indicatorRootPolynomial, Polynomial.map_prod]
theorem natDegree_indicatorRootPolynomial_lt {A ι : Type} [CommRing A] [Fintype ι] (a g : ι → A) : (indicatorRootPolynomial a g).natDegree < Fintype.card ι + 1 :=
  Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => natDegree_linear_le).trans (by simp)))
theorem indicatorRootPolynomial_coeff_card {A ι : Type} [CommRing A] [Fintype ι] (a g : ι → A) : (indicatorRootPolynomial a g).coeff (Fintype.card ι) = ∏ i, a i := by
  have := coeff_prod_of_natDegree_le Finset.univ (fun i => C (a i) * X + C (1 - a i - a i * g i)) 1 fun i _ => natDegree_linear_le
  simpa only [indicatorRootPolynomial, mul_one, Finset.card_univ, coeff_add, coeff_C_mul, coeff_X_one, coeff_C_succ, add_zero] using this
theorem indicatorRootPolynomial_ne_zero {A ι : Type} [Field A] [Fintype ι] (a g : ι → A) (h : ∀ i, a i = 0 ∨ a i = 1) : indicatorRootPolynomial a g ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => by
    rcases h i with h | h
    · simp [h]
    · intro e; simpa [h, coeff_C_succ] using congrArg (coeff · (0 + 1)) e
theorem eval_indicatorRootPolynomial_eq_zero {A ι : Type} [CommRing A] [Fintype ι] (a g : ι → A) {i : ι} (h : a i = 1) : (indicatorRootPolynomial a g).eval (g i) = 0 := by
  rw [indicatorRootPolynomial, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])
theorem exists_polynomial_of_tendsto_natDegree_le {K T : Type} [NormedField K] (U : Set T) (z ψ : T → K) (hU : (z '' U).Infinite) (m : ℕ) (q : ℕ → K[X]) (hq : ∀ n, (q n).natDegree ≤ m)
    (h : ∀ V ∈ U, Tendsto (fun n => (q n).eval (z V)) atTop (𝓝 (ψ V))) : ∃ r : K[X], ∀ V ∈ U, ψ V = r.eval (z V) := by
  classical
  obtain ⟨s, hs, c⟩ := hU.exists_subset_card_eq (m + 1)
  have : ∀ a, ∃ b, a ∈ s → Tendsto (fun n => (q n).eval a) atTop (𝓝 b) := fun a => by
    by_cases k : a ∈ s
    · obtain ⟨V, v, rfl⟩ := hs k; exact ⟨_, fun _ => h V v⟩
    · exact ⟨0, fun l => (k l).elim⟩
  choose b hb using this
  refine ⟨Lagrange.interpolate s id b, fun V v => tendsto_nhds_unique (h V v) ?_⟩
  have e : ∀ n, (q n).eval (z V) = (Lagrange.interpolate s id fun i => (q n).eval i).eval (z V) := fun n => by
    congr 1
    exact Lagrange.eq_interpolate (v := id) (Set.injOn_id _) ((degree_le_of_natDegree_le (hq n)).trans_lt (by rw [c]; exact_mod_cast Nat.lt_succ_self m))
  simp only [e, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  exact tendsto_finsetSum _ fun i hi => (hb i hi).mul_const _
end ProPGrothendieck.SenTheoryCharts
