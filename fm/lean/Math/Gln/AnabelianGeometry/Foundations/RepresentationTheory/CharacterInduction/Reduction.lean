import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CharacterInduction.InducedClassFunction
import Gln.AnabelianGeometry.Foundations.FieldTheory.Embeddings.PadicComplexIsomorphism
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR CosetSums InductionInGroup BrauerInductionTensorProduct LogarithmicDerivative InducedMonomialCharacters
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [Finite G]
theorem ld_prod_induced_characters {ι : Type} (S : Finset ι) {U : ι → Subgroup G} {μ : ι → G → PadicAlgClosureIntegers₅ l} (h : ∀ i, IsMultiplicativeOn₄ (U i) (o1 (μ i))) (g : (⊤ : Subgroup G)) :
    IsNegLogDerivative ((∏ i ∈ S, ik (U i) ⊤ (k1 (o1 (μ i))) g).map (algebraMap _ (PadicAlgClosure₃ l))) (∑ i ∈ S, sr 1 fun j => InducedMonomialCharacters.id ⊤ (U i) (fun x => (μ i x : PadicAlgClosure₃ l)) (g ^ j)) := by
  rw [Polynomial.map_prod]
  refine isNegLogDerivative_prod _ _ _ fun i _ => ?_
  have m := isMultiplicativeOn_rankOne_iff.1 (h i)
  convert ld (f := o1 fun x => (μ i x : PadicAlgClosure₃ l)) (isMultiplicativeOn_rankOne_iff.2 ⟨by simp [m.1], fun x a y b => by simp [m.2 x a y b]⟩) g using 1
  · obtain ⟨j, _, y, m, -, -, -, e⟩ := exists_inducedFactor_eq_prod_expand ((U i).subgroupOf ⊤) g
    rw [ik_eq_ig_subgroupOf, ik_eq_ig_subgroupOf, e, e, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun j _ => by rw [map_expand, k1_o1, k1_o1]; simp
  · simp [o1]
theorem exists_induced_trace_eq (e : ℂ →+* PadicAlgClosure₃ l) {E : Subgroup G} {d : ℕ} (ρ : E →* GL (Fin d) ℂ) : ∃ f : MatrixValuedFunction G (PadicAlgClosure₃ l) d, IsMultiplicativeOn₄ E f ∧
    ∀ g, InducedMonomialCharacters.id ⊤ E (fun x => (f x).trace) g = e (GreenBrauerCharacters.inducedClassFunction₂ E (fun x => (ρ x).val.trace) g) := by
  have hf : IsMultiplicativeOn₄ E fun x => if h : x ∈ E then e.mapMatrix (ρ ⟨x, h⟩).val else 0 := ⟨by
    simp only [dif_pos E.one_mem]; rw [show (⟨1, E.one_mem⟩ : E) = 1 from rfl, map_one, Units.val_one, map_one], fun x a y b => by
    simp only [dif_pos a, dif_pos b, dif_pos (E.mul_mem a b)]; rw [← map_mul, ← Units.val_mul, ← map_mul]; rfl⟩
  refine ⟨_, hf, fun g => ?_⟩
  let := Fintype.ofFinite G
  rw [GreenBrauerCharacters.inducedClassFunction₂, map_mul, map_inv₀, map_natCast, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), top (cj hf), finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold zx
  split_ifs with h
  · simp [h, Matrix.trace]
  · simp
theorem characterInduction_implication_holds : BrauerMonomialityImplication := by
  intro hB hM l _ G _ _
  have : Algebra.IsAlgebraic ℚ HR.Qb := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, -⟩ := padic_complex_isomorphism_holds l (IsAlgClosed.lift (R := ℚ) (M := PadicAlgClosure₃ l) (S := HR.Qb)).toRingHom (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := HR.Qb)).toRingHom
  obtain ⟨n, E, φ, h1, h2, h3⟩ := hB G
  choose a b ρ σ h2 using h2
  choose f f1 f2 using fun i => exists_induced_trace_eq e.symm.toRingHom (ρ i)
  choose f' f3 f4 using fun i => exists_induced_trace_eq e.symm.toRingHom (σ i)
  obtain ⟨ι, _, U, μ, a1, a2⟩ := mon hM E h1 a f f1
  obtain ⟨ι', _, U', μ', b1, b2⟩ := mon hM E h1 b f' f3
  have k : ∀ g, ∑ i, InducedMonomialCharacters.id ⊤ (U i) (fun x => (μ i x : PadicAlgClosure₃ l)) g = 1 + ∑ i, InducedMonomialCharacters.id ⊤ (U' i) (fun x => (μ' i x : PadicAlgClosure₃ l)) g := fun g => by
    rw [← a2, ← b2, ← map_one e.symm.toRingHom, ← h3 g, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [f2, f4, ← map_add, GreenBrauerCharacters.inducedClassFunction₂, GreenBrauerCharacters.inducedClassFunction₂, GreenBrauerCharacters.inducedClassFunction₂, ← mul_add, ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp [h2]
  have q : ∀ g, ∏ i, ik (U i) ⊤ (k1 (o1 (μ i))) g = (1 - X) * ∏ i, ik (U' i) ⊤ (k1 (o1 (μ' i))) g := fun g => by
    refine map_injective (algebraMap _ (PadicAlgClosure₃ l)) Subtype.val_injective (Polynomial.ext fun n => ?_)
    have := (ld_prod_induced_characters Finset.univ (fun i => (a1 i).2) g).uq ((isNegLogDerivative_expand_linear 1 le_rfl 1).mul (ld_prod_induced_characters Finset.univ (fun i => (b1 i).2) g)) (n + 1) fun j _ hj => by
      simpa [sr, Nat.ne_of_gt hj] using k (g ^ j)
    have := X_pow_dvd_iff.1 this n n.lt_succ_self
    rw [coeff_sub, sub_eq_zero] at this
    rw [this]; simp
  let T := (Fintype.equivFin (ι ⊕ ι')).symm
  refine ⟨_, fun i => Sum.elim U U' (T i), fun i => Sum.elim μ μ' (T i), Finset.univ.filter fun i => (T i).isLeft, fun i => ?_, fun g => ?_⟩
  · beta_reduce
    cases T i
    exacts [a1 _, b1 _]
  rw [Finset.compl_filter, Finset.prod_filter, Finset.prod_filter, T.prod_comp fun i => if i.isLeft then ik (Sum.elim U U' i) ⊤ (k1 (o1 (Sum.elim μ μ' i))) g else 1,
    T.prod_comp fun i => if ¬ i.isLeft then ik (Sum.elim U U' i) ⊤ (k1 (o1 (Sum.elim μ μ' i))) g else 1]
  simpa using q g
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
