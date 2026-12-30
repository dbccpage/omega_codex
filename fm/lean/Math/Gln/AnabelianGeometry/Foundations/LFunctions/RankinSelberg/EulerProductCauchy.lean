import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2

theorem finite_nonneg_tuples_sum_eq {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    [LocallyFiniteOrder M] (k : ℕ) (E : M) : {a : Fin k → M | 0 ≤ a ∧ ∑ i, a i = E}.Finite :=
  (Set.finite_Icc (0 : Fin k → M) fun _ => E).subset fun a ha =>
    ⟨ha.1, fun i => ha.2 ▸ Finset.single_le_sum (fun j _ => ha.1 j) (Finset.mem_univ i)⟩

theorem apply_eq_zero_of_sum_apply_eq_zero {X : Type} {k : ℕ} {a : Fin k → X →₀ ℤ} (ha : 0 ≤ a) {V : X}
    (h : (∑ i, a i) V = 0) (i : Fin k) : a i V = 0 := by
  rw [Finsupp.finset_sum_apply] at h
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ha j V).1 h i (Finset.mem_univ i)

theorem sum_prod_eq_prod_sum_tuples {X R : Type} [CommRing R] {k : ℕ} (f : X → (Fin k → ℤ) → R) (E : X →₀ ℤ) :
    ∑ a ∈ (finite_nonneg_tuples_sum_eq k E).toFinset, ∏ V ∈ E.support, f V (fun i => a i V) =
      ∏ V ∈ E.support, ∑ b ∈ (finite_nonneg_tuples_sum_eq k (E V)).toFinset, f V b := by
  rw [← Finset.prod_coe_sort E.support fun V => ∑ b ∈ (finite_nonneg_tuples_sum_eq k (E V)).toFinset, f V b,
    Finset.prod_univ_sum]
  refine Finset.sum_bij (fun a _ (V : E.support) i => a i V) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Fintype.mem_piFinset] at ha ⊢
    intro V
    refine ⟨fun i => ha.1 i V, ?_⟩
    rw [← Finsupp.finset_sum_apply, ha.2]
  · intro a ha a' ha' h
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at ha ha'
    funext i
    ext V
    by_cases hV : V ∈ E.support
    · exact congrFun (congrFun h ⟨V, hV⟩) i
    · rw [Finsupp.notMem_support_iff] at hV
      rw [apply_eq_zero_of_sum_apply_eq_zero ha.1 (by rw [ha.2, hV]), apply_eq_zero_of_sum_apply_eq_zero ha'.1 (by rw [ha'.2, hV])]
  · intro p hp
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Fintype.mem_piFinset] at hp ⊢
    refine ⟨fun i => Finsupp.onFinset E.support
      (fun V => if h : V ∈ E.support then p ⟨V, h⟩ i else 0) (fun V h => by
        by_contra hV; exact h (dif_neg hV)), ⟨?_, ?_⟩, ?_⟩
    · intro i V
      show (0 : ℤ) ≤ _
      rw [Finsupp.onFinset_apply]
      split_ifs with h
      · exact (hp ⟨V, h⟩).1 i
      · exact le_rfl
    · ext V
      rw [Finsupp.finset_sum_apply]
      simp only [Finsupp.onFinset_apply]
      by_cases h : V ∈ E.support
      · simp only [dif_pos h]; exact (hp ⟨V, h⟩).2
      · simp only [dif_neg h, Finset.sum_const_zero]
        exact (Finsupp.notMem_support_iff.1 h).symm
    · funext V i
      rw [Finsupp.onFinset_apply, dif_pos V.2]
  · intro a _
    exact (Finset.prod_coe_sort E.support fun V => f V fun i => a i V).symm

theorem prod_one_sub_mul_prod_geometric_eq_one {R : Type} [CommRing R] (B : Multiset R) :
    (B.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod *
      (B.map fun a => PowerSeries.mk fun n => a ^ n).prod = 1 := by
  rw [← Multiset.prod_map_mul]
  refine Multiset.prod_eq_one fun x hx => ?_
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
  ext n
  rw [sub_mul, one_mul, mul_assoc]
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_succ_X_mul, pow_succ', PowerSeries.coeff_one]

theorem cauchy_euler_product_holds : SymmetricFunctionAlgebra.Cauchy → EulerProductRankinSelbergExpansion := by
  intro hC ka K Om _ _ _ _ gen K0 om ψ k hF m S A A' s s' d h
  haveI := hF.1
  have hfin := (FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K hF.2.1).1 d
  set f : P ka K → (Fin k → ℤ) → Om := fun V b => s V (Fin.append b 0) * s' V b with hf
  have hf0 : ∀ V, V ∉ S → f V 0 = 1 := fun V hV => by
    have e : (Fin.append (0 : Fin k → ℤ) (0 : Fin m → ℤ)) = 0 := by
      funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    simp only [hf, e, (h V hV).2.2.2.2.1.1, (h V hV).2.2.2.2.2.1, mul_one]
  have hloc : ∀ V, V ∉ S → ∀ n : ℤ, 0 ≤ n →
      ∑ b ∈ (finite_nonneg_tuples_sum_eq k n).toFinset, f V b = FunctionFieldLFunctionRoots.hC (A.mul A' V) n.toNat := by
    intro V hV n hn
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h V hV
    have e := hC Om k m _ _ _ _ h1 h2 h3 h4 h5 h6
    have e2 := prod_one_sub_mul_prod_geometric_eq_one (A.mul A' V)
    have e3 : ((A.mul A' V).map fun a => 1 - PowerSeries.C a * PowerSeries.X) =
        (A V).bind fun x => (A' V).map fun y => 1 - PowerSeries.C (x * y) * PowerSeries.X := by
      simp only [Sat.mul, Multiset.map_bind, Multiset.map_map, Function.comp_def]
    rw [e3] at e2
    unfold FunctionFieldLFunctionRoots.hC
    rw [← left_inv_eq_right_inv e e2, PowerSeries.coeff_mk, Int.toNat_of_nonneg hn]
    exact (finsum_cond_eq_sum_of_cond_iff _ fun _ => by simp).symm
  have hdeg : ∀ a : Fin k → B.HDiv ka K, hd a k = B.HDiv.deg (∑ i, a i) := by
    intro a
    unfold hd B.HDiv.deg
    rw [← Finsupp.sum_finset_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    exact Finset.sum_congr rfl fun i _ => if_pos i.2
  have hT : {E : B.HDiv ka K | Off S E ∧ E.deg = d}.Finite :=
    hfin.subset fun E hE => ⟨hE.1.1, hE.2⟩
  unfold PartialLSeriesCoeff
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := hT.toFinset) (fun _ => by simp),
    finsum_cond_eq_sum_of_cond_iff _
      (t := hT.toFinset.biUnion fun E => (finite_nonneg_tuples_sum_eq k E).toFinset), Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun E hE => ?_
    have hE : Off S E := (hT.mem_toFinset.1 hE).1
    have hS : ∀ V ∈ E.support, V ∉ S := fun V hV hs => Finsupp.mem_support_iff.1 hV (hE.2 V hs)
    unfold Finsupp.prod
    rw [← Finset.prod_congr rfl fun V hV => hloc V (hS V hV) (E V) (hE.1 V), ← sum_prod_eq_prod_sum_tuples f E]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha := (finite_nonneg_tuples_sum_eq k E).mem_toFinset.1 ha
    refine finprod_cond_eq_prod_of_cond_iff (fun V => f V fun i => a i V) fun {V} hV => ⟨fun hs => ?_, hS V⟩
    by_contra hn
    apply hV
    have : (fun i => a i V) = 0 := funext fun i =>
      apply_eq_zero_of_sum_apply_eq_zero ha.1 (by rw [ha.2]; exact Finsupp.notMem_support_iff.1 hn) i
    show f V _ = 1
    rw [this, hf0 V hs]
  · intro E _ E' _ hne
    refine Finset.disjoint_left.2 fun a ha ha' => hne ?_
    exact ((finite_nonneg_tuples_sum_eq k E).mem_toFinset.1 ha).2.symm.trans ((finite_nonneg_tuples_sum_eq k E').mem_toFinset.1 ha').2
  · intro a _
    simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_setOf_eq, hdeg]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨_, ⟨⟨Finset.sum_nonneg fun i _ => (h1 i).1, fun z hz => ?_⟩, h2⟩, fun i => (h1 i).1, rfl⟩
      rw [Finsupp.finset_sum_apply]
      exact Finset.sum_eq_zero fun i _ => (h1 i).2 z hz
    · rintro ⟨E, ⟨h1, h2⟩, h3, rfl⟩
      exact ⟨fun i => ⟨h3 i, fun z hz => apply_eq_zero_of_sum_apply_eq_zero h3 (h1.2 z hz) i⟩, h2⟩

end PadicSections.G.FunctionFieldLanglands.B2
