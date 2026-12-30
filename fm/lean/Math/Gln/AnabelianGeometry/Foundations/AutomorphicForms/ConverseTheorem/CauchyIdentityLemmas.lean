import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Matrices
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Algebra.SymmetricFunctions.CauchyIdentity
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.Cv
open SymmetricFunctionAlgebra
variable {k : ℕ} {Om : Type} [Field Om]

theorem mem_of_sum_powersetCard_mem_lex_induction {M : Type} [AddCommGroup M] (G : AddSubgroup M) (u : (Fin k → ℤ) → M) (h0 : u 0 ∈ G) (h1 : ∀ a, ¬ Dom a → u a = 0)
    (h2 : ∀ a, Dom a → u a ∈ G → ∀ j, ∑ I ∈ Finset.powersetCard j Finset.univ, u (a + fun i => if i ∈ I then 1 else 0) ∈ G)
    (a : Lex (Fin k → ℕ)) : u (fun i => ofLex a i) ∈ G := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨a, rfl⟩ := toLex.surjective a
    simp only [ofLex_toLex]
    by_cases d : Dom fun i => (a i : ℤ)
    swap
    · rw [h1 _ d]; exact zero_mem _
    by_cases z : a = 0
    · subst z; exact h0
    have da : ∀ i j, i ≤ j → a j ≤ a i := fun i j l => Nat.cast_le.1 (d l)
    let J := Finset.univ.filter fun i => 0 < a i
    have key : ∀ I : Finset (Fin k), ¬ J ⊆ I → u ((fun i => ((a i - 1 : ℕ) : ℤ)) + fun i => if i ∈ I then 1 else 0) ∈ G := fun I q => by
      obtain ⟨i, hi, mn⟩ := Finset.exists_min_image (J \ I) id (Finset.sdiff_nonempty.2 q)
      simp only [J, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, id] at hi mn
      have := ih (toLex fun i => a i - 1 + if i ∈ I then 1 else 0) ⟨i, fun l t => ?_, ?_⟩
      · convert this using 2; ext; simp
      · have := da l i (le_of_lt t)
        have m : l ∈ I := by_contra fun u => (mn l ⟨by omega, u⟩).not_gt t
        change a l - 1 + _ = a l
        rw [if_pos m]; omega
      · change a i - 1 + _ < a i
        rw [if_neg hi.2]; omega
    have db : Dom fun i => ((a i - 1 : ℕ) : ℤ) := fun i j l => by have := da i j l; simp only; omega
    have k0 := key ∅ fun q => z (funext fun i => by simpa [J] using @q i)
    simp only [Finset.notMem_empty, if_false, ← Pi.zero_def, add_zero] at k0
    have e := h2 _ db k0 J.card
    have m : J ∈ Finset.powersetCard J.card Finset.univ := by simp
    rw [← Finset.add_sum_erase _ _ m, add_mem_cancel_right (sum_mem fun I hI => key I fun q =>
      Finset.ne_of_mem_erase hI (Finset.eq_of_subset_of_card_le q (Finset.mem_powersetCard.1 (Finset.mem_of_mem_erase hI)).2.le).symm)] at e
    have : ((fun i => ((a i - 1 : ℕ) : ℤ)) + fun i => if i ∈ J then 1 else 0) = fun i => (a i : ℤ) := funext fun i => by
      simp only [J, Pi.add_apply, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    rwa [this] at e
open scoped IsMulCommutative in
theorem exists_mvPolynomial_algHom_of_commute {B : Type} [Ring B] [Algebra Om B] (τ : Fin k → B) (h : ∀ i j, τ i * τ j = τ j * τ i) :
    ∃ φ : MvPolynomial (Fin k) Om →ₐ[Om] B, ∀ i, φ (MvPolynomial.X i) = τ i := by
  have := CompatibilityTheory.Algebra.isMulCommutative_adjoin Om (s := Set.range τ) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  exact ⟨(Algebra.adjoin Om (Set.range τ)).val.comp (MvPolynomial.aeval fun i => ⟨τ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), fun i => by simp⟩
open PowerSeries in
theorem prod_one_sub_C_mul_X_eq_mk_esymm (β : Fin k → Om) (x : Om) : ((Finset.univ.val.map β).map fun y => 1 - C (x * y) * X).prod =
    mk fun j => (-x) ^ j * (Finset.univ.val.map β).esymm j := by
  rw [Multiset.map_map]
  change ∏ i, (1 - C (x * β i) * X) = _
  ext j
  simp only [sub_eq_add_neg, ← neg_mul, ← map_neg, Finset.prod_one_add, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, map_sum,
    coeff_C_mul, coeff_X_pow, coeff_mk, Finset.esymm_map_val, Finset.powersetCard_eq_filter, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases q : j = I.card
  · simp [q]
  · simp [q, Ne.symm q]
theorem exists_generic_roots_esymm_eq (Om : Type) [Field Om] (k : ℕ) : ∃ (R : Type) (_ : Field R) (_ : Algebra Om R) (ι : MvPolynomial (Fin k) Om →ₐ[Om] R) (β : Fin k → R),
    Function.Injective ι ∧ (∀ i, β i ≠ 0) ∧ ∀ i : Fin k, ι (MvPolynomial.X i) = (Finset.univ.val.map β).esymm (i + 1) := by
  let P := MvPolynomial (Fin k) Om
  let a := IsScalarTower.toAlgHom Om P (FractionRing P)
  have ia : Function.Injective a := IsFractionRing.injective P _
  refine ⟨FractionRing P, inferInstance, inferInstance, a.comp ((Subalgebra.val _).comp (MvPolynomial.esymmAlgHom (Fin k) Om k)),
    fun i => a (MvPolynomial.X i), ia.comp (Subtype.val_injective.comp (MvPolynomial.esymmAlgHom_fin_injective Om le_rfl)),
    fun i => (map_ne_zero_iff a ia).2 (MvPolynomial.X_ne_zero i), fun i => ?_⟩
  rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin k) Om, show MvPolynomial.aeval (fun i => a (MvPolynomial.X i)) = a from (MvPolynomial.aeval_unique a).symm]
  simp [MvPolynomial.esymmAlgHom]
theorem finite_nonneg_sum_eq (n : ℤ) : {a : Fin k → ℤ | 0 ≤ a ∧ ∑ i, a i = n}.Finite :=
  (Set.finite_Icc (0 : Fin k → ℤ) fun _ => n).subset fun _ h => ⟨h.1, fun i =>
    (Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ i)).trans h.2.le⟩
end PadicSections.G.FunctionFieldLanglands.Cv
