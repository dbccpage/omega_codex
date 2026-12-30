import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open MvPolynomial Finset
namespace ArtinSoluble.L.BerkovichSpaces.CayleyIdentity
variable {K σ ι : Type} [CommRing K]

theorem pderiv_comm₂ (i j : σ) (F : MvPolynomial σ K) : pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  classical
  have : ⁅pderiv (R := K) i, pderiv (R := K) j⁆ = 0 := derivation_ext fun l => by
    simp only [Derivation.commutator_apply, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  simpa [Derivation.commutator_apply, sub_eq_zero] using DFunLike.congr_fun this F

theorem pderiv_finset_prod [DecidableEq ι] (a : σ) (I : Finset ι) (f : ι → MvPolynomial σ K) :
    pderiv a (∏ i ∈ I, f i) = ∑ i ∈ I, pderiv a (f i) * ∏ j ∈ I.erase i, f j := by
  induction I using Finset.induction with
  | empty => simp
  | insert b I hb ih =>
    rw [prod_insert hb, sum_insert hb, pderiv_mul, ih, erase_insert hb, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [erase_insert_of_ne (by rintro rfl; exact hb hi), prod_insert (by simp [hb])]; ring

open scoped IsMulCommutative in
theorem exists_op : ∃ φ : MvPolynomial σ K →ₐ[K] Module.End K (MvPolynomial σ K), ∀ i F, φ (X i) F = pderiv i F := by
  let s : Set (Module.End K (MvPolynomial σ K)) := Set.range fun i => (pderiv i).toLinearMap
  have := Algebra.isMulCommutative_adjoin K (s := s) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact LinearMap.ext (pderiv_comm₂ i j))
  exact ⟨(Algebra.adjoin K s).val.comp (aeval fun i => (⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin K s)), by simp⟩

def op : MvPolynomial σ K →ₐ[K] Module.End K (MvPolynomial σ K) := exists_op.choose

variable (P Q F : MvPolynomial σ K)

@[simp] theorem op_X (i : σ) : op (X i) F = pderiv i F := exists_op.choose_spec i F
@[simp] theorem op_C (a : K) : op (C a) F = a • F := by simp
theorem op_mul : op (P * Q) F = op P (op Q F) := by simp

theorem op_X_mul (i : σ) : op P (X i * F) = X i * op P F + op (pderiv i P) F := by
  classical
  induction P using MvPolynomial.induction_on generalizing F with
  | C a => simp
  | add P Q h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]; ring
  | mul_X P j h =>
    simp only [op_mul, op_X, pderiv_mul, map_add, LinearMap.add_apply, h]
    obtain rfl | e := eq_or_ne i j
    · simp; ring
    · simp [e, e.symm]

theorem op_monomial [Fintype σ] (e : σ →₀ ℕ) : (op (monomial e 1) F).coeff 0 = (∏ i, ((e i).factorial : K)) * F.coeff e := by
  classical
  obtain ⟨m, rfl⟩ := Multiset.toFinsupp.surjective e
  induction m using Multiset.induction generalizing F with
  | empty => simp
  | cons i m ih =>
    rw [← Multiset.singleton_add, add_comm, map_add, Multiset.toFinsupp_singleton, monomial_add_single, pow_one, op_mul, ih, op_X,
      CompatibilityTheory.MvPolynomial.coeff_pderiv]
    generalize Multiset.toFinsupp m = e
    have : ∀ j, ((((e + Finsupp.single i 1 : σ →₀ ℕ) j).factorial : ℕ) : K) = (e j).factorial * if i = j then (e i + 1 : K) else 1 := fun j => by
      by_cases h : i = j <;> simp [h, Nat.factorial_succ, mul_comm]
    simp only [this, prod_mul_distrib, prod_ite_eq, mem_univ, if_true]; ring

theorem op_subst [Fintype σ] (M : σ → σ → K) (τ τ' : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (h : ∀ i, τ (X i) = ∑ j, M i j • X j) (h' : ∀ j, τ' (X j) = ∑ i, M i j • X i) : op P (τ F) = τ (op (τ' P) F) := by
  classical
  have key : ∀ j F, pderiv j (τ F) = ∑ i, M i j • τ (pderiv i F) := fun j F => by
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add P Q h1 h2 => simp [h1, h2, sum_add_distrib]
    | mul_X P l ih =>
      simp only [map_mul, pderiv_mul, ih, map_add, smul_add, sum_add_distrib, sum_mul, smul_mul_assoc]
      congr 1
      simp [h, Pi.single_apply]
  induction P using MvPolynomial.induction_on generalizing F with
  | C a => simp
  | add P Q h1 h2 => simp [h1, h2]
  | mul_X P j ih => simp [key, ih, h']

variable [Fintype ι]

def blk : MultilinearMap K (fun _ : ι => MvPolynomial σ K) (MvPolynomial (ι × σ) K) :=
  (MultilinearMap.mkPiAlgebra K ι _).compLinearMap fun b => (rename (b, ·)).toLinearMap

theorem blk_apply (f : ι → MvPolynomial σ K) : blk f = ∏ b, rename (b, ·) (f b) := rfl

theorem blk_update [DecidableEq ι] (f : ι → MvPolynomial σ K) (b : ι) :
    blk (Function.update f b F) = rename (b, ·) F * ∏ c ∈ univ.erase b, rename (c, ·) (f c) := by
  rw [blk_apply, ← mul_prod_erase _ _ (mem_univ b), Function.update_self]
  exact congrArg _ (prod_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)])

theorem X_mul_blk [DecidableEq ι] (f : ι → MvPolynomial σ K) (b : ι) (i : σ) :
    X (b, i) * blk f = blk (Function.update f b (X i * f b)) := by
  rw [blk_update, blk_apply, ← mul_prod_erase _ _ (mem_univ b), map_mul, rename_X, mul_assoc]

theorem pderiv_block_eq_update [DecidableEq ι] (f : ι → MvPolynomial σ K) (b : ι) (i : σ) :
    pderiv (b, i) (blk f) = blk (Function.update f b (pderiv i (f b))) := by
  rw [blk_update, blk_apply, pderiv_finset_prod, Fintype.sum_eq_single b, pderiv_rename (Prod.mk_right_injective b)]
  intro c hc
  rw [pderiv_eq_zero_of_notMem_vars, zero_mul]
  intro h
  obtain ⟨_, _, e⟩ := mem_vars_rename _ _ h
  exact hc (congrArg Prod.fst e)

theorem op_rename_blk [DecidableEq ι] (f : ι → MvPolynomial σ K) (b : ι) :
    op (rename (b, ·) P) (blk f) = blk (Function.update f b (op P (f b))) := by
  induction P using MvPolynomial.induction_on generalizing f with
  | C a => simp
  | add P Q h1 h2 => simp [h1, h2]
  | mul_X P j ih => simp [pderiv_block_eq_update, ih]

theorem op_blk (g f : ι → MvPolynomial σ K) : op (blk g) (blk f) = blk fun b => op (g b) (f b) := by
  classical
  have : ∀ I : Finset ι, op (∏ b ∈ I, rename (b, ·) (g b)) (blk f) = blk (I.piecewise (fun b => op (g b) (f b)) f) := fun I => by
    induction I using Finset.induction with
    | empty => simp
    | insert b I hb ih => rw [prod_insert hb, op_mul, ih, op_rename_blk, piecewise_insert, piecewise_eq_of_notMem _ _ _ hb]
  rw [blk_apply g, this, piecewise_univ]

end ArtinSoluble.L.BerkovichSpaces.CayleyIdentity
