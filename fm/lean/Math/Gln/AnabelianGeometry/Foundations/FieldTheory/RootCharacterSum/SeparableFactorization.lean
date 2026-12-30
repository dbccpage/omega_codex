import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.FromFactorization

noncomputable section

namespace PadicSections
namespace G

theorem coeffs_subset_subring_of_coeff_mem {F : Type} [Field F] (R : Subring F) (Q : Polynomial F)
    (h : ∀ n, Q.coeff n ∈ R) : (↑Q.coeffs : Set F) ⊆ R := by
  intro c hc
  obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
  exact h n

theorem coeff_prod_mem_subring {F : Type} [Field F] (R : Subring F) {k : ℕ} (Pf : Fin k → Polynomial F)
    (h : ∀ j n, (Pf j).coeff n ∈ R) : ∀ n, (∏ j, Pf j).coeff n ∈ R := by
  classical
  have key : ∀ s : Finset (Fin k), ∀ n, (∏ j ∈ s, Pf j).coeff n ∈ R := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro n
      rw [Finset.prod_empty, Polynomial.coeff_one]
      split_ifs
      · exact R.one_mem
      · exact R.zero_mem
    | insert a s ha ih =>
      intro n
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      exact R.sum_mem fun x _ => R.mul_mem (h a _) (ih _)
  exact key Finset.univ

theorem rc2Split2_holds : Rc2Split2 := by
  intro p _ K _ D hEv k Pf P hprod hsep i hPf
  classical
  have hPi : ∀ n, P.coeff n ∈ D.R i := hprod ▸ coeff_prod_mem_subring (D.R i) Pf hPf
  obtain ⟨a, b, hab⟩ := hsep
  obtain ⟨i1, hii1, hs⟩ := exists_index_ge_forall_mem D hEv.1 hEv.2.1
    (a.support.image a.coeff ∪ b.support.image b.coeff) i
  have hcf : ∀ (Q : Polynomial D.Om), (∀ x ∈ Q.support.image Q.coeff, x ∈ D.R i1) →
      ∀ n, Q.coeff n ∈ D.R i1 := by
    intro Q hQ n
    by_cases hn : n ∈ Q.support
    · exact hQ _ (Finset.mem_image_of_mem _ hn)
    · rw [Polynomial.notMem_support_iff.mp hn]; exact (D.R i1).zero_mem
  have haR := hcf a fun x hx => hs x (Finset.mem_union_left _ hx)
  have hbR := hcf b fun x hx => hs x (Finset.mem_union_right _ hx)
  have hmono : D.R i ≤ D.R i1 := hEv.1 hii1
  obtain ⟨S1, hS1f, hS1⟩ := hEv.2.2.2.2 i1
  obtain ⟨S0, hS0f, hS0⟩ := hEv.2.2.2.2 i
  refine ⟨S1 ∪ S0, hS1f.union hS0f, ?_⟩
  intro u hu huS N' hN'
  obtain ⟨h1, hadd, -, -, -⟩ := hS1 u hu (fun h => huS (Or.inl h))
  obtain ⟨-, -, -, hcomp, -⟩ := hS0 u hu (fun h => huS (Or.inr h))
  have h0 : D.ev i1 u 0 = 0 := by
    have := (hadd 0 (D.R i1).zero_mem 0 (D.R i1).zero_mem).1
    simp only [add_zero] at this
    exact left_eq_add.mp this
  let φ : D.R i1 →+* HE.Cl K :=
    { toFun := fun x => D.ev i1 u x
      map_one' := h1
      map_mul' := fun x y => (hadd x x.2 y y.2).2
      map_zero' := h0
      map_add' := fun x y => (hadd x x.2 y y.2).1 }
  let lift : ∀ Q : Polynomial D.Om, (∀ n, Q.coeff n ∈ D.R i1) → Polynomial (D.R i1) :=
    fun Q hQ => Q.toSubring (D.R i1) (coeffs_subset_subring_of_coeff_mem _ Q hQ)
  have hlift : ∀ Q hQ, (lift Q hQ).map (D.R i1).subtype = Q := fun Q hQ =>
    Polynomial.map_toSubring _ _ _
  have hev : ∀ Q hQ, HE.evPoly D i1 u Q = (lift Q hQ).map φ := by
    intro Q hQ
    ext n
    simp only [HE.evPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_map]
    rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun hn => by simp [Polynomial.notMem_support_iff.mp hn, h0])]
    simp only [if_true]
    show D.ev i1 u (Q.coeff n) = D.ev i1 u ((Q.toSubring (D.R i1) _).coeff n : D.Om)
    rw [Polynomial.coeff_toSubring]
  have hevi : ∀ Q : Polynomial D.Om, (∀ n, Q.coeff n ∈ D.R i) →
      HE.evPoly D i u Q = HE.evPoly D i1 u Q := by
    intro Q hQ
    simp only [HE.evPoly]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hcomp i1 hii1 _ (hQ n)]
  have hfactorCoeffMem : ∀ j n, (Pf j).coeff n ∈ D.R i1 := fun j n => hmono (hPf j n)
  have hP1 : ∀ n, P.coeff n ∈ D.R i1 := fun n => hmono (hPi n)
  let Fj : Fin k → Polynomial (HE.Cl K) := fun j => (lift (Pf j) (hfactorCoeffMem j)).map φ
  have hPlift : lift P hP1 = ∏ j, lift (Pf j) (hfactorCoeffMem j) := by
    apply Polynomial.map_injective _ (D.R i1).subtype_injective
    rw [hlift P hP1, Polynomial.map_prod]
    simp only [hlift]
    exact hprod.symm
  have hevP : HE.evPoly D i u P = ∏ j, Fj j := by
    rw [hevi P hPi, hev P hP1, hPlift, Polynomial.map_prod]
  have hevalPolyFactor : ∀ j, HE.evPoly D i u (Pf j) = Fj j := fun j => by
    rw [hevi _ (hPf j), hev _ (hfactorCoeffMem j)]
  have hsepF : (∏ j, Fj j).Separable := by
    have hab' : lift a haR * lift P hP1 + lift b hbR * Polynomial.derivative (lift P hP1) = 1 := by
      apply Polynomial.map_injective _ (D.R i1).subtype_injective
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
        hlift a haR, hlift P hP1, hlift b hbR, Polynomial.map_one]
      exact hab
    have := congrArg (Polynomial.map φ) hab'
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] at this
    rw [← Polynomial.derivative_map, hPlift, Polynomial.map_prod] at this
    exact ⟨_, _, this⟩
  have hXs : ∀ j, HE.EvaluatedRootsInFiniteField p D i u (Pf j) N' = {y | y ^ (p ^ N') = y ∧ (Fj j).eval y = 0} := by
    intro j; simp only [HE.EvaluatedRootsInFiniteField, hevalPolyFactor j]
  have hXP : HE.EvaluatedRootsInFiniteField p D i u P N' = ⋃ j, HE.EvaluatedRootsInFiniteField p D i u (Pf j) N' := by
    ext y
    simp only [HE.EvaluatedRootsInFiniteField, hevP, Set.mem_iUnion, Set.mem_setOf_eq, hevalPolyFactor, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hy, j, hj⟩; exact ⟨j, hy, hj⟩
    · rintro ⟨j, hy, hj⟩; exact ⟨hy, j, hj⟩
  have hfin : ∀ j, (HE.EvaluatedRootsInFiniteField p D i u (Pf j) N').Finite := by
    intro j
    have h1p : 1 < p ^ N' := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
    refine (Polynomial.finite_setOfPred_isRoot
      (FiniteField.X_pow_card_sub_X_ne_zero (HE.Cl K) h1p)).subset ?_
    intro y hy
    have hy1 : y ^ (p ^ N') = y := hy.1
    simp [Polynomial.IsRoot, hy1]
  have hdisj : Pairwise (Function.onFun Disjoint fun j => HE.EvaluatedRootsInFiniteField p D i u (Pf j) N') := by
    intro j j' hjj'
    rw [Function.onFun, Set.disjoint_left]
    intro y hy hy'
    rw [hXs] at hy hy'
    have hdvd : Fj j * Fj j' ∣ ∏ j, Fj j := by
      rw [← Finset.prod_pair hjj']
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
    obtain ⟨c, d, hcd⟩ := (hsepF.of_dvd hdvd).isCoprime
    have := congrArg (Polynomial.eval y) hcd
    simp [Polynomial.eval_add, Polynomial.eval_mul, hy.2, hy'.2] at this
  refine ⟨fun j => by rw [hXP]; exact Set.subset_iUnion (fun j => HE.EvaluatedRootsInFiniteField p D i u (Pf j) N') j,
    fun f => ?_⟩
  rw [hXP, finsum_mem_iUnion hdisj hfin, finsum_eq_sum_of_fintype]

end G
end PadicSections

end
