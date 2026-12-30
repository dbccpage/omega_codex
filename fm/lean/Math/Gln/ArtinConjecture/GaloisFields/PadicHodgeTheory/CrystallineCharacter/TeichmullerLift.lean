import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineCharacter.TameDescent
set_option autoImplicit false
set_option linter.unusedVariables false

open PadicHodge

noncomputable section
namespace ArtinGaloisProofs.TameCrystallineCharacter
variable {p : ℕ} [Fact p.Prime]

theorem teich_ex {y : Qp p} {N : ℕ} (hN : 0 < N) (hy : ‖y ^ N - 1‖ < 1) :
    ∃ ζ : Qp p, ζ ^ N = 1 ∧ ‖y - ζ‖ < 1 := by
  classical
  set f : Polynomial (Qp p) := Polynomial.X ^ N - Polynomial.C 1 with hf
  have hm : f.Monic := Polynomial.monic_X_pow_sub_C 1 hN.ne'
  have hf0 : f ≠ 0 := hm.ne_zero
  have hprod : (f.roots.map fun a => Polynomial.X - Polynomial.C a).prod = f :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree
  have he : (f.roots.map fun a => y - a).prod = y ^ N - 1 := by
    have := congrArg (Polynomial.eval y) hprod
    rw [Polynomial.eval_multiset_prod, Multiset.map_map] at this
    simpa [hf, Function.comp_def] using this
  by_contra hne
  push_neg at hne
  have key : ∀ s : Multiset (Qp p), (∀ a ∈ s, 1 ≤ ‖y - a‖) → 1 ≤ ‖(s.map fun a => y - a).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self _ _))
        (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))
  have := key f.roots fun a ha => hne a (by
    have r := (Polynomial.mem_roots hf0).1 ha
    simpa [hf, sub_eq_zero] using r)
  rw [he] at this
  linarith

theorem near_mul {a b : Qp p} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) : ‖a * b - 1‖ < 1 := by
  rw [show a * b - 1 = (a - 1) * b + (b - 1) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hb)
  rw [norm_mul, norm_one_of_near hb, mul_one]; exact ha

theorem near_inv {a : Qp p} (ha : ‖a - 1‖ < 1) : ‖a⁻¹ - 1‖ < 1 := by
  have n1 := norm_one_of_near ha
  have a0 : a ≠ 0 := fun h => by rw [h, norm_zero] at n1; exact zero_ne_one n1
  rw [show a⁻¹ - 1 = (1 - a) * a⁻¹ by field_simp, norm_mul, norm_inv, n1, inv_one, mul_one, norm_sub_rev]
  exact ha

theorem near_zpow {a : Qp p} (ha : ‖a - 1‖ < 1) (k : ℤ) : ‖a ^ k - 1‖ < 1 := by
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_near ha n
  | negSucc n => rw [zpow_negSucc]; exact near_inv (pow_near ha _)

theorem near_prod {ι : Type} (s : Finset ι) (f : ι → Qp p) (h : ∀ i ∈ s, ‖f i - 1‖ < 1) :
    ‖(∏ i ∈ s, f i) - 1‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact near_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod_split {ι : Type} [Fintype ι] {K : Type} [Field K] (a : ι → K) (ha : ∀ i, a i ≠ 0) (b : ι → ℤ)
    (M : ℕ) (m : ι → ℕ) (hm : ∀ i, (m i : ℤ) = b i + M) :
    (∏ i, a i ^ m i) = (∏ i, a i) ^ M * ∏ i, a i ^ b i := by
  have e : ∀ i, a i ^ m i = a i ^ b i * a i ^ M := fun i => by
    rw [← zpow_natCast, hm i, zpow_add₀ (ha i), zpow_natCast]
  rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_pow, mul_comm]

example : AutomorphyLiftingStatement.Ql p = PadicHodge.Qp p := rfl
example : DworkFamily.St.Ql p = PadicHodge.Qp p := rfl

end ArtinGaloisProofs.TameCrystallineCharacter
