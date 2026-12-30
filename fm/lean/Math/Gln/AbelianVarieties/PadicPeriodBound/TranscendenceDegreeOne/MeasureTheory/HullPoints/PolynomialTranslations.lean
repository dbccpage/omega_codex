import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.TaylorCoefficients

open Filter Matrix Fintype
noncomputable section
namespace TranscendenceDegreeOne.E.TN
open AbcFoundations HeightLimitLattices Classical JetModuleSystems
open JetTheory (NameSampleSpace Ren coord iv nm Loc pr variableMap₂ FunOf)
open MumfordTateTateForms.AS (hd)
open JetTheory.FiniteVariables MvPolynomial
variable {V : Type} [Fintype V]
theorem coord_inj {β l : ℕ} (h : 2 ≤ β) {ω ω' : NameSampleSpace} (e : coord β l ω = coord β l ω') : ω (nm β l) = ω' (nm β l) :=
  have : NeZero β := ⟨by omega⟩; (JetTheory.Vars.letter h l).injective e
theorem edge {β D l : ℕ} (two : 2 ≤ β) (p : 0 < D) {W : NameSampleSpace → ℤ} (h : ∀ ω, |W ω - iv (coord β l) ω| * D ≤ β) : pr (fun ω => ¬(0 ≤ W ω ∧ W ω < β)) ≤ 2 / D := by
  have : NeZero β := ⟨by omega⟩
  have u := JetTheory.Vars.unif_coord_one two l
  have k := fun (b : ℤ) (e : |(b : ℝ)| ≤ β / D) => JetTheory.Vars.prob_wrap_le₂ (V := fun _ => b) u ((JetTheory.Vars.indep_const u.1).mono (funOf_refl _) fun _ _ _ => rfl) fun _ => e
  have e : |(((β / D : ℕ) : ℤ) : ℝ)| ≤ β / D := by rw [Int.cast_natCast, Nat.abs_cast]; exact Nat.cast_div_le
  refine (JetTheory.Vars.prob_le_add₃ fun ω a b => not_not.2 ?_).trans ((add_le_add (k _ e) (k (-(β / D : ℕ)) (by rwa [Int.cast_neg, abs_neg]))).trans_eq (by
    have : (β : ℝ) ≠ 0 := NeZero.ne _
    field_simp; norm_num))
  have := abs_le.1 (Int.le_ediv_of_mul_le (by exact_mod_cast p) (h ω))
  have v := ZMod.val_lt (coord β l ω + (((β / D : ℕ) : ℤ) : ZMod β))
  rw [not_not] at a b
  simp only [iv] at this
  push_cast at *
  omega
abbrev polynomialTranslation₂ (s : V → ℕ) : MvPolynomial V ℤ →ₐ[ℤ] MvPolynomial V ℤ := aeval fun u => X u + (s u : MvPolynomial V ℤ)
omit [Fintype V] in
theorem coeff_translate₂ (s : V → ℤ) (g : MvPolynomial V ℤ) (α) : (aeval (fun u => X u + (s u : MvPolynomial V ℤ)) g).coeff α = eval s (hd α g) := by
  rw [hd, ← coeff_map]; congr 1
  induction g using MvPolynomial.induction_on <;> simp_all [add_comm]
omit [Fintype V] in
theorem translate_comp_translate₂ (s s' : V → ℤ) (g : MvPolynomial V ℤ) : aeval (fun u => X u + (s u : MvPolynomial V ℤ)) (aeval (fun u => X u + (s' u : MvPolynomial V ℤ)) g) =
    aeval (fun u => X u + ((s + s') u : MvPolynomial V ℤ)) g := by
  induction g using MvPolynomial.induction_on <;> simp_all [add_assoc]
omit [Fintype V] in
theorem polynomialTranslation_injective (s : V → ℕ) : Function.Injective (polynomialTranslation₂ s) := Function.LeftInverse.injective (g := aeval fun u => X u + ((-(s u : ℤ) : ℤ) : MvPolynomial V ℤ)) fun g => by
  simpa using translate_comp_translate₂ (fun u => -s u) (s ·) g
variable {K Q : ℕ}
theorem eq_pol {g : MvPolynomial V ℤ} (h : ∀ u, g.degreeOf u ≤ K) : U.pol (K := K) (fun y => g.coeff (mon y.2)) () = g := MvPolynomial.ext _ _ fun α => by
  by_cases l : ∀ v, α v < K + 1
  · obtain ⟨a, rfl⟩ := Vl.ex_mon (e := fun _ => K + 1) l
    exact U.pol_coeff _ ((), a)
  · obtain ⟨v, l⟩ := not_forall.1 l
    rw [notMem_support_iff.1 (notMem_support_of_degreeOf_lt v ((U.pol_deg _ _ v).trans_lt (by omega))), notMem_support_iff.1 (notMem_support_of_degreeOf_lt v ((h v).trans_lt (by omega)))]
theorem coeff_polynomialTranslation {g : MvPolynomial V ℤ} (h : ∀ u, g.degreeOf u ≤ K) (s : V → ℕ) (α) : (polynomialTranslation₂ s g).coeff α =
    ∑ c : V → Fin (K + 1), g.coeff (mon c) * ∏ v, ((c v : ℕ).choose (α v) : ℤ) * s v ^ (c v - α v) := by
  simpa using (coeff_translate₂ (s ·) g α).trans (U.eval_hasseDeriv_eq_sum_box (e := fun _ => K + 1) (fun v => Nat.lt_succ_of_le (h v)) _ _)
theorem degreeOf_polynomialTranslation_le {g : MvPolynomial V ℤ} (h : ∀ u, g.degreeOf u ≤ K) (s : V → ℕ) (u) : (polynomialTranslation₂ s g).degreeOf u ≤ K := degreeOf_le_iff.2 fun α a => not_lt.1 fun l =>
  mem_support_iff.1 a ((coeff_polynomialTranslation h s α).trans (Finset.sum_eq_zero fun c _ => mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ u) (by
    simp [Nat.choose_eq_zero_of_lt ((Nat.lt_succ_iff.1 (c u).2).trans_lt l)]))))
theorem abs_coeff_polynomialTranslation_sub_le {X : U.Bk Unit V K → ℤ} (b : ∀ y, |X y| ≤ U.blockSide Q y) (KQ : K < Q) {M : ℕ} (hK : card V + 2 + M ≤ K) {s : V → ℕ} (hs : ∀ u, s u ≤ Q) (y) :
    |(polynomialTranslation₂ s (U.pol X ())).coeff (mon y.2) - X y| * Q ^ M ≤ U.blockSide Q y := by
  have q1 : (1 : ℤ) ≤ Q := by omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (U.sum_le y.2)
  rw [coeff_polynomialTranslation (U.pol_deg _ _), ← Finset.add_sum_erase _ _ (Finset.mem_univ y.2), U.pol_coeff X y, show ∏ v, _ = (1 : ℤ) by simp [mon], mul_one, add_sub_cancel_left,
    U.blockSide, show card V * K + 1 - _ = n + 1 by omega]
  refine (mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ ((Q : ℤ) ^ (K * n + 2)) fun c r => ?_)) (by positivity)).trans ?_
  swap
  · have : (Finset.univ.erase y.2).card ≤ Q ^ card V := Finset.card_erase_le.trans (by simpa using Nat.pow_le_pow_left KQ _)
    rw [nsmul_eq_mul]
    exact_mod_cast le_trans (show _ ≤ Q ^ card V * Q ^ (K * n + 2) * Q ^ M by gcongr) (by simp only [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by rw [mul_add]; omega))
  change |_ * ∏ v, ((c v : ℕ).choose (y.2 v) : ℤ) * s v ^ (c v - y.2 v : ℕ)| ≤ _
  by_cases l : ∀ v, (y.2 v : ℕ) ≤ c v
  swap
  · obtain ⟨v, l⟩ := not_forall.1 l
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [Nat.choose_eq_zero_of_lt (not_le.1 l)]), mul_zero, abs_zero]; positivity
  have δ : ∑ v, (y.2 v : ℕ) + ∑ v, (c v - y.2 v : ℕ) = ∑ v, (c v : ℕ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => Nat.add_sub_cancel' (l v)
  have bw : |∏ v, ((c v : ℕ).choose (y.2 v) : ℤ) * s v ^ (c v - y.2 v : ℕ)| ≤ Q ^ (2 * ∑ v, (c v - y.2 v : ℕ)) := by
    rw [Finset.abs_prod, pow_mul, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun v _ => ?_
    rw [abs_mul, abs_pow, sq, mul_pow, Nat.abs_cast, Nat.abs_cast, ← Nat.choose_symm (l v)]
    gcongr
    exacts [by exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by have := (c v).2; omega) _), hs v]
  obtain ⟨d, z⟩ := Nat.exists_eq_succ_of_ne_zero (mt (fun z : ∑ v, (c v - y.2 v : ℕ) = 0 => funext fun v =>
    Fin.ext ((Nat.le_of_sub_eq_zero (Finset.sum_eq_zero_iff.1 z v (Finset.mem_univ v))).antisymm (l v))) (Finset.mem_erase.1 r).1)
  have sc := U.sum_le c
  have := b ((), c)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ n by omega)
  rw [U.blockSide, show card V * K + 1 - _ = n by simp only; omega, Nat.cast_pow] at this
  rw [U.pol_coeff X ((), c), abs_mul]
  exact (mul_le_mul this bw (abs_nonneg _) (by positivity)).trans ((pow_add _ _ _).ge.trans (pow_le_pow_right₀ q1 (by nlinarith [Nat.mul_le_mul_right d (show 2 ≤ K by omega)])))
theorem abs_intValue_coord_le {β l : ℕ} (h : 0 < β) (ω) : |iv (coord β l) ω| ≤ β := have : NeZero β := ⟨h.ne'⟩; by rw [iv, Nat.abs_cast]; exact_mod_cast (ZMod.val_lt _).le

end TranscendenceDegreeOne.E.TN
