import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Norm.RamificationSum
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Valuation.LocalSubring

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {F' : Type} [Field F'] [Algebra F F'] [Algebra (RatFunc k) F']
  [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']

theorem ps_lift {V : Place k F} {f : F'} (hf : ∀ W : Place k F', placeBelowExtension F W = V → f ∈ W.1) :
    ∀ n : ℕ, (minpoly F f).coeff n ∈ V.1 := by
  letI : Algebra V.1 F' := ((algebraMap F F').comp (algebraMap V.1 F)).toAlgebra
  haveI : IsScalarTower V.1 F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set s : Set F' := Set.range (algebraMap V.1 F') with hs
  have h1 : f ∈ (integralClosure (Subring.closure s) F').toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨A, hA⟩
    by_cases hT : A = ⊤
    · subst hT; exact ValuationSubring.mem_top f
    let W : Place k F' := ⟨A, fun c => hA ⟨⟨algebraMap k F c, V.2.1 c⟩,
      (IsScalarTower.algebraMap_apply k F F' c).symm⟩, hT⟩
    exact hf W (ps_eq_of_le fun y hy => hA ⟨⟨y, hy⟩, rfl⟩).symm
  obtain ⟨p, hpm, hp⟩ : IsIntegral (Subring.closure s) f := h1
  have hle : Subring.closure s ≤ (algebraMap V.1 F').range := Subring.closure_le.2 fun y hy => hy
  have hlift : p.map (algebraMap (Subring.closure s) F') ∈ lifts (algebraMap V.1 F') := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact hle (p.coeff n).2
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift (hpm.map _)
  have hint : IsIntegral V.1 f := by
    refine ⟨q, hqm, ?_⟩
    rw [eval₂_eq_eval_map, hq, ← eval₂_eq_eval_map, hp]
  intro n
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hint, coeff_map]
  exact ((minpoly V.1 f).coeff n).2

include k in
theorem ps_norm_ne {f : F'} (hf : f ≠ 0) : Algebra.norm F f ≠ 0 := by
  have := ps_findim (k := k) (F := F) (F' := F')
  exact Algebra.norm_ne_zero_iff.2 hf

theorem ps_norm_coeff (V : Place k F) (f : F') :
    ∃ m : ℕ, 1 ≤ m ∧ ord V (Algebra.norm F f) = m * ord V ((minpoly F f).coeff 0) := by
  have := ps_findim (k := k) (F := F) (F' := F')
  have hi : IsIntegral F f := Algebra.IsIntegral.isIntegral f
  refine ⟨Module.finrank F⟮f⟯ F', Module.finrank_pos, ?_⟩
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (IntermediateField.adjoin.powerBasis hi)
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen] at h
  rw [Algebra.norm_eq_norm_adjoin, ord_pow, h]
  rcases neg_one_pow_eq_or F (IntermediateField.adjoin.powerBasis hi).dim with e | e <;> rw [e]
  · rw [one_mul]
  · rw [neg_one_mul, ord_neg]

theorem ord_norm_nonneg_of_forall_mem {V : Place k F} {f : F'} (hf : ∀ W : Place k F', placeBelowExtension F W = V → f ∈ W.1) :
    0 ≤ ord V (Algebra.norm F f) := by
  obtain ⟨m, -, h⟩ := ps_norm_coeff V f
  rw [h]
  exact mul_nonneg (Int.natCast_nonneg m) ((mem_iff_ord V _).1 (ps_lift hf 0))

theorem one_le_ord_norm_of_one_le_ord {V : Place k F} {f : F'} (hf : ∀ W : Place k F', placeBelowExtension F W = V → f ∈ W.1)
    {W : Place k F'} (hW : placeBelowExtension F W = V) (h1 : 1 ≤ ord W f) : 1 ≤ ord V (Algebra.norm F f) := by
  have := ps_findim (k := k) (F := F) (F' := F')
  have hi : IsIntegral F f := Algebra.IsIntegral.isIntegral f
  have hf0 : f ≠ 0 := by rintro rfl; rw [ord_zero] at h1; omega
  obtain ⟨m, hm, h⟩ := ps_norm_coeff V f
  have hc0 : (minpoly F f).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hi hf0
  have hov := ps_over_iff.2 hW
  set g : F' := aeval f (minpoly F f).divX with hg
  have hgW : g ∈ W.1 := by
    rw [hg, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, coeff_divX]
    exact mul_mem ((ps_mem_iff hov _).2 (ps_lift hf _)) (pow_mem (hf W hW) _)
  have he : algebraMap F F' ((minpoly F f).coeff 0) = -(g * f) := by
    have h2 := minpoly.aeval F f
    rw [← divX_mul_X_add (minpoly F f), map_add, map_mul, aeval_X, aeval_C, ← hg] at h2
    exact eq_neg_of_add_eq_zero_right h2
  have hg0 : g ≠ 0 := by
    intro e
    rw [e, zero_mul, neg_zero] at he
    exact hc0 ((_root_.map_eq_zero _).1 he)
  have h3 : ¬ ((minpoly F f).coeff 0)⁻¹ ∈ V.1 := by
    rw [← ps_mem_iff hov, map_inv₀, mem_iff_ord, ord_inv, he, ord_neg, ord_mul W hg0 hf0]
    rw [mem_iff_ord] at hgW
    omega
  rw [mem_iff_ord, ord_inv] at h3
  rw [h]
  have : (1 : ℤ) ≤ m := by exact_mod_cast hm
  nlinarith

theorem ps_norm_nat {V : Place k F} {S : Finset (Place k F')} (hS : ∀ W : Place k F', W ∈ S ↔ placeBelowExtension F W = V)
    (n : ℕ) : ∀ f : F', f ≠ 0 → (∀ W ∈ S, 0 ≤ ord W f) → ∑ W ∈ S, ord W f = n → (n : ℤ) ≤ ord V (Algebra.norm F f) := by
  classical
  induction n with
  | zero => exact fun f _ h _ => ord_norm_nonneg_of_forall_mem fun W hW => (mem_iff_ord W f).2 (h W ((hS W).2 hW))
  | succ n ih =>
    intro f hf0 h hsum
    obtain ⟨W₀, hW₀, hpos⟩ : ∃ W ∈ S, 1 ≤ ord W f := by
      by_contra hn
      push Not at hn
      have : ∑ W ∈ S, ord W f ≤ 0 := Finset.sum_nonpos fun W hW => by have := hn W hW; omega
      omega
    obtain ⟨u, hu⟩ := approx S (fun _ => (0 : F')) fun W => if W = W₀ then 1 else 0
    simp only [sub_zero] at hu
    have hu0 : u ≠ 0 := (hu W₀ hW₀).1
    have h1 : 1 ≤ ord V (Algebra.norm F u) := one_le_ord_norm_of_one_le_ord (fun W hW => by
      rw [mem_iff_ord, (hu W ((hS W).2 hW)).2]; split_ifs <;> omega) ((hS W₀).1 hW₀) (by rw [(hu W₀ hW₀).2, if_pos rfl])
    have hd : f / u ≠ 0 := div_ne_zero hf0 hu0
    have h2 := ih (f / u) hd (fun W hW => by
      rw [ord_div W hf0 hu0, (hu W hW).2]
      have := h W hW
      split_ifs with e
      · subst e; omega
      · omega) (by
      rw [Finset.sum_congr rfl fun W hW => by rw [ord_div W hf0 hu0, (hu W hW).2], Finset.sum_sub_distrib, hsum,
        Finset.sum_ite_eq', if_pos hW₀]
      push_cast; ring)
    rw [← div_mul_cancel₀ f hu0, map_mul, ord_mul V (ps_norm_ne (k := k) hd) (ps_norm_ne (k := k) hu0)]
    push_cast; omega

theorem ps_norm_le {V : Place k F} {S : Finset (Place k F')} (hS : ∀ W : Place k F', W ∈ S ↔ placeBelowExtension F W = V)
    {f : F'} (hf0 : f ≠ 0) : ∑ W ∈ S, ord W f ≤ ord V (Algebra.norm F f) := by
  have := ps_findim (k := k) (F := F) (F' := F')
  obtain ⟨S', hS', hfund⟩ := ps_fund F' V
  have e : S' = S := Finset.ext fun W => by rw [hS, hS']
  subst e
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm V
  set m : ℕ := ∑ W ∈ S', (ord W f).natAbs with hm
  have htm : t ^ m ≠ 0 := pow_ne_zero _ ht.1
  have htm' : algebraMap F F' (t ^ m) ≠ 0 := (_root_.map_ne_zero _).2 htm
  have hpos : ∀ W ∈ S', 0 ≤ ord W (f * algebraMap F F' (t ^ m)) := fun W hW => by
    rw [ord_mul W hf0 htm', map_pow, ord_pow]
    have h1 := ps_e_pos (ps_over_iff.2 ((hS W).1 hW)) ht
    have h2 : (ord W f).natAbs ≤ m := Finset.single_le_sum (f := fun W => (ord W f).natAbs) (fun _ _ => Nat.zero_le _) hW
    have h3 : -ord W f ≤ m := by omega
    have h4 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    nlinarith
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg hpos)
  have h := ps_norm_nat hS n _ (mul_ne_zero hf0 htm') hpos hn
  rw [← hn, Finset.sum_congr rfl fun W _ => ord_mul W hf0 htm', Finset.sum_add_distrib, hfund, map_mul,
    ord_mul V (ps_norm_ne (k := k) hf0) (ps_norm_ne (k := k) htm'), Algebra.norm_algebraMap, ord_pow V (t ^ m)] at h
  omega

theorem ps_norm_ord {V : Place k F} {S : Finset (Place k F')} (hS : ∀ W : Place k F', W ∈ S ↔ placeBelowExtension F W = V)
    {f : F'} (hf0 : f ≠ 0) : ord V (Algebra.norm F f) = ∑ W ∈ S, ord W f := by
  have h1 := ps_norm_le hS hf0
  have h2 := ps_norm_le hS (inv_ne_zero hf0)
  have h3 : ord V (Algebra.norm F f) + ord V (Algebra.norm F f⁻¹) = 0 := by
    rw [← ord_mul V (ps_norm_ne (k := k) hf0) (ps_norm_ne (k := k) (inv_ne_zero hf0)), ← map_mul,
      mul_inv_cancel₀ hf0, map_one, ord_one]
  rw [Finset.sum_congr rfl fun W _ => ord_inv W f, Finset.sum_neg_distrib] at h2
  omega

end
end AbsoluteGrothendieck.CurvePicardCorrespondences
