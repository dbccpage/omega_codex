import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.TwistAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.SatakeBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.UnitarityCriterion
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.DifferentRanks
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.IrreducibleSupportProducts
open AutomorphicRepresentationsGL (ms)
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ Split residueCardAbove invAsaiLValueAtOne)
def ev2 (s t : Multiset ℂ) (x : ℂ) : ℂ := (s.map fun a => (t.map fun b => 1 - a * b * x).prod).prod
theorem pairFactor_add_left (s s' t x) : ev2 (s + s') t x = ev2 s t x * ev2 s' t x := by simp [ev2]
theorem pairEulerFactor_add_right (s t t' x) : ev2 s (t + t') x = ev2 s t x * ev2 s t' x := by simp [ev2, Multiset.prod_map_mul]
theorem pairEulerFactor_comm (s t x) : ev2 s t x = ev2 t s x := by
  rw [ev2, Multiset.prod_map_prod_map]
  simp only [ev2, mul_comm]
theorem pairEulerFactor_map_mul (s t : Multiset ℂ) (c d x) : ev2 (s.map (· * c)) (t.map (· * d)) x = ev2 s t (c * d * x) := by
  simp only [ev2, Multiset.map_map, Function.comp_def]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => congrArg _ (Multiset.map_congr rfl fun b _ => by ring))
theorem pairEulerFactor_bind {ι κ : Type*} (X : Multiset ι) (Y : Multiset κ) (f : ι → Multiset ℂ) (g : κ → Multiset ℂ) (x) :
    ev2 (X.bind f) (Y.bind g) x = (X.map fun p => (Y.map fun q => ev2 (f p) (g q) x).prod).prod := by
  simp only [ev2, Multiset.map_bind, Multiset.prod_bind]
  exact congrArg _ (Multiset.map_congr rfl fun p _ => Multiset.prod_map_prod_map _ _)
theorem pairEulerFactor_eq_rankinSelberg_euler {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (x) : ev2 (ms α) (ms β) x = RankinSelbergTheory.eul α β x := by
  simp only [ev2, ms, Multiset.map_map, Function.comp_def]; rfl
def asL (r x : ℂ) : List ℂ → ℂ
  | [] => 1
  | a :: l => (1 - a * r) * (l.map fun b => 1 - a * b * x).prod * asL r x l
theorem asaiFactor_eq_of_perm (r x : ℂ) {l l' : List ℂ} (h : l.Perm l') : asL r x l = asL r x l' := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [asL, ih, (h.map _).prod_eq]
  | swap a b l => simp only [asL, List.map_cons, List.prod_cons]; ring
  | trans _ _ i j => exact i.trans j
theorem asaiFactor_ofFn (r x : ℂ) {n : ℕ} (y : Fin n → ℂ) :
    asL r x (List.ofFn y) = (∏ i, (1 - y i * r)) * ∏ i, ∏ j ∈ Finset.Ioi i, (1 - y i * y j * x) := by
  induction n with
  | zero => simp [asL]
  | succ n ih =>
    rw [List.ofFn_succ, asL, ih, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_Ioi_zero, List.map_ofFn, List.prod_ofFn]
    simp only [Fin.prod_Ioi_succ, Function.comp]
    ring
theorem asaiFactor_append_neg (r x : ℂ) (h : r ^ 2 = x) (l : List ℂ) :
    asL r x (l ++ l.map (· * (-1))) = ev2 l l x * ev2 l ((l : Multiset ℂ).map (· * (-1))) x := by
  induction l with
  | nil => simp [asL, ev2]
  | cons a l ih =>
    have p : (a :: l ++ (a :: l).map (· * (-1))).Perm (a :: (a * (-1)) :: (l ++ l.map (· * (-1)))) :=
      List.Perm.cons a List.perm_middle
    rw [asaiFactor_eq_of_perm r x p, asL, asL, ih]
    simp only [ev2, ← Multiset.cons_coe, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_map_mul, List.map_cons,
      List.prod_cons, List.map_append, List.prod_append, List.map_map, Multiset.map_map, Multiset.map_coe, Multiset.prod_coe,
      Function.comp_def]
    have e1 : (l.map fun b => 1 - a * -1 * b * x) = l.map fun b => 1 - a * (b * -1) * x := by
      congr 1; funext b; ring
    have e2 : (l.map fun b => 1 - a * -1 * (b * -1) * x) = l.map fun b => 1 - a * b * x := by
      congr 1; funext b; ring
    have e3 : (l.map fun b => 1 - b * a * x) = l.map fun b => 1 - a * b * x := by
      congr 1; funext b; ring
    have e4 : (l.map fun b => 1 - b * (a * -1) * x) = l.map fun b => 1 - a * (b * -1) * x := by
      congr 1; funext b; ring
    simp only [List.prod_map_mul]
    rw [e1, e2, e3, e4, ← h]
    ring
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}
theorem invAsaiLValueAtOne_eq_prod {v : V k} (y : Ov v → Fin n → ℂ) (N : Ov v → Multiset ℂ) (ξ : Ov v → ℂ)
    (h : ∀ w, ms (y w) = N w + (N w).map (· * ξ w)) (h1 : ¬ Split v → ξ (chosenPlaceAbove₂ v) = -1)
    (h2 : Split v → ξ (chosenPlaceAbove₂ v) * ξ (cO (chosenPlaceAbove₂ v)) = 1) :
    invAsaiLValueAtOne y = ∏ w, ev2 (N w) (N (cO w)) (residueCardAbove v : ℂ)⁻¹ * ev2 (N w) ((N (cO w)).map (· * ξ (cO w))) (residueCardAbove v : ℂ)⁻¹ := by
  have m1 : ∀ t : Multiset ℂ, t.map (· * (1 : ℂ)) = t := fun t => by simp
  by_cases hv : Split v
  · have e0 : cO (cO (chosenPlaceAbove₂ v)) = chosenPlaceAbove₂ v := Subtype.ext (AutomorphyLiftingStatement.cPl_cPl _)
    have e : invAsaiLValueAtOne y = ev2 (ms (y (chosenPlaceAbove₂ v))) (ms (y (cO (chosenPlaceAbove₂ v)))) (residueCardAbove v : ℂ)⁻¹ := by
      simp only [invAsaiLValueAtOne, if_pos hv, pairEulerFactor_eq_rankinSelberg_euler, RankinSelbergTheory.eul, div_eq_mul_inv]
    rw [e, UnitaryConverseTheorem.TwistChoiceAlgebra.prod_placesAbove_of_split hv, e0, h, h, pairFactor_add_left, pairEulerFactor_add_right, pairEulerFactor_add_right, pairEulerFactor_map_mul, h2 hv, one_mul,
      pairEulerFactor_comm (N (cO (chosenPlaceAbove₂ v))), pairEulerFactor_comm (N (cO (chosenPlaceAbove₂ v)))]
    ring
  · have e0 : cO (chosenPlaceAbove₂ v) = chosenPlaceAbove₂ v := Subtype.ext (UnitaryConverseTheorem.UnitaryConverseAssembly.conj_chosenPlaceAbove_of_not_split hv)
    have q0 : (residueCardAbove v : ℂ) ≠ 0 := by exact_mod_cast (UnitaryConverseTheorem.TwistChoiceAlgebra.residueCardAbove_pos v).ne'
    have r : ((residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ)) ^ 2 = (residueCardAbove v : ℂ)⁻¹ := by
      rw [sq, ← Complex.cpow_add _ _ q0, ← Complex.cpow_neg_one]; norm_num
    obtain ⟨l, hl⟩ := Quot.exists_rep (N (chosenPlaceAbove₂ v))
    have hl' : N (chosenPlaceAbove₂ v) = (l : Multiset ℂ) := hl.symm
    have p : (List.ofFn (y (chosenPlaceAbove₂ v))).Perm (l ++ l.map (· * (-1))) := by
      have := h (chosenPlaceAbove₂ v)
      rw [hl', h1 hv, ms, Fin.univ_val_map, Multiset.map_coe, Multiset.coe_add] at this
      exact Multiset.coe_eq_coe.1 this
    rw [UnitaryConverseTheorem.TwistChoiceAlgebra.prod_placesAbove_of_not_split hv, e0, h1 hv, hl', ← asaiFactor_append_neg _ _ r, ← asaiFactor_eq_of_perm _ _ p, asaiFactor_ofFn]
    simp only [invAsaiLValueAtOne, if_neg hv, div_eq_mul_inv]
end CyclicBaseChange.IrreducibleSupportProducts
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.AsaiFactorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open BaseChangeAndInduction.UnitarityOfLifts (od uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
variable {k : Fld} [NumberField k]
theorem satake_singleton_unitaryDual (ρ : CF k) (v : AutomorphicTensorProduct.Pl k) : satI {NormalisedDualForm ρ} v = sat ((uu ρ).dual.loc v) := by
  simp [satI, NormalisedDualForm]
theorem eval_eq_prod_rankinSelberg_euler (hG : Glob) (hE : LocalExponentBounds) (A : Isob k) (ρ : CF k) (v : AutomorphicTensorProduct.Pl k) (hs : ∀ π ∈ A, ((uu π).loc v).Sph)
    (hρ : ((uu ρ).loc v).Sph) (s : ℂ) :
    (eulerPolynomial₂ (tens (satI A v) (satI {NormalisedDualForm ρ} v))).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) =
      ∏ i : A.toEnumFinset, RankinSelbergTheory.eul (sa hG (U i.1.1) v) (sa hG (NormalisedDualForm ρ) v) ((SymplecticTransfer.qv v : ℂ) ^ (-(s + yy i.1.1))) := by
  have e2 : sat ((uu ρ).dual.loc v) = ms (sa hG (NormalisedDualForm ρ) v) :=
    (sa_spec hG (NormalisedDualForm ρ) v (BaseChangeAndInduction.UnitarityOfLifts.sat_dual hG hE (uu ρ) ρ.2 (unitaryNormalisation_unitary _) v hρ).1).2
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (show SymplecticTransfer.qv v ≠ 0 by linarith [BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v])
  rw [satake_singleton_unitaryDual, e2]
  have e3 : eulerPolynomial₂ (tens (satI A v) (ms (sa hG (NormalisedDualForm ρ) v))) =
      (A.map fun π => eulerPolynomial₂ (tens (sat (π.f.loc v)) (ms (sa hG (NormalisedDualForm ρ) v)))).prod := by
    have := BaseChangeAndInduction.UnitarityOfLifts.eulerPoly_tensor_bind A ({()} : Multiset Unit) (fun π => sat (π.f.loc v)) (fun _ => ms (sa hG (NormalisedDualForm ρ) v))
    simpa [satI] using this
  rw [e3, Polynomial.eval_multiset_prod, Multiset.map_map, ← BaseChangeAndInduction.UnitarityOfLifts.enum_prod A]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := hs _ (Multiset.mem_of_mem_toEnumFinset i.2)
  have e1 : sat ((uu i.1.1).loc v) = ms (sa hG (U i.1.1) v) := (sa_spec hG (U i.1.1) v hi).2
  have e4 : ∀ t : Multiset ℂ, t = t.map (· * (1 : ℂ)) := fun t => by
    rw [show (fun x : ℂ => x * 1) = id from funext mul_one, Multiset.map_id]
  simp only [Function.comp]
  rw [(BaseChangeAndInduction.UnitarityOfLifts.satake_eq_map_unitaryNormalisation hG hE _ v hi).2, e4 (ms (sa hG (NormalisedDualForm ρ) v)), BaseChangeAndInduction.UnitarityOfLifts.tens_map_eval, e1, BaseChangeAndInduction.UnitarityOfLifts.eval_tens, mul_one, ← Complex.cpow_add _ _ q0]
  congr 2
  ring
set_option maxHeartbeats 1000000 in
theorem eulerProduct_unbounded_of_min_shift (I : In) (B : Isob k) (ρ : CF k) (mρ : ρ ∈ B) (hmin : ∀ ρ' ∈ B, yy ρ ≤ yy ρ') (S : Finset (AutomorphicTensorProduct.Pl k))
    (hS : ∀ v ∉ S, ∀ π ∈ B, ((uu π).loc v).Sph) (C : ℝ)
    (hC : ∀ s : ℝ, 1 - yy ρ < s → ∀ L, HasProd (fun v : {v // v ∉ S} =>
      ((eulerPolynomial₂ (tens (satI B v.1) (satI {NormalisedDualForm ρ} v.1))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹) L → ‖L‖ ≤ C) : False := by
  have hG := I.glob
  have hE := I.exp
  have hP := I.part
  let is : B.toEnumFinset := ⟨(ρ, 0), BaseChangeAndInduction.UnitarityOfLifts.mem_enum B ρ mρ⟩
  set s0 : ℝ := 1 - yy ρ with hs0
  have mB : ∀ i : B.toEnumFinset, i.1.1 ∈ B := fun i => Multiset.mem_of_mem_toEnumFinset i.2
  have sA : ∀ i : B.toEnumFinset, RankinSelbergTheory.Sat (uu i.1.1) S (sa hG (U i.1.1)) := fun i w hw =>
    (sa_spec hG (U i.1.1) w (hS w hw _ (mB i))).1
  have sD : RankinSelbergTheory.Sat (uu ρ).dual S (sa hG (NormalisedDualForm ρ)) := fun w hw =>
    (sa_spec hG (NormalisedDualForm ρ) w (BaseChangeAndInduction.UnitarityOfLifts.sat_dual hG hE _ ρ.2 (unitaryNormalisation_unitary _) w (hS w hw _ mρ)).1).1
  let a : B.toEnumFinset → ℂ := fun p => ((yy p.1.1 : ℝ) : ℂ)
  choose F R dF dR nR nF pR H using fun p : B.toEnumFinset =>
    partial_lFunction_eq_entire_quotient hP (uu p.1.1) (uu ρ).dual S _ _ p.1.1.2 ρ.2 (unitaryNormalisation_unitary _) (unitaryNormalisation_unitary _).dual (sA p) sD ((s0 : ℂ) + a p)
  let Φ : ℂ → ℂ := fun z => ∏ p, F p (z + a p) / R p (z + a p)
  let N : ℕ := ∑ p : B.toEnumFinset, od (uu p.1.1) (uu ρ).dual ((s0 : ℂ) + a p)
  have N1 : 1 ≤ N := by
    have e : (s0 : ℂ) + a is = ((1 : ℝ) : ℂ) := by
      simp only [a, hs0, is]; push_cast; ring
    have := Finset.single_le_sum (f := fun p : B.toEnumFinset => od (uu p.1.1) (uu ρ).dual ((s0 : ℂ) + a p))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ is)
    simp only [e] at this
    have e1 : od (uu is.1.1) (uu ρ).dual ((1 : ℝ) : ℂ) = 1 := BaseChangeAndInduction.UnitarityOfLifts.od_uu_dual_one_eq_one ρ
    rw [e1] at this
    exact this
  have a1 : ∀ p, 1 ≤ ((s0 : ℂ) + a p).re := fun p => by
    simp only [a, Complex.add_re, Complex.ofReal_re]
    linarith [hmin _ (mB p)]
  have C0 : ∀ s : ℝ, s0 < s → s < s0 + 1 → ‖Φ s‖ ≤ C * (s - s0) := fun s h1 h2 => by
    have ha : ∀ p, 1 < ((s : ℂ) + a p).re := fun p => by
      have := a1 p
      simp only [Complex.add_re, Complex.ofReal_re] at this ⊢
      linarith
    have L := hasProd_prod (s := Finset.univ) fun p _ => H p _ (ha p)
    have E : (fun v : {v // v ∉ S} => ∏ p : B.toEnumFinset,
        (RankinSelbergTheory.eul (sa hG (U p.1.1) v.1) (sa hG (NormalisedDualForm ρ) v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-((s : ℂ) + a p))))⁻¹) =
        fun v : {v // v ∉ S} => ((eulerPolynomial₂ (tens (satI B v.1) (satI {NormalisedDualForm ρ} v.1))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹ := by
      funext v
      rw [Finset.prod_inv_distrib, eval_eq_prod_rankinSelberg_euler hG hE B ρ v.1 (hS v.1 v.2) (hS v.1 v.2 _ mρ) s]
    have L' : HasProd (fun v : {v // v ∉ S} => ∏ p : B.toEnumFinset,
        (RankinSelbergTheory.eul (sa hG (U p.1.1) v.1) (sa hG (NormalisedDualForm ρ) v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-((s : ℂ) + a p))))⁻¹) _ := L
    rw [E] at L'
    have bd := hC s h1 _ L'
    have d0 : (0 : ℝ) < s - s0 := by linarith
    have d1 : ((s : ℂ) - s0) ≠ 0 := by exact_mod_cast d0.ne'
    have e : Φ s = (∏ p, F p (s + a p) / (((s : ℂ) + a p - ((s0 : ℂ) + a p)) ^ od (uu p.1.1) (uu ρ).dual ((s0 : ℂ) + a p) * R p (s + a p))) *
        ((s : ℂ) - s0) ^ N := by
      simp only [N, Φ]
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      have r0 := pR p _ (ha p)
      rw [add_sub_add_right_eq_sub]
      field_simp
    rw [e, norm_mul, norm_pow]
    have n1 : ‖(s : ℂ) - s0‖ = s - s0 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg d0.le]
    rw [n1]
    have C1 : 0 ≤ C := (norm_nonneg _).trans bd
    have p1 : (s - s0) ^ N ≤ s - s0 := by
      calc (s - s0) ^ N ≤ (s - s0) ^ 1 := pow_le_pow_of_le_one d0.le (by linarith) N1
        _ = s - s0 := pow_one _
    exact mul_le_mul bd p1 (by positivity) C1
  have cont : ContinuousAt Φ (s0 : ℂ) := by
    refine tendsto_finsetProd _ fun p _ => ?_
    exact ContinuousAt.div ((dF p).continuous.comp (continuous_id.add continuous_const)).continuousAt
      ((dR p).continuous.comp (continuous_id.add continuous_const)).continuousAt (nR p)
  have z := zero_of_bd Φ s0 C cont C0
  exact (Finset.prod_ne_zero_iff.2 fun p _ => div_ne_zero (nF p (a1 p)) (nR p)) z
end CyclicBaseChange.AsaiFactorProduct
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.AsaiFactorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
theorem tri_norm (t : Multiset ℂ) (x : ℝ) (x0 : 0 ≤ x) (h : ∀ w ∈ t, ‖w‖ * x < 1) :
    ∃ ρ : ℝ, HasSum (fun m : ℕ => x ^ (m + 1) / ((m : ℝ) + 1) * (pw t (m + 1)).re) ρ ∧
      ‖((eulerPolynomial₂ t).eval (x : ℂ))⁻¹‖ = Real.exp ρ := by
  set W := t.map ((x : ℂ) * ·) with hW
  have hm : ∀ w ∈ W, ‖w‖ < 1 := fun w hw => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg x0, mul_comm]
    exact h c hc
  obtain ⟨h1, h2⟩ := hasSum_log W hm
  set Λ := (W.map fun w => -Complex.log (1 - w)).sum with hΛ
  have e : ∀ m : ℕ, pw W (m + 1) / ((m : ℂ) + 1) =
      ((x ^ (m + 1) / ((m : ℝ) + 1) : ℝ) : ℂ) * pw t (m + 1) := fun m => by
    rw [hW, powerSum_map_mul]
    push_cast; ring
  simp only [e] at h1
  refine ⟨Λ.re, ?_, ?_⟩
  · have h3 := Complex.reCLM.hasSum h1
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul] at h3
    exact h3
  · rw [← Complex.norm_exp, ← h2, eval_eulerPolynomial_eq_prod, hW, Multiset.map_map, ← Multiset.prod_map_inv]
    congr 2
    refine Multiset.map_congr rfl fun a _ => ?_
    simp [mul_comm]
theorem norm_powerSum_le₂ (A : Multiset ℂ) (c : ℝ) (c0 : 0 ≤ c) (h : ∀ a ∈ A, ‖a‖ ≤ c) (m : ℕ) : ‖pw A m‖ ≤ A.card * c ^ m := by
  induction A using Multiset.induction_on with
  | empty => simp [pw]
  | cons a s ih =>
    rw [powerSum_cons₂, Multiset.card_cons]
    push_cast
    have i1 := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have e : ‖a ^ m‖ ≤ c ^ m := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h a (Multiset.mem_cons_self _ _)) m
    have := norm_add_le (a ^ m) (pw s m)
    nlinarith
theorem elem (q δ : ℝ) (q1 : 1 < q) (a b c : ℂ) (ha : ‖a‖ ≤ q ^ δ) (hb : ‖b‖ ^ 2 < q) (hc : ‖c‖ ^ 2 < q) :
    ‖a * b * c‖ < q ^ (1 + δ) := by
  have q0 : 0 < q := by linarith
  have p : 0 < q ^ δ := Real.rpow_pos_of_pos q0 _
  rw [Real.rpow_add q0, Real.rpow_one, norm_mul, norm_mul, mul_assoc]
  have bc : ‖b‖ * ‖c‖ < q := by
    have : ‖b‖ * ‖c‖ ≤ (‖b‖ ^ 2 + ‖c‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖b‖ - ‖c‖)]
    linarith
  have n0 : 0 ≤ ‖b‖ * ‖c‖ := by positivity
  calc ‖a‖ * (‖b‖ * ‖c‖) ≤ q ^ δ * (‖b‖ * ‖c‖) := mul_le_mul_of_nonneg_right ha n0
    _ < q ^ δ * q := mul_lt_mul_of_pos_left bc p
    _ = q * q ^ δ := mul_comm _ _
variable {k : Fld} [NumberField k]
def E (Y : Isob k) (S : Finset (AutomorphicTensorProduct.Pl k)) (s : ℝ) (x : {v // v ∉ S} × ℕ) : ℝ :=
  ‖pw (satI Y x.1.1) (x.2 + 1)‖ ^ 2 * SymplecticTransfer.qv x.1.1 ^ (-(((x.2 : ℝ) + 1) * s)) / ((x.2 : ℝ) + 1)
theorem qp (v : AutomorphicTensorProduct.Pl k) : (0 : ℝ) < SymplecticTransfer.qv v := by linarith [one_lt_q v]
theorem E0 (Y : Isob k) (S : Finset (AutomorphicTensorProduct.Pl k)) (s : ℝ) (x) : 0 ≤ E Y S s x := by
  have := qp x.1.1
  simp only [E]
  positivity
theorem summable_of_unitary_of_spherical (I : In) {Y : Isob k} (uY : AutomorphicTensorProduct.Unit Y) (S : Finset (AutomorphicTensorProduct.Pl k)) (g : ∀ v ∉ S, SphI Y v) (s₂ : ℝ) (h1 : 1 < s₂) :
    Summable (E Y S s₂) := by
  have hG := I.glob
  have mY : ∀ i : Y.toEnumFinset, i.1.1 ∈ Y := fun i => Multiset.mem_of_mem_toEnumFinset i.2
  have sY : ∀ i : Y.toEnumFinset, RankinSelbergTheory.Sat i.1.1.f S (sa hG i.1.1) := fun i w hw =>
    (sa_spec hG i.1.1 w (g w hw _ (mY i))).1
  have J := fun i : Y.toEnumFinset => (I.js k i.1.1.rk i.1.1.f S _ i.1.1.2 (uY _ (mY i)) (sY i)).2 s₂ h1
  let c : ℝ := Fintype.card Y.toEnumFinset
  let D : {v // v ∉ S} × ℕ → ℝ := fun x => c * ∑ i : Y.toEnumFinset,
    ‖∑ j, sa hG i.1.1 x.1.1 j ^ (x.2 + 1)‖ ^ 2 * SymplecticTransfer.qv x.1.1 ^ (-((x.2 + 1 : ℝ) * s₂)) / (x.2 + 1)
  have hD : Summable D := (summable_sum fun i _ => J i).mul_left c
  refine Summable.of_nonneg_of_le (E0 Y S s₂) (fun x => ?_) hD
  obtain ⟨v, m⟩ := x
  have e : pw (satI Y v.1) (m + 1) = ∑ i : Y.toEnumFinset, ∑ j, sa hG i.1.1 v.1 j ^ (m + 1) := by
    rw [satI, powerSum_bind₂, ← enum_sum']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(sa_spec hG i.1.1 v.1 (g v.1 v.2 _ (mY i))).2, pw_ms_eq_sum_pow]
  have b := sq_norm_sum (fun i : Y.toEnumFinset => ∑ j, sa hG i.1.1 v.1 j ^ (m + 1))
  rw [← e] at b
  have y0 : 0 ≤ SymplecticTransfer.qv v.1 ^ (-(((m : ℝ) + 1) * s₂)) := (Real.rpow_pos_of_pos (qp v.1) _).le
  have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have st : D (v, m) = (c * ∑ i : Y.toEnumFinset, ‖∑ j, sa hG i.1.1 v.1 j ^ (m + 1)‖ ^ 2) *
      SymplecticTransfer.qv v.1 ^ (-(((m : ℝ) + 1) * s₂)) / ((m : ℝ) + 1) := by
    simp only [D]
    rw [← Finset.sum_div, ← Finset.sum_mul]
    ring
  rw [st]
  simp only [E]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b y0) m0.le
theorem tri_bd (I : In) {Y Z : Isob k} (uY : AutomorphicTensorProduct.Unit Y) (uZ : AutomorphicTensorProduct.Unit Z) (S : Finset (AutomorphicTensorProduct.Pl k))
    (t A : AutomorphicTensorProduct.Pl k → Multiset ℂ) (n δ : ℝ) (n0 : 0 ≤ n)
    (g : ∀ v ∉ S, SphI Y v ∧ SphI Z v ∧ (∀ a ∈ A v, ‖a‖ ≤ SymplecticTransfer.qv v ^ δ) ∧ ((A v).card : ℝ) ≤ n ∧
      (∀ m, ‖pw (t v) m‖ = ‖pw (A v) m‖ * ‖pw (satI Y v) m‖ * ‖pw (satI Z v) m‖) ∧
      ∀ w ∈ t v, ‖w‖ < SymplecticTransfer.qv v ^ (1 + δ))
    (s₁ : ℝ) (h1 : 1 + δ < s₁) :
    ∃ C : ℝ, ∀ s : ℝ, s₁ ≤ s → ∀ L, HasProd (fun v : {v // v ∉ S} =>
      ((eulerPolynomial₂ (t v.1)).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹) L → ‖L‖ ≤ C := by
  set s₂ := s₁ - δ with hs₂
  have h2 : 1 < s₂ := by rw [hs₂]; linarith
  let D : {v // v ∉ S} × ℕ → ℝ := fun x => n * (E Y S s₂ x + E Z S s₂ x)
  have hD : Summable D := ((summable_of_unitary_of_spherical I uY S (fun v hv => (g v hv).1) s₂ h2).add
    (summable_of_unitary_of_spherical I uZ S (fun v hv => (g v hv).2.1) s₂ h2)).mul_left n
  have D0 : ∀ x, 0 ≤ D x := fun x => mul_nonneg n0 (add_nonneg (E0 _ _ _ _) (E0 _ _ _ _))
  refine ⟨Real.exp (∑' x, D x), fun s hs L hL => ?_⟩
  have qc : ∀ v : AutomorphicTensorProduct.Pl k, (SymplecticTransfer.qv v : ℂ) ^ (-(s : ℂ)) = ((SymplecticTransfer.qv v ^ (-s) : ℝ) : ℂ) := fun v => by
    rw [Complex.ofReal_cpow (qp v).le]; push_cast; rfl
  have ex : ∀ v : {v // v ∉ S}, ∃ ρ : ℝ, HasSum (fun m : ℕ => (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) / ((m : ℝ) + 1) * (pw (t v.1) (m + 1)).re) ρ ∧
      ‖((eulerPolynomial₂ (t v.1)).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹‖ = Real.exp ρ := fun v => by
    rw [qc]
    refine tri_norm _ _ (Real.rpow_pos_of_pos (qp v.1) _).le fun w hw => ?_
    have b := (g v.1 v.2).2.2.2.2.2 w hw
    have q0 := qp v.1
    have l : SymplecticTransfer.qv v.1 ^ (-s) ≤ SymplecticTransfer.qv v.1 ^ (-(1 + δ)) :=
      Real.rpow_le_rpow_of_exponent_le (one_lt_q v.1).le (by linarith)
    have p : 0 < SymplecticTransfer.qv v.1 ^ (-s) := Real.rpow_pos_of_pos q0 _
    calc ‖w‖ * SymplecticTransfer.qv v.1 ^ (-s) < SymplecticTransfer.qv v.1 ^ (1 + δ) * SymplecticTransfer.qv v.1 ^ (-s) := mul_lt_mul_of_pos_right b p
      _ ≤ SymplecticTransfer.qv v.1 ^ (1 + δ) * SymplecticTransfer.qv v.1 ^ (-(1 + δ)) := mul_le_mul_of_nonneg_left l (Real.rpow_pos_of_pos q0 _).le
      _ = 1 := by rw [← Real.rpow_add q0]; simp
  choose ρ r1 r2 using ex
  refine prod_le_of D hD D0 _ _ ρ r1 r2 (fun v m => ?_) hL
  obtain ⟨-, -, a1, a2, a3, -⟩ := g v.1 v.2
  have q0 := qp v.1
  have c0 : 0 ≤ SymplecticTransfer.qv v.1 ^ δ := (Real.rpow_pos_of_pos q0 _).le
  have x0 : 0 ≤ SymplecticTransfer.qv v.1 ^ (-s) := (Real.rpow_pos_of_pos q0 _).le
  have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set P := ‖pw (satI Y v.1) (m + 1)‖ with hP
  set Q := ‖pw (satI Z v.1) (m + 1)‖ with hQ
  have P0 : 0 ≤ P := norm_nonneg _
  have Q0 : 0 ≤ Q := norm_nonneg _
  have pa : ‖pw (A v.1) (m + 1)‖ ≤ n * (SymplecticTransfer.qv v.1 ^ δ) ^ (m + 1) :=
    (norm_powerSum_le₂ _ _ c0 a1 _).trans (mul_le_mul_of_nonneg_right a2 (pow_nonneg c0 _))
  have re : (pw (t v.1) (m + 1)).re ≤ n * (SymplecticTransfer.qv v.1 ^ δ) ^ (m + 1) * (P ^ 2 + Q ^ 2) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [a3, mul_assoc]
    have : P * Q ≤ P ^ 2 + Q ^ 2 := by nlinarith [sq_nonneg (P - Q), mul_nonneg P0 Q0]
    exact mul_le_mul pa this (mul_nonneg P0 Q0) (mul_nonneg n0 (pow_nonneg c0 _))
  have hy : (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) * (SymplecticTransfer.qv v.1 ^ δ) ^ (m + 1) ≤ SymplecticTransfer.qv v.1 ^ (-(((m : ℝ) + 1) * s₂)) := by
    rw [← mul_pow, ← Real.rpow_add q0, ← Real.rpow_natCast, ← Real.rpow_mul q0.le]
    refine Real.rpow_le_rpow_of_exponent_le (one_lt_q v.1).le ?_
    push_cast
    rw [hs₂]
    nlinarith
  have st : D (v, m) = n * (P ^ 2 + Q ^ 2) * SymplecticTransfer.qv v.1 ^ (-(((m : ℝ) + 1) * s₂)) / ((m : ℝ) + 1) := by
    simp only [D, E, hP, hQ]
    ring
  rw [st, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ m0.le
  have K0 : 0 ≤ n * (P ^ 2 + Q ^ 2) := by positivity
  calc (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) * (pw (t v.1) (m + 1)).re
      ≤ (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) * (n * (SymplecticTransfer.qv v.1 ^ δ) ^ (m + 1) * (P ^ 2 + Q ^ 2)) :=
        mul_le_mul_of_nonneg_left re (pow_nonneg x0 _)
    _ = n * (P ^ 2 + Q ^ 2) * ((SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) * (SymplecticTransfer.qv v.1 ^ δ) ^ (m + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy K0
end CyclicBaseChange.AsaiFactorProduct
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.IrreducibleSupportProducts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange CyclicBaseChange.AsaiFactorProduct
def IsBoundedNonvanishingOnHalfPlane (L : ℂ → ℂ) : Prop := DifferentiableOn ℂ L {s | 0 < s.re} ∧ (∀ s : ℂ, 0 < s.re → L s ≠ 0) ∧
  (∀ a > 0, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → ‖L s‖ ≤ C) ∧ ∃ c > (0 : ℝ), ∀ᶠ x : ℝ in 𝓝[>] 0, c ≤ ‖L x‖
def HasBoundedEulerProduct {ι : Type} (F : ι → ℂ → ℂ) : Prop := ∃ L, IsBoundedNonvanishingOnHalfPlane L ∧ ∀ s : ℂ, 0 < s.re → HasProd (fun w => (F w s)⁻¹) (L s)
theorem hasBoundedEulerProduct_one {ι : Type} : HasBoundedEulerProduct (ι := ι) fun _ _ => 1 :=
  ⟨fun _ => 1, ⟨differentiableOn_const _, fun _ _ => one_ne_zero, fun a _ => ⟨1, fun _ _ => by simp⟩,
    1, one_pos, Eventually.of_forall fun _ => by simp⟩, fun s _ => by simpa using hasProd_one⟩
theorem hasBoundedEulerProduct_mul {ι : Type} {F G : ι → ℂ → ℂ} (hF : HasBoundedEulerProduct F) (hG : HasBoundedEulerProduct G) : HasBoundedEulerProduct fun w s => F w s * G w s := by
  obtain ⟨L, ⟨a1, a2, a3, c, c0, a4⟩, a5⟩ := hF
  obtain ⟨M, ⟨b1, b2, b3, d, d0, b4⟩, b5⟩ := hG
  refine ⟨fun s => L s * M s, ⟨a1.mul b1, fun s h => mul_ne_zero (a2 s h) (b2 s h), fun a h => ?_, c * d, mul_pos c0 d0, ?_⟩,
    fun s h => ?_⟩
  · obtain ⟨C, hC⟩ := a3 a h
    obtain ⟨D, hD⟩ := b3 a h
    exact ⟨C * D, fun s hs => by
      rw [norm_mul]; exact mul_le_mul (hC s hs) (hD s hs) (norm_nonneg _) ((norm_nonneg _).trans (hC s hs))⟩
  · filter_upwards [a4, b4] with x h1 h2
    rw [norm_mul]; exact mul_le_mul h1 h2 d0.le (norm_nonneg _)
  · simpa only [mul_inv] using (a5 s h).mul (b5 s h)
theorem eulerFactor_mprod {ι : Type} {κ : Type*} (X : Multiset κ) (F : κ → ι → ℂ → ℂ) (h : ∀ p ∈ X, HasBoundedEulerProduct (F p)) :
    HasBoundedEulerProduct fun w s => (X.map fun p => F p w s).prod := by
  induction X using Multiset.induction_on with
  | empty => simpa using hasBoundedEulerProduct_one
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact hasBoundedEulerProduct_mul (h a (by simp)) (ih fun i m => h i (by simp [m]))
theorem isBoundedNonvanishingOnHalfPlane_of_factor {L f g : ℂ → ℂ} (df : Differentiable ℂ f) (dg : Differentiable ℂ g) (nf : ∀ s : ℂ, 0 ≤ s.re → f s ≠ 0)
    (e : ∀ s : ℂ, 0 < s.re → f s = g s * L s) (bd : ∀ a > 0, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → ‖L s‖ ≤ C) : IsBoundedNonvanishingOnHalfPlane L := by
  have ng : ∀ s : ℂ, 0 < s.re → g s ≠ 0 := fun s h z => nf s h.le (by rw [e s h, z, zero_mul])
  refine ⟨?_, fun s h z => nf s h.le (by rw [e s h, z, mul_zero]), bd, ‖f 0‖ / 2 / (‖g 0‖ + 1), ?_, ?_⟩
  · refine (df.differentiableOn.div dg.differentiableOn ng).congr fun s h => ?_
    rw [Pi.div_apply, e s h, mul_div_cancel_left₀ _ (ng s h)]
  · have := norm_pos_iff.2 (nf 0 (by simp))
    positivity
  · have f0 := norm_pos_iff.2 (nf 0 (by simp))
    have t : ∀ {u : ℂ → ℂ}, Differentiable ℂ u → Tendsto (fun x : ℝ => ‖u x‖) (𝓝[>] 0) (𝓝 ‖u 0‖) := fun {u} du => by
      have := ((du.continuous.comp Complex.continuous_ofReal).norm.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    filter_upwards [(t df).eventually_const_le (by linarith : ‖f 0‖ / 2 < ‖f 0‖),
      (t dg).eventually_le_const (by linarith : ‖g 0‖ < ‖g 0‖ + 1), self_mem_nhdsWithin] with x h1 h2 (h3 : 0 < x)
    rw [e x (by simpa using h3), norm_mul] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (L x)]
variable {k : Fld} [NumberField k] {n m : ℕ}
theorem rankinSelberg_eulerProduct_bounded (I : In) (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary)
    (S : Finset (AutomorphicTensorProduct.Pl k)) {α β} (ha : RankinSelbergTheory.Sat π S α) (hb : RankinSelbergTheory.Sat π' S β) (s₂ : ℝ) (h2 : 1 < s₂) :
    ∃ C : ℝ, ∀ s : ℂ, s₂ ≤ s.re → ∀ L, HasProd (fun v : {v // v ∉ S} =>
      (RankinSelbergTheory.eul (α v) (β v) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) L → ‖L‖ ≤ C := by
  obtain ⟨a1, a2⟩ := I.js k n π S α hn u ha
  obtain ⟨b1, b2⟩ := I.js k m π' S β hm u' hb
  have hD := (a2 s₂ h2).add (b2 s₂ h2)
  refine ⟨Real.exp (∑' x : {v // v ∉ S} × ℕ, (‖∑ i, α x.1 i ^ (x.2 + 1)‖ ^ 2 * SymplecticTransfer.qv x.1.1 ^ (-((x.2 + 1 : ℝ) * s₂)) / (x.2 + 1) +
      ‖∑ i, β x.1 i ^ (x.2 + 1)‖ ^ 2 * SymplecticTransfer.qv x.1.1 ^ (-((x.2 + 1 : ℝ) * s₂)) / (x.2 + 1))), fun s hs L hL => ?_⟩
  let ω : AutomorphicTensorProduct.Pl k → ℂ := fun v => (SymplecticTransfer.qv v : ℂ) ^ (-((s.im : ℂ) * Complex.I))
  have ω1 : ∀ v, ‖ω v‖ = 1 := fun v => by
    simp only [ω]; rw [Complex.norm_cpow_eq_rpow_re_of_pos (qp v)]; simp
  have qc : ∀ v : AutomorphicTensorProduct.Pl k, (SymplecticTransfer.qv v : ℂ) ^ (-s) = ω v * ((SymplecticTransfer.qv v ^ (-s.re) : ℝ) : ℂ) := fun v => by
    rw [Complex.ofReal_cpow (qp v).le, ← Complex.cpow_add _ _ (by exact_mod_cast (qp v).ne')]
    congr 1
    conv_lhs => rw [← Complex.re_add_im s]
    push_cast; ring
  let t : AutomorphicTensorProduct.Pl k → Multiset ℂ := fun v => tens (ms fun i => ω v * α v i) (ms (β v))
  have ex : ∀ v : {v // v ∉ S}, ∃ ρ : ℝ, HasSum (fun j : ℕ => (SymplecticTransfer.qv v.1 ^ (-s.re)) ^ (j + 1) / ((j : ℝ) + 1) *
      (pw (t v.1) (j + 1)).re) ρ ∧ ‖(RankinSelbergTheory.eul (α v) (β v) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹‖ = Real.exp ρ := fun v => by
    have e : RankinSelbergTheory.eul (α v) (β v) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)) = (eulerPolynomial₂ (t v.1)).eval ((SymplecticTransfer.qv v.1 ^ (-s.re) : ℝ) : ℂ) := by
      rw [BaseChangeAndInduction.UnitarityOfLifts.eval_tens, qc]
      exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
    rw [e]
    refine tri_norm _ _ (Real.rpow_pos_of_pos (qp v.1) _).le fun w hw => ?_
    obtain ⟨a, ma, hw⟩ := Multiset.mem_bind.1 hw
    obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 hw
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ma
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 mb
    have q0 := qp v.1
    have l : SymplecticTransfer.qv v.1 ^ (-s.re) ≤ (SymplecticTransfer.qv v.1)⁻¹ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le (one_lt_q v.1).le (by linarith)
    have b : ‖ω v.1 * α v.1 i * β v.1 j‖ < SymplecticTransfer.qv v.1 := by
      rw [norm_mul, norm_mul, ω1, one_mul]
      nlinarith [a1 v.1 v.2 i, b1 v.1 v.2 j, sq_nonneg (‖α v.1 i‖ - ‖β v.1 j‖)]
    calc _ ≤ ‖ω v.1 * α v.1 i * β v.1 j‖ * (SymplecticTransfer.qv v.1)⁻¹ := mul_le_mul_of_nonneg_left l (norm_nonneg _)
      _ < SymplecticTransfer.qv v.1 * (SymplecticTransfer.qv v.1)⁻¹ := mul_lt_mul_of_pos_right b (inv_pos.2 q0)
      _ = 1 := mul_inv_cancel₀ q0.ne'
  choose ρ r1 r2 using ex
  refine prod_le_of _ hD (fun x => by have := qp x.1.1; positivity) _ _ ρ r1 r2 (fun v j => ?_) hL
  have q0 := qp v.1
  have x0 : 0 ≤ SymplecticTransfer.qv v.1 ^ (-s.re) := (Real.rpow_pos_of_pos q0 _).le
  have m0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  set P := ‖∑ i, α v.1 i ^ (j + 1)‖ with hP
  set Q := ‖∑ i, β v.1 i ^ (j + 1)‖ with hQ
  have re : (pw (t v.1) (j + 1)).re ≤ P ^ 2 + Q ^ 2 := by
    refine (Complex.re_le_norm _).trans ?_
    simp only [t, powerSum_tensor₂, pw_ms_eq_sum_pow, mul_pow, ← Finset.mul_sum, norm_mul, norm_pow, ω1, one_pow, one_mul]
    nlinarith [sq_nonneg (P - Q), mul_nonneg (norm_nonneg _ : 0 ≤ P) (norm_nonneg _ : 0 ≤ Q)]
  have hy : (SymplecticTransfer.qv v.1 ^ (-s.re)) ^ (j + 1) ≤ SymplecticTransfer.qv v.1 ^ (-(((j : ℝ) + 1) * s₂)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le]
    refine Real.rpow_le_rpow_of_exponent_le (one_lt_q v.1).le ?_
    push_cast
    nlinarith
  show _ ≤ P ^ 2 * _ / _ + Q ^ 2 * _ / _
  rw [← add_div, ← add_mul, div_mul_eq_mul_div, mul_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul re hy (pow_nonneg x0 _) (by positivity)) m0.le
theorem PE_rankinSelberg_euler_factors (I : In) (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary)
    (S : Finset (AutomorphicTensorProduct.Pl k)) {α β} (ha : RankinSelbergTheory.Sat π S α) (hb : RankinSelbergTheory.Sat π' S β) (c : ℝ) (hc : 0 ≤ c) :
    HasBoundedEulerProduct fun (v : {v // v ∉ S}) s => RankinSelbergTheory.eul (α v) (β v) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(1 + 2 * s + c))) := by
  have re : ∀ s : ℂ, (1 + 2 * s + c).re = 1 + 2 * s.re + c := fun s => by simp
  have dA : Differentiable ℂ fun s : ℂ => 1 + 2 * s + c := by fun_prop
  have key : ∀ f g L : ℂ → ℂ, Differentiable ℂ f → Differentiable ℂ g → RankinSelbergTheory.IsPartialRankinSelbergL S α β L → (∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) →
      (∀ s : ℂ, 1 < s.re → f s = g s * L s) →
      HasBoundedEulerProduct fun (v : {v // v ∉ S}) s => RankinSelbergTheory.eul (α v) (β v) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(1 + 2 * s + c))) := fun f g L df dg hL nf e => by
    refine ⟨fun s => L (1 + 2 * s + c), isBoundedNonvanishingOnHalfPlane_of_factor (df.comp dA) (dg.comp dA) (fun s h => nf _ (by rw [re]; linarith))
      (fun s h => e _ (by rw [re]; linarith)) fun a a0 => ?_, fun s h => hL _ (by rw [re]; linarith)⟩
    obtain ⟨C, hC⟩ := rankinSelberg_eulerProduct_bounded I π π' hn hm u u' S ha hb (1 + a) (by linarith)
    exact ⟨C, fun s h => hC _ (by rw [re]; linarith) _ (hL _ (by rw [re]; linarith))⟩
  obtain ⟨p1, p2⟩ := I.part k n m π π' S α β hn hm u u' ha hb
  by_cases d : ∃ t, RankinSelbergTheory.Du π π' t
  · obtain ⟨t, d⟩ := d
    obtain ⟨f, L, df, -, hL, nf, e⟩ := p2 t d
    exact key f (fun s => s - 1 - t * Complex.I) L df (by fun_prop) hL nf e
  · obtain ⟨L, dL, -, hL, nL⟩ := p1 fun t h => d ⟨t, h⟩
    exact key L (fun _ => 1) L dL (differentiable_const _) hL nL fun s _ => (one_mul _).symm
end CyclicBaseChange.IrreducibleSupportProducts
end
end
