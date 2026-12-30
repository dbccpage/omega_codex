import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.SatakeBounds
section
open scoped Classical
noncomputable section
namespace CyclicBaseChange.PowerSumLowerBound
def op : List ℂ → (ℕ → ℂ) → ℕ → ℂ
  | [], f, j => f j
  | a :: L, f, j => op L f (j + 1) - a * op L f j
theorem op_add (L : List ℂ) (f g : ℕ → ℂ) (j : ℕ) : op L (fun i => f i + g i) j = op L f j + op L g j := by
  induction L generalizing j with
  | nil => rfl
  | cons a L ih => simp only [op, ih]; ring
theorem op_smul (L : List ℂ) (c : ℂ) (f : ℕ → ℂ) (j : ℕ) : op L (fun i => c * f i) j = c * op L f j := by
  induction L generalizing j with
  | nil => rfl
  | cons a L ih => simp only [op, ih]; ring
theorem op_pow (L : List ℂ) (x : ℂ) (j : ℕ) : op L (fun i => x ^ i) j = (L.map (x - ·)).prod * x ^ j := by
  induction L generalizing j with
  | nil => simp [op]
  | cons a L ih => simp only [op, ih, List.map_cons, List.prod_cons]; ring
theorem op_const0 (L : List ℂ) (j : ℕ) : op L (fun _ => 0) j = 0 := by
  induction L generalizing j with
  | nil => rfl
  | cons a L ih => simp [op, ih]
theorem op_sum (L M : List ℂ) (h : ∀ x ∈ M, x ∈ L) (j : ℕ) : op L (fun i => (M.map (· ^ i)).sum) j = 0 := by
  induction M with
  | nil => simpa using op_const0 L j
  | cons x M ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [op_add, ih fun y hy => h y (List.mem_cons_of_mem _ hy), op_pow,
      List.prod_eq_zero (List.mem_map.2 ⟨x, h x List.mem_cons_self, sub_self x⟩)]
    simp
def dl (i : ℕ) : ℂ := if i = 0 then 1 else 0
theorem operator_delta_eq_prod_neg (L : List ℂ) (j : ℕ) : op L dl j = if j = 0 then (L.map (- ·)).prod else 0 := by
  induction L generalizing j with
  | nil => simp [op, dl]
  | cons a L ih =>
    simp only [op, ih, List.map_cons, List.prod_cons]
    by_cases h : j = 0 <;> simp [h]
theorem norm_prod_neg (L : List ℂ) (h : ∀ a ∈ L, ‖a‖ = 1) : ‖(L.map (- ·)).prod‖ = 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, norm_neg]
    rw [ih fun b hb => h b (List.mem_cons_of_mem _ hb), h a List.mem_cons_self, one_mul]
theorem op_bd (L : List ℂ) (h : ∀ a ∈ L, ‖a‖ = 1) (f : ℕ → ℂ) {ε : ℝ} (n : ℕ)
    (hf : ∀ j ≤ n + L.length, ‖f j‖ ≤ ε) : ∀ j ≤ n, ‖op L f j‖ ≤ 2 ^ L.length * ε := by
  induction L generalizing n with
  | nil => intro j hj; simpa [op] using hf j (by simpa using hj)
  | cons a L ih =>
    intro j hj
    have hL := fun b hb => h b (List.mem_cons_of_mem a hb)
    have hf' : ∀ j ≤ (n + 1) + L.length, ‖f j‖ ≤ ε := fun i hi => hf i (by simp only [List.length_cons]; omega)
    have b1 := ih hL (n + 1) hf' (j + 1) (by omega)
    have b2 := ih hL (n + 1) hf' j (by omega)
    have e : ‖a * op L f j‖ = ‖op L f j‖ := by rw [norm_mul, h a List.mem_cons_self, one_mul]
    have t := norm_sub_le (op L f (j + 1)) (a * op L f j)
    simp only [op, List.length_cons, pow_succ]
    linarith
theorem exists_pow (L : List ℂ) (hn : L ≠ []) (hu : ∀ a ∈ L, ‖a‖ = 1) :
    ∃ j, 1 ≤ j ∧ j ≤ L.length ∧ 1 / (2 : ℝ) ^ (L.length + 1) ≤ ‖(L.map (· ^ j)).sum‖ := by
  by_contra hc
  push Not at hc
  set p : ℕ → ℂ := fun i => (L.map (· ^ i)).sum with hp
  set g : ℕ → ℂ := fun i => if i = 0 then 0 else p i with hg
  have m1 : 1 ≤ L.length := List.length_pos_iff.2 hn
  have e : p = fun i => (L.length : ℂ) * dl i + g i := by
    funext i
    by_cases h : i = 0
    · subst h; simp [hp, hg, dl]
    · simp [hg, dl, h]
  have z : op L p 0 = 0 := op_sum L L (fun _ h => h) 0
  rw [e, op_add, op_smul, operator_delta_eq_prod_neg, if_pos rfl] at z
  have b := op_bd L hu g (ε := 1 / (2 : ℝ) ^ (L.length + 1)) 0 (fun j hj => by
    by_cases h : j = 0
    · simp only [hg, h, if_true, norm_zero]; positivity
    · simp only [hg, if_neg h]
      exact (hc j (by omega) (by omega)).le) 0 le_rfl
  have e2 : op L g 0 = -((L.length : ℂ) * (L.map (- ·)).prod) := by
    linear_combination z
  rw [e2, norm_neg, norm_mul, norm_prod_neg L hu, mul_one, Complex.norm_natCast] at b
  have e3 : (2 : ℝ) ^ L.length * (1 / (2 : ℝ) ^ (L.length + 1)) = 1 / 2 := by
    rw [pow_succ]; field_simp
  rw [e3] at b
  have : (1 : ℝ) ≤ L.length := by exact_mod_cast m1
  linarith
theorem count_add_le (x y : ℝ) (h : x ≠ y) (N : Multiset ℝ) : N.count x + N.count y ≤ N.card := by
  induction N using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.count_cons, Multiset.card_cons]
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) h
    all_goals omega
theorem card_le (t : Multiset ℂ) (hc : t.map (starRingEnd ℂ) = t.map (·⁻¹)) {x : ℝ} (x1 : 1 < x) :
    2 * (t.filter fun a => ‖a‖ = x).card ≤ t.card := by
  set N := t.map fun a => ‖a‖ with hN
  have hN2 : N = N.map (·⁻¹) := by
    have := congrArg (Multiset.map fun a : ℂ => ‖a‖) hc
    simpa [Multiset.map_map, Function.comp_def, hN] using this
  have c1 : (t.filter fun a => ‖a‖ = x).card = N.count x := by
    rw [hN, Multiset.count_map]
    congr 1
    exact Multiset.filter_congr fun a _ => eq_comm
  have c2 : N.count x⁻¹ = N.count x := by
    conv_lhs => rw [hN2]
    exact Multiset.count_map_eq_count' _ _ inv_injective _
  have ne : x ≠ x⁻¹ := fun e => by
    have := inv_lt_one_of_one_lt₀ x1
    linarith
  have := count_add_le x x⁻¹ ne N
  have cN : N.card = t.card := by simp [hN]
  omega
theorem sum_pow_bd (W : Multiset ℂ) {y : ℝ} (j : ℕ) (h : ∀ a ∈ W, ‖a‖ ≤ y) :
    ‖(W.map (· ^ j)).sum‖ ≤ W.card * y ^ j := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have i := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have n : ‖a ^ j‖ ≤ y ^ j := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h a (Multiset.mem_cons_self _ _)) j
    have := norm_add_le (a ^ j) (s.map (· ^ j)).sum
    push_cast
    linarith
theorem tr_big (t : Multiset ℂ) {q δ δ' : ℝ} {r : ℕ} (q1 : 1 < q) (dd : δ' < δ)
    (h : ∀ α ∈ t, ‖α‖ = q ^ δ ∨ ‖α‖ ≤ q ^ δ') (h1 : ∃ α ∈ t, ‖α‖ = q ^ δ)
    (hr : (t.filter fun a => ‖a‖ = q ^ δ).card ≤ r)
    (hb : (t.card : ℝ) * 2 ^ (r + 2) ≤ q ^ (δ - δ')) :
    ∃ j, 1 ≤ j ∧ j ≤ r ∧ 1 / (2 : ℝ) ^ (r + 2) * (q ^ δ) ^ j ≤ ‖(t.map (· ^ j)).sum‖ := by
  have q0 : 0 < q := by linarith
  set x := q ^ δ with hx
  set y := q ^ δ' with hy
  have x0 : 0 < x := Real.rpow_pos_of_pos q0 _
  have y0 : 0 < y := Real.rpow_pos_of_pos q0 _
  set U := t.filter fun a => ‖a‖ = x with hU
  set W := t.filter fun a => ¬ ‖a‖ = x with hW
  have tUW : t = U + W := (Multiset.filter_add_not _ t).symm
  set L := (U.map fun a => a / (x : ℂ)).toList with hL
  have xc : (x : ℂ) ≠ 0 := by exact_mod_cast x0.ne'
  have lenL : L.length = U.card := by simp [hL]
  have hne : L ≠ [] := by
    obtain ⟨α, ha, hn⟩ := h1
    have : α ∈ U := Multiset.mem_filter.2 ⟨ha, hn⟩
    intro e
    have c0 : U.card = 0 := by rw [← lenL, e]; rfl
    rw [Multiset.card_eq_zero] at c0
    rw [c0] at this
    simp at this
  have hu : ∀ a ∈ L, ‖a‖ = 1 := fun a ha => by
    have : a ∈ U.map fun a => a / (x : ℂ) := by simpa [hL] using ha
    obtain ⟨b, hb', rfl⟩ := Multiset.mem_map.1 this
    rw [norm_div, (Multiset.mem_filter.1 hb').2, Complex.norm_real, Real.norm_of_nonneg x0.le, div_self x0.ne']
  obtain ⟨j, j1, jm, hj⟩ := exists_pow L hne hu
  refine ⟨j, j1, jm.trans (lenL ▸ hr), ?_⟩
  have eL : (L.map (· ^ j)).sum = (U.map (· ^ j)).sum / (x : ℂ) ^ j := by
    have : (L.map (· ^ j)).sum = (((L : Multiset ℂ)).map (· ^ j)).sum := by simp
    have e1 : U.map ((· ^ j) ∘ fun a => a / (x : ℂ)) = U.map fun a => a ^ j * ((x : ℂ) ^ j)⁻¹ :=
      Multiset.map_congr rfl fun a _ => by simp only [Function.comp_apply]; rw [div_pow, div_eq_mul_inv]
    rw [this, hL, Multiset.coe_toList, Multiset.map_map, e1, Multiset.sum_map_mul_right, div_eq_mul_inv]
  have xj : 0 < x ^ j := pow_pos x0 j
  have nU : x ^ j * (1 / (2 : ℝ) ^ (r + 1)) ≤ ‖(U.map (· ^ j)).sum‖ := by
    rw [eL, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg x0.le, le_div_iff₀ xj] at hj
    have l : 1 / (2 : ℝ) ^ (r + 1) ≤ 1 / (2 : ℝ) ^ (L.length + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    nlinarith
  have nW := sum_pow_bd W j fun a ha => by
    obtain ⟨m, n⟩ := Multiset.mem_filter.1 ha
    exact (h a m).resolve_left n
  have ts : (t.map (· ^ j)).sum = (U.map (· ^ j)).sum + (W.map (· ^ j)).sum := by
    conv_lhs => rw [tUW, Multiset.map_add, Multiset.sum_add]
  have z : q ^ (δ - δ') = x / y := Real.rpow_sub q0 _ _
  have z1 : 1 < x / y := by
    rw [← z]; exact Real.one_lt_rpow q1 (by linarith)
  have cW : (W.card : ℝ) ≤ t.card := by exact_mod_cast Multiset.card_le_card (Multiset.filter_le _ _)
  have b1 : (W.card : ℝ) * 2 ^ (r + 2) ≤ (x / y) ^ j := by
    have : (W.card : ℝ) * 2 ^ (r + 2) ≤ t.card * 2 ^ (r + 2) := mul_le_mul_of_nonneg_right cW (by positivity)
    have l := le_self_pow₀ z1.le (show j ≠ 0 by omega)
    rw [← z] at l ⊢
    linarith
  have yj : 0 < y ^ j := pow_pos y0 j
  have b2 : (W.card : ℝ) * y ^ j * 2 ^ (r + 2) ≤ x ^ j := by
    rw [div_pow, le_div_iff₀ yj] at b1
    linarith
  have p2 : (0 : ℝ) < 2 ^ (r + 2) := by positivity
  have b3 : (W.card : ℝ) * y ^ j ≤ x ^ j * (1 / 2 ^ (r + 2)) := by
    rw [mul_one_div, le_div_iff₀ p2]; exact b2
  have e2 : x ^ j * (1 / (2 : ℝ) ^ (r + 1)) = 2 * (x ^ j * (1 / 2 ^ (r + 2))) := by
    rw [pow_succ (2 : ℝ) (r + 1)]; field_simp
  have tri := norm_sub_norm_le (U.map (· ^ j)).sum (-(W.map (· ^ j)).sum)
  rw [norm_neg, sub_neg_eq_add, ← ts] at tri
  linarith
theorem est {q δ s c T : ℝ} {j r : ℕ} (q1 : 1 < q) (j1 : 1 ≤ j) (jr : j ≤ r) (hs : s = 2 * δ + 1 / r) (c0 : 0 < c)
    (hT : c * (q ^ δ) ^ j ≤ T) : q⁻¹ ≤ (r / c ^ 2) * (T ^ 2 * q ^ (-((j : ℝ) * s)) / j) := by
  have q0 : 0 < q := by linarith
  have r0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have j0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have jr' : (j : ℝ) ≤ r := by exact_mod_cast jr
  have P : 0 < q ^ δ := Real.rpow_pos_of_pos q0 _
  have e : ((q ^ δ) ^ j) ^ 2 * q ^ (-((j : ℝ) * s)) = q ^ (-((j : ℝ) / r)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_mul q0.le, ← Real.rpow_add q0, hs]
    congr 1; push_cast; field_simp; ring
  have l : q⁻¹ ≤ q ^ (-((j : ℝ) / r)) := by
    rw [← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le q1.le ?_
    have : (j : ℝ) / r ≤ 1 := (div_le_one r0).2 jr'
    linarith
  have A : 0 < q ^ (-((j : ℝ) * s)) := Real.rpow_pos_of_pos q0 _
  have sq : (c * (q ^ δ) ^ j) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hT 2
  have l2 : c ^ 2 * q⁻¹ ≤ T ^ 2 * q ^ (-((j : ℝ) * s)) := by
    calc c ^ 2 * q⁻¹ ≤ c ^ 2 * (((q ^ δ) ^ j) ^ 2 * q ^ (-((j : ℝ) * s))) := by
          rw [e]; exact mul_le_mul_of_nonneg_left l (by positivity)
      _ = (c * (q ^ δ) ^ j) ^ 2 * q ^ (-((j : ℝ) * s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right sq A.le
  have qi : 0 < q⁻¹ := inv_pos.2 q0
  have rj : 1 ≤ (r : ℝ) / j := (one_le_div j0).2 jr'
  calc q⁻¹ ≤ (r / j) * q⁻¹ := le_mul_of_one_le_left qi.le rj
    _ = (r / c ^ 2) * (c ^ 2 * q⁻¹ / j) := by field_simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_right l2 j0.le
end CyclicBaseChange.PowerSumLowerBound
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (sa sa_spec)
namespace PowerSumLowerBound
theorem below (M : Multiset ℝ) (δ : ℝ) : ∃ δ' < δ, ∀ a ∈ M, a < δ → a ≤ δ' := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨δ - 1, by linarith, by simp⟩
  | cons b s ih =>
    obtain ⟨d, dl, h⟩ := ih
    by_cases hb : b < δ
    · refine ⟨max d b, max_lt dl hb, fun a ha h' => ?_⟩
      rcases Multiset.mem_cons.1 ha with rfl | m
      · exact le_max_right _ _
      · exact (h a m h').trans (le_max_left _ _)
    · refine ⟨d, dl, fun a ha h' => ?_⟩
      rcases Multiset.mem_cons.1 ha with rfl | m
      · exact absurd h' hb
      · exact h a m h'
end PowerSumLowerBound
open PowerSumLowerBound in
theorem ramanujanBoundAE_of_inputs (I : AutomorphicTensorProduct.In) (d : ExponentBelowHalfExists) (e : ExE) : BoundTowardsRamanujanAE := by
  intro k _ c hc π u r2
  have hG := I.glob
  have uX : AutomorphicTensorProduct.Unit ({π} : Isob k) := by simpa [AutomorphicTensorProduct.Unit] using u
  obtain ⟨δ, d0, -, hδ⟩ := d k c hc {π} uX (by simp)
  have f1 : {v : AutomorphicTensorProduct.Pl k | ¬ (π.f.loc v).Sph}.Finite := BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π.f
  let B := f1.toFinset
  let S0 : Finset (AutomorphicTensorProduct.Pl k) := B ∪ B.image c
  have a1 : ∀ v ∉ S0, (π.f.loc v).Sph ∧ (π.f.loc (c v)).Sph := fun v hv => by
    simp only [S0, Finset.mem_union, not_or] at hv
    obtain ⟨h3, h4⟩ := hv
    refine ⟨?_, ?_⟩
    · by_contra c'; exact h3 (f1.mem_toFinset.2 c')
    · by_contra c'; exact h4 (Finset.mem_image.2 ⟨c v, f1.mem_toFinset.2 c', hc.1 v⟩)
  have gc : ∀ v ∉ S0, SphericalAtConjugatePair c {π} v := fun v hv =>
    ⟨fun ρ m => by rw [Multiset.mem_singleton.1 m]; exact (a1 v hv).1,
      fun ρ m => by rw [Multiset.mem_singleton.1 m]; exact (a1 v hv).2⟩
  have top : ∀ v ∉ S0, (∀ α ∈ sat (π.f.loc v), ‖α‖ ≤ SymplecticTransfer.qv v ^ δ) ∧ ∃ α ∈ sat (π.f.loc v), ‖α‖ = SymplecticTransfer.qv v ^ δ := fun v hv => by
    simpa [CMBaseChange.Top, satI] using hδ v (gc v hv)
  have st : ∀ v ∉ S0, (sat (π.f.loc v)).map (starRingEnd ℂ) = (sat (π.f.loc v)).map (·⁻¹) := fun v hv =>
    ((I.exp k _ π.f v π.2 u).1 (a1 v hv).1).2
  have sp : ∀ v ∉ S0, HeckeM (π.f.loc v) (sa hG π v) ∧ sat (π.f.loc v) = ms (sa hG π v) := fun v hv =>
    sa_spec hG π v (a1 v hv).1
  set r := π.rk / 2 with hr
  have r1 : 1 ≤ r := by omega
  have rR : (1 : ℝ) ≤ r := by exact_mod_cast r1
  by_cases hB : δ ≤ 1 / 2 - 1 / (2 * (r : ℝ))
  · refine Filter.eventually_cofinite.2 (S0.finite_toSet.subset fun v hv => ?_)
    by_contra c'
    refine hv fun α hα => ?_
    have hα' : α ∈ sat (π.f.loc v) := by simpa [satI] using hα
    exact ((top v c').1 α hα').trans (Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ v).le hB)
  · exfalso
    push Not at hB
    have hB0 : 0 ≤ 1 / 2 - 1 / (2 * (r : ℝ)) := by
      have : 1 / (2 * (r : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have dpos : 0 < δ := by linarith
    have hv0 : ∃ v, v ∉ S0 := by
      by_contra hv
      have : IsEmpty {v // v ∉ S0} := ⟨fun x => hv ⟨x.1, x.2⟩⟩
      exact CMBaseChange.not_summable_q I k S0 summable_empty
    obtain ⟨v₀, hv₀⟩ := hv0
    obtain ⟨δ', dd, hd'⟩ := below (lg {π} v₀) δ
    have two : ∀ v ∉ S0, ∀ α ∈ sat (π.f.loc v), ‖α‖ = SymplecticTransfer.qv v ^ δ ∨ ‖α‖ ≤ SymplecticTransfer.qv v ^ δ' := fun v hv α hα => by
      have q1 := SymplecticTransfer.one_lt_residueCard₇ v
      have q0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith
      have a0 : 0 < ‖α‖ := by
        rw [(sp v hv).2] at hα
        obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hα
        exact norm_pos_iff.2 (RankinSelbergTheory.hecke_ne (sp v hv).1 i)
      have ea : SymplecticTransfer.qv v ^ Real.logb (SymplecticTransfer.qv v) ‖α‖ = ‖α‖ := Real.rpow_logb q0 q1.ne' a0
      have m : Real.logb (SymplecticTransfer.qv v) ‖α‖ ∈ lg {π} v₀ := by
        rw [e k c hc {π} uX v₀ v (gc v₀ hv₀) (gc v hv)]
        exact Multiset.mem_map_of_mem _ (by simpa [satI] using hα)
      by_cases h : Real.logb (SymplecticTransfer.qv v) ‖α‖ < δ
      · right
        rw [← ea]
        exact Real.rpow_le_rpow_of_exponent_le q1.le (hd' _ m h)
      · left
        refine le_antisymm ((top v hv).1 α hα) ?_
        rw [← ea]
        exact Real.rpow_le_rpow_of_exponent_le q1.le (not_lt.1 h)
    set K : ℝ := (π.rk : ℝ) * 2 ^ (r + 2) with hK
    have ev : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, K ≤ SymplecticTransfer.qv v ^ (δ - δ') :=
      ((tendsto_rpow_atTop (by linarith : 0 < δ - δ')).comp SymplecticTransfer.tendsto_residueCard_cofinite_atTop).eventually_ge_atTop K
    have f2 := Filter.eventually_cofinite.1 ev
    let S : Finset (AutomorphicTensorProduct.Pl k) := S0 ∪ f2.toFinset
    have s0 : ∀ v ∉ S, v ∉ S0 := fun v hv m => hv (Finset.mem_union_left _ m)
    have s1 : ∀ v ∉ S, K ≤ SymplecticTransfer.qv v ^ (δ - δ') := fun v hv => by
      by_contra c'
      exact hv (Finset.mem_union_right _ (f2.mem_toFinset.2 c'))
    set s : ℝ := 2 * δ + 1 / r with hs
    have hs1 : 1 < s := by
      have : 1 / (2 * (r : ℝ)) * 2 = 1 / r := by field_simp
      rw [hs]; linarith
    have sS : RankinSelbergTheory.Sat π.f S (sa hG π) := fun v hv => (sp v (s0 v hv)).1
    have J := (I.js k π.rk π.f S _ π.2 u sS).2 s hs1
    have col : ∀ n : ℕ, Summable fun v : {v // v ∉ S} =>
        ‖∑ i, sa hG π v.1 i ^ (n + 1)‖ ^ 2 * SymplecticTransfer.qv v.1 ^ (-((n + 1 : ℝ) * s)) / (n + 1) := fun n =>
      J.comp_injective (i := fun v : {v // v ∉ S} => ((v, n) : {v // v ∉ S} × ℕ)) (fun a b e => (Prod.mk.inj e).1)
    have SF := (summable_sum (s := Finset.range r) fun n _ => col n).mul_left ((r : ℝ) / (1 / (2 : ℝ) ^ (r + 2)) ^ 2)
    apply CMBaseChange.not_summable_q I k S
    refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) SF
    · have := SymplecticTransfer.one_lt_residueCard₇ v.1; positivity
    · have q1 := SymplecticTransfer.one_lt_residueCard₇ v.1
      have hv := s0 v.1 v.2
      have hc2 : (sat (π.f.loc v.1)).card = π.rk := by rw [(sp _ hv).2]; simp [ms]
      have cl := card_le _ (st _ hv) (Real.one_lt_rpow q1 dpos)
      obtain ⟨j, j1, jr, hj⟩ := tr_big (sat (π.f.loc v.1)) (r := r) q1 dd (two _ hv) (top _ hv).2 (by omega)
        (by rw [hc2]; exact s1 _ v.2)
      have tr : (((sat (π.f.loc v.1)).map (· ^ j)).sum) = ∑ i, sa hG π v.1 i ^ j := by
        rw [(sp _ hv).2]; simp [ms, Finset.sum, Function.comp_def]
      rw [tr] at hj
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      have E := est q1 j1 jr hs (by positivity) hj
      refine E.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have nn : ∀ m ∈ Finset.range r, 0 ≤ ‖∑ i, sa hG π v.1 i ^ (m + 1)‖ ^ 2 * SymplecticTransfer.qv v.1 ^ (-((m + 1 : ℝ) * s)) / (m + 1) :=
        fun m _ => by positivity
      have := Finset.single_le_sum nn (Finset.mem_range.2 (show n < r by omega))
      simpa using this
end CyclicBaseChange
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (sa sa_spec)
namespace EvenRankFormsCMField
open PowerSumLowerBound
theorem newton_bound_or_lt_card_top_modulus (I : AutomorphicTensorProduct.In) (d : ExponentBelowHalfExists) (e : ExE) (k : Fld) [NumberField k] (c : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k) (hc : HasTensorProductsForInvolution c) (π : CF k)
    (u : π.f.Unitary) (r : ℕ) (r1 : 1 ≤ r) : ExponentBoundAE {π} (1 / 2 - 1 / (2 * (r : ℝ))) ∨
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ v in cofinite, r < ((satI {π} v).filter fun a => ‖a‖ = SymplecticTransfer.qv v ^ δ).card := by
  have hG := I.glob
  have uX : AutomorphicTensorProduct.Unit ({π} : Isob k) := by simpa [AutomorphicTensorProduct.Unit] using u
  obtain ⟨δ, d0, -, hδ⟩ := d k c hc {π} uX (by simp)
  have f1 : {v : AutomorphicTensorProduct.Pl k | ¬ (π.f.loc v).Sph}.Finite := BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π.f
  let B := f1.toFinset
  let S0 : Finset (AutomorphicTensorProduct.Pl k) := B ∪ B.image c
  have a1 : ∀ v ∉ S0, (π.f.loc v).Sph ∧ (π.f.loc (c v)).Sph := fun v hv => by
    simp only [S0, Finset.mem_union, not_or] at hv
    obtain ⟨h3, h4⟩ := hv
    refine ⟨?_, ?_⟩
    · by_contra c'; exact h3 (f1.mem_toFinset.2 c')
    · by_contra c'; exact h4 (Finset.mem_image.2 ⟨c v, f1.mem_toFinset.2 c', hc.1 v⟩)
  have gc : ∀ v ∉ S0, SphericalAtConjugatePair c {π} v := fun v hv =>
    ⟨fun ρ m => by rw [Multiset.mem_singleton.1 m]; exact (a1 v hv).1,
      fun ρ m => by rw [Multiset.mem_singleton.1 m]; exact (a1 v hv).2⟩
  have top : ∀ v ∉ S0, (∀ α ∈ sat (π.f.loc v), ‖α‖ ≤ SymplecticTransfer.qv v ^ δ) ∧ ∃ α ∈ sat (π.f.loc v), ‖α‖ = SymplecticTransfer.qv v ^ δ := fun v hv => by
    simpa [CMBaseChange.Top, satI] using hδ v (gc v hv)
  have st : ∀ v ∉ S0, (sat (π.f.loc v)).map (starRingEnd ℂ) = (sat (π.f.loc v)).map (·⁻¹) := fun v hv =>
    ((I.exp k _ π.f v π.2 u).1 (a1 v hv).1).2
  have sp : ∀ v ∉ S0, HeckeM (π.f.loc v) (sa hG π v) ∧ sat (π.f.loc v) = ms (sa hG π v) := fun v hv =>
    sa_spec hG π v (a1 v hv).1
  have rR : (1 : ℝ) ≤ r := by exact_mod_cast r1
  by_cases hB : δ ≤ 1 / 2 - 1 / (2 * (r : ℝ))
  · left
    refine Filter.eventually_cofinite.2 (S0.finite_toSet.subset fun v hv => ?_)
    by_contra c'
    refine hv fun α hα => ?_
    have hα' : α ∈ sat (π.f.loc v) := by simpa [satI] using hα
    exact ((top v c').1 α hα').trans (Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ v).le hB)
  · push Not at hB
    have hB0 : 0 ≤ 1 / 2 - 1 / (2 * (r : ℝ)) := by
      have : 1 / (2 * (r : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have dpos : 0 < δ := by linarith
    have hv0 : ∃ v, v ∉ S0 := by
      by_contra hv
      have : IsEmpty {v // v ∉ S0} := ⟨fun x => hv ⟨x.1, x.2⟩⟩
      exact CMBaseChange.not_summable_q I k S0 summable_empty
    obtain ⟨v₀, hv₀⟩ := hv0
    have cnt : ∀ v ∉ S0, ((sat (π.f.loc v)).filter fun a => ‖a‖ = SymplecticTransfer.qv v ^ δ).card = (lg {π} v₀).count δ := fun v hv => by
      have q1 := SymplecticTransfer.one_lt_residueCard₇ v
      have q0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith
      rw [e k c hc {π} uX v₀ v (gc v₀ hv₀) (gc v hv)]
      have : lg {π} v = (sat (π.f.loc v)).map fun α => Real.logb (SymplecticTransfer.qv v) ‖α‖ := by simp [lg, satI]
      rw [this, Multiset.count_map]
      congr 1
      refine Multiset.filter_congr fun a ha => ?_
      have a0 : 0 < ‖a‖ := by
        rw [(sp v hv).2] at ha
        obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
        exact norm_pos_iff.2 (RankinSelbergTheory.hecke_ne (sp v hv).1 i)
      constructor
      · intro g
        rw [g, Real.logb_rpow q0 q1.ne']
      · intro g
        rw [g, Real.rpow_logb q0 q1.ne' a0]
    by_cases hC : (lg {π} v₀).count δ ≤ r
    swap
    · right
      refine ⟨δ, dpos, Filter.eventually_cofinite.2 (S0.finite_toSet.subset fun v hv => ?_)⟩
      by_contra c'
      refine hv ?_
      have := cnt v c'
      have e2 : satI {π} v = sat (π.f.loc v) := by simp [satI]
      rw [e2, this]
      omega
    exfalso
    obtain ⟨δ', dd, hd'⟩ := below (lg {π} v₀) δ
    have two : ∀ v ∉ S0, ∀ α ∈ sat (π.f.loc v), ‖α‖ = SymplecticTransfer.qv v ^ δ ∨ ‖α‖ ≤ SymplecticTransfer.qv v ^ δ' := fun v hv α hα => by
      have q1 := SymplecticTransfer.one_lt_residueCard₇ v
      have q0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith
      have a0 : 0 < ‖α‖ := by
        rw [(sp v hv).2] at hα
        obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hα
        exact norm_pos_iff.2 (RankinSelbergTheory.hecke_ne (sp v hv).1 i)
      have ea : SymplecticTransfer.qv v ^ Real.logb (SymplecticTransfer.qv v) ‖α‖ = ‖α‖ := Real.rpow_logb q0 q1.ne' a0
      have m : Real.logb (SymplecticTransfer.qv v) ‖α‖ ∈ lg {π} v₀ := by
        rw [e k c hc {π} uX v₀ v (gc v₀ hv₀) (gc v hv)]
        exact Multiset.mem_map_of_mem _ (by simpa [satI] using hα)
      by_cases h : Real.logb (SymplecticTransfer.qv v) ‖α‖ < δ
      · right
        rw [← ea]
        exact Real.rpow_le_rpow_of_exponent_le q1.le (hd' _ m h)
      · left
        refine le_antisymm ((top v hv).1 α hα) ?_
        rw [← ea]
        exact Real.rpow_le_rpow_of_exponent_le q1.le (not_lt.1 h)
    set K : ℝ := (π.rk : ℝ) * 2 ^ (r + 2) with hK
    have ev : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, K ≤ SymplecticTransfer.qv v ^ (δ - δ') :=
      ((tendsto_rpow_atTop (by linarith : 0 < δ - δ')).comp SymplecticTransfer.tendsto_residueCard_cofinite_atTop).eventually_ge_atTop K
    have f2 := Filter.eventually_cofinite.1 ev
    let S : Finset (AutomorphicTensorProduct.Pl k) := S0 ∪ f2.toFinset
    have s0 : ∀ v ∉ S, v ∉ S0 := fun v hv m => hv (Finset.mem_union_left _ m)
    have s1 : ∀ v ∉ S, K ≤ SymplecticTransfer.qv v ^ (δ - δ') := fun v hv => by
      by_contra c'
      exact hv (Finset.mem_union_right _ (f2.mem_toFinset.2 c'))
    set s : ℝ := 2 * δ + 1 / r with hs
    have hs1 : 1 < s := by
      have : 1 / (2 * (r : ℝ)) * 2 = 1 / r := by field_simp
      rw [hs]; linarith
    have sS : RankinSelbergTheory.Sat π.f S (sa hG π) := fun v hv => (sp v (s0 v hv)).1
    have J := (I.js k π.rk π.f S _ π.2 u sS).2 s hs1
    have col : ∀ n : ℕ, Summable fun v : {v // v ∉ S} =>
        ‖∑ i, sa hG π v.1 i ^ (n + 1)‖ ^ 2 * SymplecticTransfer.qv v.1 ^ (-((n + 1 : ℝ) * s)) / (n + 1) := fun n =>
      J.comp_injective (i := fun v : {v // v ∉ S} => ((v, n) : {v // v ∉ S} × ℕ)) (fun a b e => (Prod.mk.inj e).1)
    have SF := (summable_sum (s := Finset.range r) fun n _ => col n).mul_left ((r : ℝ) / (1 / (2 : ℝ) ^ (r + 2)) ^ 2)
    apply CMBaseChange.not_summable_q I k S
    refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) SF
    · have := SymplecticTransfer.one_lt_residueCard₇ v.1; positivity
    · have q1 := SymplecticTransfer.one_lt_residueCard₇ v.1
      have hv := s0 v.1 v.2
      have hc2 : (sat (π.f.loc v.1)).card = π.rk := by rw [(sp _ hv).2]; simp [ms]
      obtain ⟨j, j1, jr, hj⟩ := tr_big (sat (π.f.loc v.1)) (r := r) q1 dd (two _ hv) (top _ hv).2 (by rw [cnt _ hv]; exact hC)
        (by rw [hc2]; exact s1 _ v.2)
      have tr : (((sat (π.f.loc v.1)).map (· ^ j)).sum) = ∑ i, sa hG π v.1 i ^ j := by
        rw [(sp _ hv).2]; simp [ms, Finset.sum, Function.comp_def]
      rw [tr] at hj
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      have E := est q1 j1 jr hs (by positivity) hj
      refine E.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have nn : ∀ m ∈ Finset.range r, 0 ≤ ‖∑ i, sa hG π v.1 i ^ (m + 1)‖ ^ 2 * SymplecticTransfer.qv v.1 ^ (-((m + 1 : ℝ) * s)) / (m + 1) :=
        fun m _ => by positivity
      have := Finset.single_le_sum nn (Finset.mem_range.2 (show n < r by omega))
      simpa using this
end EvenRankFormsCMField
end CyclicBaseChange
end
end
