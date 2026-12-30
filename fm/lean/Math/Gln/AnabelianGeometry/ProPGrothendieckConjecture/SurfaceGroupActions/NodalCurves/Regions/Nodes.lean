import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ConstantReduction

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Classical
section
variable {k : Type} [Field k]
abbrev polyToRatFunc : k[X] →+* RatFunc k := algebraMap k[X] (RatFunc k)
theorem mul_polyToRatFunc_denom (u : RatFunc k) : u * polyToRatFunc u.denom = polyToRatFunc u.num :=
  ((div_eq_iff (RatFunc.algebraMap_ne_zero u.denom_ne_zero)).1 u.num_div_denom).symm
theorem ratFuncHasValueAt_some_of_mul_eq {u : RatFunc k} {P D : k[X]} {x : k} (e : u * polyToRatFunc D = polyToRatFunc P) (hD : D.eval x ≠ 0) : RatFuncHasValueAt u (some x) (P.eval x / D.eval x) := by
  have D0 : D ≠ 0 := fun e => hD (by simp [e])
  have h1 : u.denom ∣ D := (RatFunc.denom_dvd D0).2 ⟨P, (eq_div_iff (RatFunc.algebraMap_ne_zero D0)).2 e⟩
  have h2 : u.denom.eval x ≠ 0 := fun e => hD (eval_eq_zero_of_dvd_of_eval_eq_zero h1 e)
  refine ⟨h2, ?_⟩
  have h3 : P * u.denom = u.num * D := IsFractionRing.injective k[X] (RatFunc k) (by
    rw [map_mul, map_mul, ← e, ← mul_polyToRatFunc_denom]; ring)
  show _ = u.num.eval x / u.denom.eval x
  rw [div_eq_div_iff hD h2, ← eval_mul, h3, eval_mul]
theorem eq_num_div_denom_of_ratFuncHasValueAt {u : RatFunc k} {x a : k} (h : RatFuncHasValueAt u (some x) a) : a = u.num.eval x / u.denom.eval x := h.2
def vanishesAtInfinity (v : RatFunc k) : Prop := v = 0 ∨ v.intDegree < 0
theorem ratFuncHasValueAt_none_iff {u : RatFunc k} {a : k} : RatFuncHasValueAt u none a ↔ vanishesAtInfinity (u - RatFunc.C a) := by
  simp only [RatFuncHasValueAt, vanishesAtInfinity, sub_eq_zero]
theorem vanishesAtInfinity_add {u v : RatFunc k} (hu : vanishesAtInfinity u) (hv : vanishesAtInfinity v) : vanishesAtInfinity (u + v) := by
  by_cases u0 : u = 0
  · simpa [u0] using hv
  by_cases v0 : v = 0
  · simpa [v0] using hu
  by_cases s0 : u + v = 0
  · exact Or.inl s0
  exact Or.inr ((RatFunc.intDegree_add_le v0 s0).trans_lt (max_lt (hu.resolve_left u0) (hv.resolve_left v0)))
theorem vanishesAtInfinity_mul {u v : RatFunc k} (hu : u.intDegree ≤ 0) (hv : vanishesAtInfinity v) : vanishesAtInfinity (u * v) := by
  by_cases u0 : u = 0
  · exact Or.inl (by simp [u0])
  by_cases v0 : v = 0
  · exact Or.inl (by simp [v0])
  have := hv.resolve_left v0
  exact Or.inr (by rw [RatFunc.intDegree_mul u0 v0]; omega)
theorem ratFuncHasValueAt_C (a : k) (x : Option k) : RatFuncHasValueAt (RatFunc.C a) x a := by
  cases x with
  | none => exact Or.inl rfl
  | some x => simpa using ratFuncHasValueAt_some_of_mul_eq (u := RatFunc.C a) (P := C a) (D := 1) (x := x) (by simp) (by simp)
theorem ratFuncHasValueAt_add {u v : RatFunc k} {x : Option k} {a b : k} (hu : RatFuncHasValueAt u x a) (hv : RatFuncHasValueAt v x b) : RatFuncHasValueAt (u + v) x (a + b) := by
  cases x with
  | none =>
    rw [ratFuncHasValueAt_none_iff] at *
    convert vanishesAtInfinity_add hu hv using 1
    rw [map_add]; ring
  | some x =>
    have := ratFuncHasValueAt_some_of_mul_eq (u := u + v) (P := u.num * v.denom + u.denom * v.num) (D := u.denom * v.denom) (x := x)
      (by simp only [map_add, map_mul, ← mul_polyToRatFunc_denom]; ring) (by rw [eval_mul]; exact mul_ne_zero hu.1 hv.1)
    rwa [eval_add, eval_mul, eval_mul, eval_mul, ← div_add_div _ _ hu.1 hv.1, ← eq_num_div_denom_of_ratFuncHasValueAt hu, ← eq_num_div_denom_of_ratFuncHasValueAt hv] at this
theorem ratFuncHasValueAt_mul {u v : RatFunc k} {x : Option k} {a b : k} (hu : RatFuncHasValueAt u x a) (hv : RatFuncHasValueAt v x b) : RatFuncHasValueAt (u * v) x (a * b) := by
  cases x with
  | none =>
    rw [ratFuncHasValueAt_none_iff] at *
    have h1 : (u - RatFunc.C a).intDegree ≤ 0 := hu.elim (fun e => by simp [e]) le_of_lt
    convert vanishesAtInfinity_add (vanishesAtInfinity_mul h1 hv) (vanishesAtInfinity_add (vanishesAtInfinity_mul (RatFunc.intDegree_C a).le hv) (vanishesAtInfinity_mul (RatFunc.intDegree_C b).le hu)) using 1
    rw [map_mul]; ring
  | some x =>
    have := ratFuncHasValueAt_some_of_mul_eq (u := u * v) (P := u.num * v.num) (D := u.denom * v.denom) (x := x)
      (by simp only [map_mul, ← mul_polyToRatFunc_denom]; ring) (by rw [eval_mul]; exact mul_ne_zero hu.1 hv.1)
    rwa [eval_mul, eval_mul, ← div_mul_div_comm, ← eq_num_div_denom_of_ratFuncHasValueAt hu, ← eq_num_div_denom_of_ratFuncHasValueAt hv] at this
theorem ratFuncHasValueAt_unique {u : RatFunc k} {x : Option k} {a b : k} (hu : RatFuncHasValueAt u x a) (hv : RatFuncHasValueAt u x b) : a = b := by
  cases x with
  | none =>
    rw [ratFuncHasValueAt_none_iff] at *
    have := vanishesAtInfinity_add hv (vanishesAtInfinity_mul (RatFunc.intDegree_C (-1)).le hu)
    have e : u - RatFunc.C b + RatFunc.C (-1) * (u - RatFunc.C a) = RatFunc.C (a - b) := by
      rw [map_sub, map_neg, map_one]; ring
    rw [e] at this
    rcases this with h | h
    · exact sub_eq_zero.1 ((_root_.map_eq_zero _).1 h)
    · rw [RatFunc.intDegree_C] at h; exact absurd h (lt_irrefl _)
  | some x => rw [hu.2, hv.2]
theorem ne_zero_of_ratFuncHasValueAt {u : RatFunc k} {x : Option k} {a : k} (hu : RatFuncHasValueAt u x a) (ha : a ≠ 0) : u ≠ 0 := by
  rintro rfl
  exact ha (ratFuncHasValueAt_unique hu (by simpa using ratFuncHasValueAt_C (0 : k) x))
theorem ratFuncHasValueAt_inv {u : RatFunc k} {x a : k} (hu : RatFuncHasValueAt u (some x) a) (ha : a ≠ 0) : RatFuncHasValueAt u⁻¹ (some x) a⁻¹ := by
  have := ratFuncHasValueAt_some_of_mul_eq (u := u⁻¹) (P := u.denom) (D := u.num) (x := x)
    (by rw [← mul_polyToRatFunc_denom, inv_mul_cancel_left₀ (ne_zero_of_ratFuncHasValueAt hu ha)]) (fun e => ha (by rw [eq_num_div_denom_of_ratFuncHasValueAt hu, e, zero_div]))
  rwa [eq_num_div_denom_of_ratFuncHasValueAt hu, inv_div]
theorem ratFuncHasValueAt_none_zero_of_degree_lt {u : RatFunc k} {P D : k[X]} (e : u * polyToRatFunc D = polyToRatFunc P) (hD : P.degree < D.degree) : RatFuncHasValueAt u none 0 := by
  have D0 : D ≠ 0 := ne_zero_of_degree_gt hD
  rw [ratFuncHasValueAt_none_iff, map_zero, sub_zero]
  by_cases u0 : u = 0
  · exact Or.inl u0
  have P0 : P ≠ 0 := fun h => mul_ne_zero u0 (RatFunc.algebraMap_ne_zero D0) (by rw [e, h, map_zero])
  have h1 := congrArg RatFunc.intDegree e
  rw [RatFunc.intDegree_mul u0 (RatFunc.algebraMap_ne_zero D0), RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial] at h1
  have := natDegree_lt_natDegree P0 hD
  exact Or.inr (by omega)
theorem degree_num_lt_of_vanishesAtInfinity {u : RatFunc k} (h : vanishesAtInfinity u) : u.num.degree < u.denom.degree := by
  rcases h with rfl | h
  · simp
  · refine degree_lt_degree ?_
    unfold RatFunc.intDegree at h
    omega
theorem polynomial_induction_X_sub_C_mul [IsAlgClosed k] (T : k[X] → Prop) (h0 : ∀ d, d ≠ 0 → T (C d)) (h1 : ∀ r D, D ≠ 0 → T D → T ((X - C r) * D)) (D : k[X]) (hD : D ≠ 0) : T D := by
  induction hn : D.natDegree generalizing D with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero hn] at hD ⊢
    exact h0 _ fun e => hD (by rw [e, map_zero])
  | succ n ih =>
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root D (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨E, rfl⟩ := dvd_iff_isRoot.2 hr
    have E0 := right_ne_zero_of_mul hD
    rw [natDegree_mul (X_sub_C_ne_zero r) E0, natDegree_X_sub_C] at hn
    exact h1 r E E0 (ih E E0 (by omega))
end
section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k}
def hasReducedValueOnClass (O : ValuationSubring K) (π : K → k) (c ρ : K) (ξ : Option k) (u : RatFunc K) (b : k) : Prop :=
  (∃ u', G0 O π c ρ u u' ∧ RatFuncHasValueAt u' ξ b) ∧ ∀ x, cl O π c ρ x = ξ → ∃ a, RatFuncHasValueAt u x a ∧ a ∈ O ∧ π a = b
abbrev scaledRatFuncCoord (c ρ : K) : RatFunc K := (RatFunc.X - RatFunc.C c) / RatFunc.C ρ
variable (h : IsResidueMap₂ O π) {c ρ : K} (hρ : ρ ≠ 0)
include h
theorem inv_mem_and_residue_eq_zero_of_not_mem {z : K} (hz : z ∉ O) : z ≠ 0 ∧ z⁻¹ ∈ O ∧ π z⁻¹ = 0 := by
  have hi := (O.mem_or_inv_mem z).resolve_left hz
  refine ⟨fun e => hz (e ▸ O.zero_mem), hi, ?_⟩
  by_contra p
  exact hz (by simpa using (h.inv hi p).1)
theorem hasReducedValueOnClass_C {ξ : Option k} {a : K} (ha : a ∈ O) : hasReducedValueOnClass O π c ρ ξ (RatFunc.C a) (π a) :=
  ⟨⟨_, h.g0_C ha, ratFuncHasValueAt_C _ _⟩, fun x _ => ⟨a, ratFuncHasValueAt_C a x, ha, rfl⟩⟩
theorem hasReducedValueOnClass_add {ξ : Option k} {u v : RatFunc K} {a b : k} (hu : hasReducedValueOnClass O π c ρ ξ u a) (hv : hasReducedValueOnClass O π c ρ ξ v b) : hasReducedValueOnClass O π c ρ ξ (u + v) (a + b) := by
  obtain ⟨⟨u', h1, h2⟩, h3⟩ := hu
  obtain ⟨⟨v', h4, h5⟩, h6⟩ := hv
  refine ⟨⟨_, h.g0_add h1 h4, ratFuncHasValueAt_add h2 h5⟩, fun x hx => ?_⟩
  obtain ⟨y, p1, p2, rfl⟩ := h3 x hx
  obtain ⟨z, q1, q2, rfl⟩ := h6 x hx
  exact ⟨_, ratFuncHasValueAt_add p1 q1, add_mem p2 q2, h.add _ p2 _ q2⟩
theorem hasReducedValueOnClass_mul {ξ : Option k} {u v : RatFunc K} {a b : k} (hu : hasReducedValueOnClass O π c ρ ξ u a) (hv : hasReducedValueOnClass O π c ρ ξ v b) : hasReducedValueOnClass O π c ρ ξ (u * v) (a * b) := by
  obtain ⟨⟨u', h1, h2⟩, h3⟩ := hu
  obtain ⟨⟨v', h4, h5⟩, h6⟩ := hv
  refine ⟨⟨_, h.g0_mul h1 h4, ratFuncHasValueAt_mul h2 h5⟩, fun x hx => ?_⟩
  obtain ⟨y, p1, p2, rfl⟩ := h3 x hx
  obtain ⟨z, q1, q2, rfl⟩ := h6 x hx
  exact ⟨_, ratFuncHasValueAt_mul p1 q1, mul_mem p2 q2, h.mul _ p2 _ q2⟩
theorem gaussReduction_scaledRatFuncCoord : G0 O π c ρ (scaledRatFuncCoord c ρ) RatFunc.X := by
  have := h.g0_poly (c := c) (ρ := ρ) X
  rwa [map_X, map_X, aeval_X, RatFunc.algebraMap_X] at this
include hρ
theorem hasReducedValueOnClass_inv {ξ : k} {u : RatFunc K} {a : k} (hu : hasReducedValueOnClass O π c ρ (some ξ) u a) (ha : a ≠ 0) : u ≠ 0 ∧ hasReducedValueOnClass O π c ρ (some ξ) u⁻¹ a⁻¹ := by
  obtain ⟨⟨u', h1, h2⟩, h3⟩ := hu
  have h0 := ne_zero_of_ratFuncHasValueAt h2 ha
  refine ⟨fun e => h0 (h.g0_uniq hρ (e ▸ h1) h.g0_zero), ⟨_, h.g0_inv hρ h1 h0, ratFuncHasValueAt_inv h2 ha⟩, fun x hx => ?_⟩
  obtain ⟨y, p1, p2, rfl⟩ := h3 x hx
  cases x with
  | none => simp [cl] at hx
  | some x => exact ⟨_, ratFuncHasValueAt_inv p1 fun e => ha (by rw [e, h.zero]), h.inv p2 ha⟩
omit h in
theorem scaledRatFuncCoord_add_C (r : K) : scaledRatFuncCoord c ρ + RatFunc.C (-((r - c) / ρ)) = RatFunc.C ρ⁻¹ * polyToRatFunc (X - C r) := by
  have h1 : (RatFunc.C ρ : RatFunc K) ≠ 0 := (_root_.map_ne_zero _).2 hρ
  simp only [scaledRatFuncCoord, map_neg, map_div₀, map_sub, map_inv₀, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  field_simp
  ring
theorem hasReducedValueOnClass_t (ξ : k) : hasReducedValueOnClass O π c ρ (some ξ) (scaledRatFuncCoord c ρ) ξ := by
  refine ⟨⟨_, gaussReduction_scaledRatFuncCoord h, by simp [RatFuncHasValueAt]⟩, fun x hx => ?_⟩
  cases x with
  | none => simp [cl] at hx
  | some x =>
    have h1 : (RatFunc.C ρ : RatFunc K) ≠ 0 := (_root_.map_ne_zero _).2 hρ
    refine ⟨(x - c) / ρ, ?_, by simpa [cl] using hx⟩
    have := ratFuncHasValueAt_some_of_mul_eq (u := scaledRatFuncCoord c ρ) (P := (X - C c : K[X])) (D := C ρ) (x := x) (by
      rw [map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X, div_mul_cancel₀ _ h1]) (by simpa using hρ)
    rwa [Polynomial.eval_sub, eval_X, eval_C, eval_C] at this
theorem hasReducedValueOnClass_aeval (ξ : k) (A : O[X]) : ∃ b, hasReducedValueOnClass O π c ρ (some ξ) (aeval (scaledRatFuncCoord c ρ) (A.map (algebraMap O K))) b := by
  induction A using Polynomial.induction_on with
  | C a => exact ⟨_, by rw [map_C, aeval_C]; exact hasReducedValueOnClass_C h a.2⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨_, by rw [Polynomial.map_add, map_add]; exact hasReducedValueOnClass_add h ha hb⟩
  | monomial n a hn =>
    obtain ⟨b, hb⟩ := hn
    exact ⟨_, by rw [pow_succ, ← mul_assoc, Polynomial.map_mul, map_mul, map_X, aeval_X]; exact hasReducedValueOnClass_mul h hb (hasReducedValueOnClass_t h hρ ξ)⟩
theorem hasReducedValueOnClass_poly (ξ : k) (P : K[X]) {u' : RatFunc k} (hu : G0 O π c ρ (polyToRatFunc P) u') : ∃ b, hasReducedValueOnClass O π c ρ (some ξ) (polyToRatFunc P) b := by
  by_cases P0 : P = 0
  · exact ⟨_, by simpa [P0] using hasReducedValueOnClass_C h (c := c) (ρ := ρ) (ξ := some ξ) O.zero_mem⟩
  have P1 : polyToRatFunc P ≠ 0 := RatFunc.algebraMap_ne_zero P0
  obtain ⟨B, hB⟩ := IsResidueMap₂.aeval_t_surj c hρ P
  obtain ⟨a, ha, A, h0, e⟩ := h.scale_poly B fun e => P1 (by rw [← hB, e, map_zero])
  obtain ⟨b, hb⟩ := hasReducedValueOnClass_aeval h (c := c) hρ ξ A
  have h1 := h.g0_poly (c := c) (ρ := ρ) A
  rw [e, map_mul, aeval_C, hB, RatFunc.algebraMap_eq_C] at h1 hb
  have h2 := h.g0_mul hu (h.g0_inv hρ h1 (RatFunc.algebraMap_ne_zero h0))
  rw [mul_inv_rev, mul_inv_cancel_left₀ P1, ← map_inv₀] at h2
  have h3 := hasReducedValueOnClass_mul h (hasReducedValueOnClass_C h (h.g0_C_mem hρ h2)) hb
  rw [map_inv₀, inv_mul_cancel_left₀ ((_root_.map_ne_zero _).2 ha)] at h3
  exact ⟨_, h3⟩
theorem hasReducedValueOnClass_fac {ξ : k} {r : K} (hr : cl O π c ρ (some r) ≠ some ξ) : ∃ e b, b ≠ 0 ∧ hasReducedValueOnClass O π c ρ (some ξ) (RatFunc.C e * polyToRatFunc (X - C r)) b := by
  by_cases hs : (r - c) / ρ ∈ O
  · have := hasReducedValueOnClass_add h (hasReducedValueOnClass_t h (c := c) hρ ξ) (hasReducedValueOnClass_C h (neg_mem hs))
    rw [scaledRatFuncCoord_add_C hρ, h.neg hs] at this
    exact ⟨_, _, fun e => hr (by simp [cl, hs, add_neg_eq_zero.1 e]), this⟩
  · obtain ⟨s0, s1, s2⟩ := inv_mem_and_residue_eq_zero_of_not_mem h hs
    have := hasReducedValueOnClass_add h (hasReducedValueOnClass_mul h (hasReducedValueOnClass_C h s1) (hasReducedValueOnClass_t h (c := c) hρ ξ)) (hasReducedValueOnClass_C h (neg_mem O.one_mem))
    refine ⟨((r - c) / ρ)⁻¹ * ρ⁻¹, _, ?_, by rwa [map_mul, mul_assoc, ← scaledRatFuncCoord_add_C (c := c) hρ, mul_add, ← map_mul, mul_neg, inv_mul_cancel₀ s0]⟩
    simp [-inv_div, s2, h.neg O.one_mem, h.one]
theorem hasReducedValueOnClass_some [IsAlgClosed K] (ξ : k) (D : K[X]) (hD : D ≠ 0) : (∀ x, cl O π c ρ (some x) = some ξ → D.eval x ≠ 0) →
    ∀ u u' P, u * polyToRatFunc D = polyToRatFunc P → G0 O π c ρ u u' → ∃ b, hasReducedValueOnClass O π c ρ (some ξ) u b := by
  refine polynomial_induction_X_sub_C_mul (fun D => (∀ x, cl O π c ρ (some x) = some ξ → D.eval x ≠ 0) →
    ∀ u u' P, u * polyToRatFunc D = polyToRatFunc P → G0 O π c ρ u u' → ∃ b, hasReducedValueOnClass O π c ρ (some ξ) u b) ?_ ?_ D hD
  · intro d hd _ u u' P e hu
    obtain rfl : u = polyToRatFunc (P * C d⁻¹) := by
      rw [map_mul, ← e, mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ hd, map_one, map_one, mul_one]
    exact hasReducedValueOnClass_poly h hρ ξ _ hu
  · intro r D _ ih hx u u' P e hu
    obtain ⟨a, b, b0, hw⟩ := hasReducedValueOnClass_fac h hρ (r := r) fun e => hx r e (by simp)
    obtain ⟨w0, hi⟩ := hasReducedValueOnClass_inv h hρ hw b0
    obtain ⟨w', hw', -⟩ := hw.1
    obtain ⟨b1, h1⟩ := ih (fun x e e' => hx x e (by simp [e'])) _ _ (C a * P)
      (by rw [map_mul, ← e, map_mul, RatFunc.algebraMap_C]; ring) (h.g0_mul hu hw')
    have := hasReducedValueOnClass_mul h h1 hi
    rw [mul_inv_cancel_right₀ w0] at this
    exact ⟨_, this⟩
theorem hasReducedValueOnClass_shift {v : RatFunc K} {a : K} {u' : RatFunc k} (hv : ∀ e v', G0 O π c ρ (RatFunc.C e * v) v' → hasReducedValueOnClass O π c ρ none (RatFunc.C e * v) 0)
    (hu : G0 O π c ρ (RatFunc.C a + v) u') : ∃ b, hasReducedValueOnClass O π c ρ none (RatFunc.C a + v) b := by
  by_cases ha : a ∈ O
  · have := hv 1 _ (by simpa using h.g0_sub hu (h.g0_C ha))
    rw [map_one, one_mul] at this
    exact ⟨_, hasReducedValueOnClass_add h (hasReducedValueOnClass_C h ha) this⟩
  · obtain ⟨s0, s1, s2⟩ := inv_mem_and_residue_eq_zero_of_not_mem h ha
    have h1 := h.g0_add (h.g0_mul (h.g0_C s1) hu) (h.g0_C (neg_mem O.one_mem))
    rw [s2, map_zero, zero_mul, zero_add, mul_add, ← map_mul, inv_mul_cancel₀ s0, map_neg, add_neg_cancel_comm] at h1
    obtain ⟨w, h2, h3⟩ := (hv _ _ h1).1
    rw [h.g0_uniq hρ h2 h1] at h3
    simpa [h.neg O.one_mem, h.one] using ratFuncHasValueAt_unique h3 (ratFuncHasValueAt_C _ _)
theorem hasReducedValueOnClass_pole {r : K} (hs : (r - c) / ρ ∈ O) : (∃ w', G0 O π c ρ (RatFunc.C ρ⁻¹ * polyToRatFunc (X - C r)) w') ∧
    hasReducedValueOnClass O π c ρ none (RatFunc.C ρ⁻¹ * polyToRatFunc (X - C r))⁻¹ 0 := by
  have h1 := h.g0_add (gaussReduction_scaledRatFuncCoord h (c := c) (ρ := ρ)) (h.g0_C (neg_mem hs))
  rw [scaledRatFuncCoord_add_C hρ, h.neg hs, map_neg, ← sub_eq_add_neg, ← RatFunc.algebraMap_C (π _), ← RatFunc.algebraMap_X (K := k), ← map_sub] at h1
  have h2 : polyToRatFunc (X - C (π ((r - c) / ρ))) ≠ 0 := RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero _)
  have e : (RatFunc.C ρ⁻¹ * polyToRatFunc (X - C r))⁻¹ * polyToRatFunc (X - C r) = polyToRatFunc (C ρ) := by
    rw [mul_inv, inv_mul_cancel_right₀ (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero _)), map_inv₀, inv_inv, RatFunc.algebraMap_C]
  refine ⟨⟨_, h1⟩, ⟨_, h.g0_inv hρ h1 h2, ratFuncHasValueAt_none_zero_of_degree_lt (P := 1) (by rw [inv_mul_cancel₀ h2, map_one]) (by simp)⟩, fun x hx => ?_⟩
  cases x with
  | none => exact ⟨0, ratFuncHasValueAt_none_zero_of_degree_lt e (by simp [degree_C hρ]), O.zero_mem, h.zero⟩
  | some x =>
    have h3 : (x - r) / ρ ∉ O := fun m => by
      have := add_mem m hs
      rw [← add_div, sub_add_sub_cancel] at this
      simp [cl, this] at hx
    obtain ⟨s0, s1⟩ := inv_mem_and_residue_eq_zero_of_not_mem h h3
    exact ⟨_, by simpa using ratFuncHasValueAt_some_of_mul_eq (x := x) e (by simpa [hρ] using s0), s1⟩
theorem hasReducedValueOnClass_none [IsAlgClosed K] (D : K[X]) (hD : D ≠ 0) : (∀ x, cl O π c ρ (some x) = none → D.eval x ≠ 0) →
    ∀ u u' P, u * polyToRatFunc D = polyToRatFunc P → P.degree < D.degree → G0 O π c ρ u u' → hasReducedValueOnClass O π c ρ none u 0 := by
  refine polynomial_induction_X_sub_C_mul (fun D => (∀ x, cl O π c ρ (some x) = none → D.eval x ≠ 0) →
    ∀ u u' P, u * polyToRatFunc D = polyToRatFunc P → P.degree < D.degree → G0 O π c ρ u u' → hasReducedValueOnClass O π c ρ none u 0) ?_ ?_ D hD
  · intro d hd _ u u' P e hP hu
    rw [degree_C hd, Nat.WithBot.lt_zero_iff, degree_eq_bot] at hP
    rw [hP, map_zero, mul_eq_zero] at e
    rw [e.resolve_right (RatFunc.algebraMap_ne_zero (C_ne_zero.2 hd))]
    simpa [h.zero] using hasReducedValueOnClass_C h (c := c) (ρ := ρ) (ξ := none) O.zero_mem
  · intro r D D0 ih hx u u' P e hP hu
    have hs : (r - c) / ρ ∈ O := by
      by_contra hs
      exact hx r (by simp [cl, hs]) (by simp)
    obtain ⟨⟨w', hw⟩, hi⟩ := hasReducedValueOnClass_pole h hρ hs
    have w0 : RatFunc.C ρ⁻¹ * polyToRatFunc (X - C r) ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).2 (inv_ne_zero hρ)) (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero _))
    obtain ⟨a, ha⟩ : ∃ a, (P - C a * D).degree < D.degree := by
      refine ⟨P.coeff D.natDegree / D.leadingCoeff, ?_⟩
      rw [degree_mul, degree_X_sub_C, degree_eq_natDegree D0] at hP
      rw [degree_eq_natDegree D0, degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, coeff_C_mul]
      rcases hm.eq_or_lt with rfl | hm
      · rw [coeff_natDegree, div_mul_cancel₀ _ (leadingCoeff_ne_zero.2 D0), sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt hm, mul_zero, sub_zero]
        refine coeff_eq_zero_of_degree_lt (hP.trans_le ?_)
        exact_mod_cast (by omega : 1 + D.natDegree ≤ m)
    obtain ⟨b, hb⟩ := hasReducedValueOnClass_shift h hρ (a := ρ⁻¹ * a) (v := u * (RatFunc.C ρ⁻¹ * polyToRatFunc (X - C r)) - RatFunc.C (ρ⁻¹ * a))
      (fun z v' hv => ih (fun x e e' => hx x e (by simp [e'])) _ _ ((z * ρ⁻¹) • (P - C a * D))
        (by rw [smul_eq_C_mul, map_mul polyToRatFunc, map_sub polyToRatFunc P, ← e, map_mul polyToRatFunc, map_mul polyToRatFunc, RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_mul, map_mul]; ring)
        ((degree_smul_le _ _).trans_lt ha) hv) (by rw [add_sub_cancel]; exact h.g0_mul hu hw)
    have := hasReducedValueOnClass_mul h hb hi
    rwa [add_sub_cancel, mul_inv_cancel_right₀ w0, mul_zero] at this
end
theorem rg2_holds : ValuesInResidueClass := by
  intro K _ _ _ k _ _ _ O π h c ρ u u' ξ hρ hu hx
  obtain ⟨b, ⟨w, h1, h2⟩, h3⟩ : ∃ b, hasReducedValueOnClass O π c ρ ξ u b := by
    cases ξ with
    | some ξ => exact hasReducedValueOnClass_some h hρ ξ _ u.denom_ne_zero (fun x e => (hx _ e).elim fun _ p => p.1) u u' _ (mul_polyToRatFunc_denom u) hu
    | none =>
      obtain ⟨a, ha⟩ := hx none rfl
      have := hasReducedValueOnClass_shift h hρ (a := a) (v := u - RatFunc.C a) (fun z v' hv => hasReducedValueOnClass_none h hρ _ (RatFunc.denom_ne_zero _)
        (fun x e => (hx _ e).elim fun _ p => by
          have := ratFuncHasValueAt_mul (ratFuncHasValueAt_C z _) (ratFuncHasValueAt_add p (ratFuncHasValueAt_C (-a) _))
          rw [map_neg, ← sub_eq_add_neg] at this
          exact this.1) _ _ _ (mul_polyToRatFunc_denom _) (degree_num_lt_of_vanishesAtInfinity (vanishesAtInfinity_mul (RatFunc.intDegree_C z).le (ratFuncHasValueAt_none_iff.1 ha))) hv) (by rwa [add_sub_cancel])
      rwa [add_sub_cancel] at this
  refine ⟨b, h.g0_uniq hρ h1 hu ▸ h2, fun x a e p => ?_⟩
  obtain ⟨y, p1, p2⟩ := h3 x e
  exact ratFuncHasValueAt_unique p1 p ▸ p2
end ProPGrothendieck.NodalCurveReduction
