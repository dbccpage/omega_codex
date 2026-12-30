import Mathlib
noncomputable section
namespace ArtinAllFields.ComplexKTheory.Bott
open Polynomial Filter Topology
variable {n : Type} [Fintype n] [DecidableEq n] {T : Matrix n n ℂ}

def pen (T : Matrix n n ℂ) (z : Circle) : Matrix n n ℂ := 1 + ((z : ℂ) - 1) • T
def Hyp (T : Matrix n n ℂ) : Prop := ∀ z, IsUnit (pen T z)

theorem norm_eq_iff (μ : ℂ) : ‖μ - 1‖ = ‖μ‖ ↔ μ.re = 1 / 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply]; constructor <;> intro h <;> nlinarith

theorem Hyp.re_ne (h : Hyp T) {μ : ℂ} (r : T.charpoly.IsRoot μ) : μ.re ≠ 1 / 2 := fun e => by
  have h0 : μ ≠ 0 := by rintro rfl; simp at e
  obtain ⟨z, hz⟩ : ∃ z : Circle, (z : ℂ) = (μ - 1) / μ := ⟨⟨_, mem_sphere_zero_iff_norm.2 (show ‖(μ - 1) / μ‖ = 1 by simp [(norm_eq_iff μ).2 e, h0])⟩, rfl⟩
  refine spectrum.mem_iff.1 (Matrix.mem_spectrum_iff_isRoot_charpoly.2 r) ?_
  convert (h0.isUnit.map (algebraMap ℂ (Matrix n n ℂ))).mul (h z) using 1
  rw [← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, pen, hz]
  match_scalars <;> field_simp; ring

theorem coprime {g : ℂ[X]} (h : ∀ μ, T.charpoly.IsRoot μ → g.eval μ ≠ 0) : IsCoprime g T.charpoly :=
  (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun μ => by have := h μ; simp at this ⊢; tauto
theorem isUnit_aeval {g : ℂ[X]} (h : IsCoprime g T.charpoly) : IsUnit (aeval T g) := by
  obtain ⟨a, b, e⟩ := h
  exact .of_mul_eq_one_right (aeval T a) (by simpa [Matrix.aeval_self_charpoly] using congrArg (aeval T) e)
theorem hyp_aeval (g : ℂ[X]) (h : ∀ μ, T.charpoly.IsRoot μ → (g.eval μ).re ≠ 1 / 2) : Hyp (aeval T g) := fun z => by
  have := isUnit_aeval (T := T) (g := 1 + ((z : ℂ) - 1) • g) (coprime fun μ r e => h μ r ((norm_eq_iff _).1 (by
    rw [show g.eval μ - 1 = z * g.eval μ by simp at e; linear_combination -e]; simp [Circle.norm_coe])))
  simpa [pen] using this

def side (μ : ℂ) : Bool := decide (μ.re < 1 / 2)
def part (b : Bool) (T : Matrix n n ℂ) : ℂ[X] := (T.charpoly.roots.map fun μ => if side μ = b then X - C μ else 1).prod
def riesz (T : Matrix n n ℂ) : Matrix n n ℂ := aeval T (part true T) * (aeval T (part true T + part false T))⁻¹

theorem exists_ev (T : Matrix n n ℂ) : ∃ v : n → ℂ, T.charpoly = ∏ i, (X - C (v i)) := by
  have s := IsAlgClosed.splits T.charpoly
  have e : n ≃ Fin T.charpoly.roots.toList.length := Fintype.equivFinOfCardEq (by simp [← s.natDegree_eq_card_roots])
  refine ⟨fun i => T.charpoly.roots.toList[(e i).1], (s.eq_prod_roots_of_monic T.charpoly_monic).trans ?_⟩
  rw [e.prod_comp fun i => X - C T.charpoly.roots.toList[i.1], Fin.prod_univ_fun_getElem _ fun a : ℂ => X - C a]; simp
theorem part_eq {v : n → ℂ} (h : T.charpoly = ∏ i, (X - C (v i))) (b) : part b T = ∏ i, if side (v i) = b then X - C (v i) else 1 := by
  have := roots_multiset_prod_X_sub_C (Finset.univ.val.map v)
  rw [Multiset.map_map] at this
  rw [part, (congrArg roots h).trans this, Multiset.map_map]; rfl
theorem part_mul (T : Matrix n n ℂ) : part true T * part false T = T.charpoly := by
  obtain ⟨v, h⟩ := exists_ev T
  rw [part_eq h, part_eq h, h, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by cases side (v i) <;> simp
theorem part_eval {μ : ℂ} (r : T.charpoly.IsRoot μ) : (part (side μ) T).eval μ = 0 ∧ (part (!side μ) T).eval μ ≠ 0 := by
  have : (part (!side μ) T).eval μ ≠ 0 := by
    obtain ⟨v, h⟩ := exists_ev T
    rw [part_eq h, eval_prod, Finset.prod_ne_zero_iff]
    intro i _
    split_ifs with k <;> simp [sub_eq_zero]
    rintro rfl; simp at k
  rw [← part_mul, IsRoot, eval_mul] at r
  cases h : side μ <;> simp_all
theorem part_coprime (T : Matrix n n ℂ) : IsCoprime (part true T + part false T) T.charpoly := coprime fun μ r => by
  have := part_eval r
  cases h : side μ <;> simp_all

theorem riesz_spec (T : Matrix n n ℂ) : riesz T * riesz T = riesz T ∧
    ∃ g : ℂ[X], riesz T = aeval T g ∧ ∀ μ, T.charpoly.IsRoot μ → g.eval μ = if side μ then 0 else 1 := by
  obtain ⟨a, b, e⟩ := part_coprime T
  have h : riesz T = aeval T (part true T * a) := by
    rw [riesz, Matrix.inv_eq_left_inv (B := aeval T a) (by simpa [Matrix.aeval_self_charpoly] using congrArg (aeval T) e), map_mul]
  refine ⟨?_, _, h, fun μ r => ?_⟩
  · rw [h, ← map_mul, show part true T * a * (part true T * a) = part true T * a - (a * a + part true T * a * b) * T.charpoly by
      linear_combination part true T * a * e - a * a * part_mul T]
    simp [Matrix.aeval_self_charpoly]
  · have z := (part_eval r).1
    cases k : side μ <;> rw [k] at z
    · simpa [z, r.eq_zero, mul_comm] using congrArg (eval μ) e
    · simp [z]

theorem Hyp.segment (h : Hyp T) (t : unitInterval) : Hyp (T + (t.1 : ℂ) • (riesz T - T)) := by
  obtain ⟨g, e, hg⟩ := (riesz_spec T).2
  have := hyp_aeval (T := T) (X + (t.1 : ℂ) • (g - X)) fun μ r => by
    simp only [eval_add, eval_X, eval_smul, eval_sub, hg μ r, side, decide_eq_true_eq]
    split_ifs with k
    · simpa using ne_of_lt (Set.mem_Iio.1 <| (convex_Iio (1 / 2 : ℝ)).add_smul_sub_mem k (y := 0) (by simp) t.2)
    · simpa using ne_of_gt (Set.mem_Ioi.1 <| (convex_Ioi (1 / 2 : ℝ)).add_smul_sub_mem ((not_lt.1 k).lt_of_ne' (h.re_ne r)) (y := 1) (by norm_num) t.2)
  simpa only [map_add, map_smul, map_sub, aeval_X, e] using this

theorem hyp_idem (h : T * T = T) : Hyp T := fun z => .of_mul_eq_one (pen T z⁻¹) (by
  have := z.coe_ne_zero
  simp only [pen, mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, h, Circle.coe_inv]
  match_scalars <;> field_simp; ring)

theorem riesz_idem (h : T * T = T) : riesz T = T := by
  obtain ⟨g, e, hg⟩ := (riesz_spec T).2
  have key (μ : ℂ) (A : Matrix n n ℂ) (k : (algebraMap ℂ _ μ - T) * A = 0) : riesz T * A = (if side μ then 0 else 1 : ℂ) • A := by
    by_cases r : μ ∈ spectrum ℂ T
    · obtain ⟨c, hc⟩ := X_sub_C_dvd_sub_C_eval (p := g) (a := μ)
      have : g = C (g.eval μ) - c * (C μ - X) := by linear_combination hc
      rw [e, this, hg μ (Matrix.mem_spectrum_iff_isRoot_charpoly.1 r), map_sub, map_mul, sub_mul, mul_assoc, map_sub, aeval_C, aeval_C,
        aeval_X, k, mul_zero, sub_zero, Algebra.smul_def]
    · simp [(spectrum.notMem_iff.1 r).mul_right_eq_zero.1 k]
  have a := key 1 T (by simp [sub_mul, h])
  have b := key 0 (1 - T) (by simp [mul_sub, h])
  norm_num [side] at a b
  rwa [mul_sub, a, mul_one, sub_eq_zero] at b

theorem contAt_inv (h : IsUnit T) : ContinuousAt Inv.inv T := continuousAt_matrix_inv _ (by
  rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).1 h).ne_zero)

open scoped Matrix.Norms.Operator in
theorem root_bound (T : Matrix n n ℂ) : ∃ r : ℝ, ∀ᶠ S : Matrix n n ℂ in 𝓝 T, ∀ μ, S.charpoly.IsRoot μ → ‖μ‖ ≤ r := by
  have : Continuous fun S : Matrix n n ℂ => ‖S‖ * ‖(1 : Matrix n n ℂ)‖ := continuous_norm.mul continuous_const
  exact ⟨_, ((this.tendsto T).eventually_le_const (lt_add_one _)).mono fun S h μ r =>
    (spectrum.norm_le_norm_mul_of_mem (Matrix.mem_spectrum_iff_isRoot_charpoly.2 r)).trans h⟩

theorem Hyp.continuousAt (h : Hyp T) : ContinuousAt riesz T := by
  suffices k : ∀ b, ContinuousAt (fun S : Matrix n n ℂ => aeval S (part b S)) T from
    (k true).mul ((contAt_inv (isUnit_aeval (part_coprime T))).tendsto.comp (by simp only [map_add]; exact (k true).add (k false)))
  refine fun b => (tendsto_iff_ultrafilter _ _ _).2 fun l hl => ?_
  choose v hv using exists_ev (n := n)
  have root {S : Matrix n n ℂ} {w : n → ℂ} (e : S.charpoly = ∏ i, (X - C (w i))) (i) : S.charpoly.IsRoot (w i) := by
    rw [e, isRoot_prod]; exact ⟨i, by simp⟩
  obtain ⟨r, hr⟩ := root_bound T
  have (i : n) : ∃ w, Tendsto (v · i) l (𝓝 w) := ((isCompact_closedBall (0 : ℂ) r).ultrafilter_le_nhds' (l.map (v · i))
    (hl (hr.mono fun S h => mem_closedBall_zero_iff.2 (h _ (root (hv S) i))))).imp fun _ h => h.2
  choose w hw using this
  have e : T.charpoly = ∏ i, (X - C (w i)) := Polynomial.funext fun z => by
    have : Continuous fun S : Matrix n n ℂ => S.charpoly.eval z := by simp only [Matrix.eval_charpoly]; fun_prop
    refine tendsto_nhds_unique ((this.tendsto T).mono_left hl) ?_
    simp only [hv, eval_prod, eval_sub, eval_X, eval_C]
    exact tendsto_finsetProd _ fun i _ => (hw i).const_sub z
  beta_reduce
  rw [part_eq e]
  simp only [fun S => part_eq (hv S)]
  induction (Finset.univ : Finset n) using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, map_mul]
    have t := (Complex.continuous_re.tendsto _).comp (hw i)
    have : ∀ᶠ S in l, side (v S i) = side (w i) := by
      rcases (h.re_ne (root e i)).lt_or_gt with k | k
      · exact (t.eventually_lt_const k).mono fun S j => decide_eq_decide.2 (iff_of_true j k)
      · exact (t.eventually_const_lt k).mono fun S j => decide_eq_decide.2 (iff_of_false j.not_gt k.not_gt)
    refine .mul (.congr' (f₁ := fun S => aeval S (if side (w i) = b then X - C (v S i) else 1)) (this.mono fun S j => by simp only [j]) ?_) ih
    split_ifs
    · simpa using Tendsto.sub (f := id) hl (((continuous_algebraMap ℂ (Matrix n n ℂ)).tendsto _).comp (hw i))
    · simp
end ArtinAllFields.ComplexKTheory.Bott
