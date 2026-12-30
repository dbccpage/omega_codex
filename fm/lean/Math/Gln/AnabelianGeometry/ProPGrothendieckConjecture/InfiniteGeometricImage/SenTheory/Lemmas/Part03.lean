import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.SL
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part10

noncomputable section
namespace ProPGrothendieck.SO.G
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T.K Filter
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) {σ : F →ₐ[Qb p] F} {δ : ℝ} {a b s : F} {L L' : IntermediateField (Qb p) F}
variable (v σ δ a) in
def senAuxiliaryCondition : Prop := v (σ a - a) ≤ δ * v a
variable (v L) in
def inertiaMovesBoundedly : Prop := ∀ σ : F →ₐ[Qb p] F, (∀ a ∈ L, v a ≤ 1 → v (σ a - a) < 1) → ∃ δ, 0 ≤ δ ∧ δ < 1 ∧ ∀ a ∈ L, senAuxiliaryCondition v σ δ a
theorem senAuxiliaryCondition_mono {ε : ℝ} (l : δ ≤ ε) (h : senAuxiliaryCondition v σ δ a) : senAuxiliaryCondition v σ ε a := h.trans (mul_le_mul_of_nonneg_right l (v.nonneg _))
include hv
theorem abs_apply_eq_of_senAuxiliaryCondition (d : δ < 1) (h : senAuxiliaryCondition v σ δ a) : v (σ a) = v a := by
  by_cases o : a = 0
  · simp [o]
  exact abv_eq_of_abv_sub_lt₂ hv (h.trans_lt (mul_lt_of_lt_one_left (v.pos o) d))
theorem senAuxiliaryCondition_mul (d : δ < 1) (h : senAuxiliaryCondition v σ δ a) (k : senAuxiliaryCondition v σ δ b) : senAuxiliaryCondition v σ δ (a * b) := by
  rw [senAuxiliaryCondition, show σ (a * b) - a * b = σ a * (σ b - b) + (σ a - a) * b by rw [map_mul]; ring, map_mul]
  refine abv_add_le_of_le_of_le hv ?_ ?_ <;> rw [map_mul]
  · rw [abs_apply_eq_of_senAuxiliaryCondition hv d h, mul_left_comm]; exact mul_le_mul_of_nonneg_left k (v.nonneg _)
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (v.nonneg _)
theorem d0_pi (d : δ < 1) (h : senAuxiliaryCondition v σ δ a) : senAuxiliaryCondition v σ δ a⁻¹ := by
  by_cases o : a = 0
  · simp [o, senAuxiliaryCondition]
  have := v.pos o
  rw [senAuxiliaryCondition, map_inv₀, inv_sub_inv ((_root_.map_ne_zero _).2 o) o, map_div₀, map_mul, abs_apply_eq_of_senAuxiliaryCondition hv d h, v.map_sub, map_inv₀, div_le_iff₀ (by positivity)]
  exact h.trans_eq (by field_simp)
theorem senAuxiliaryCondition_pow (d0 : 0 ≤ δ) (d : δ < 1) (h : senAuxiliaryCondition v σ δ a) (n : ℕ) : senAuxiliaryCondition v σ δ (a ^ n) := by
  induction n with
  | zero => simpa [senAuxiliaryCondition] using d0
  | succ n i => rw [pow_succ]; exact senAuxiliaryCondition_mul hv d i h
theorem d0_u0 (v1 : v s ≤ 1) (hG : ∀ c : Qb p, 1 ≤ v (s - algebraMap _ _ c)) : inertiaMovesBoundedly v (Qb p)⟮s⟯ := fun σ h => by
  have d := h s (mem_adjoin_simple_self _ s) v1
  refine ⟨_, v.nonneg _, d, fun a m => CurveTowers.U.adjoin_simple_induction_linear_factors₂ (senAuxiliaryCondition v σ _) (fun c => by simp [senAuxiliaryCondition]; positivity) (fun c => ?_) (fun a b => senAuxiliaryCondition_mul hv d) (fun a => d0_pi hv d) m⟩
  simpa [senAuxiliaryCondition] using le_mul_of_one_le_right (v.nonneg _) (hG c)
theorem d0_u1 {z : abvIntegerSubring hv} (h : inertiaMovesBoundedly v L) (pd : ∀ a ∈ L⟮z.1⟯, slD L.toSubfield z a) : inertiaMovesBoundedly v (L⟮z.1⟯.restrictScalars (Qb p)) := fun σ k => by
  obtain ⟨δ, d0, d1, d⟩ := h σ fun a m => k a (L⟮z.1⟯.algebraMap_mem ⟨a, m⟩)
  have z1 := k z (mem_adjoin_simple_self L z.1) z.2
  have e1 := max_lt d1 z1
  let S : Subring (abvIntegerSubring hv) :=
    { carrier := {x | v (σ x - x) ≤ max δ (v (σ z - z))}
      mul_mem' := fun {x y} a b => by
        rw [Set.mem_ofPred_eq, show σ (x * y).1 - (x * y).1 = σ x * (σ y - y) + (σ x - x) * y by rw [Subring.coe_mul, map_mul]; ring]
        refine abv_add_le_of_le_of_le hv ?_ ?_ <;> rw [map_mul]
        · exact (mul_le_of_le_one_left (v.nonneg _) (et_int hv (v.map_sub _ _ ▸ a.trans_lt e1) x.2)).trans b
        · exact (mul_le_of_le_one_right (v.nonneg _) y.2).trans a
      one_mem' := by simp [d0]
      add_mem' := fun {x y} a b => by
        rw [Set.mem_ofPred_eq, Subring.coe_add, map_add, add_sub_add_comm]; exact abv_add_le_of_le_of_le hv a b
      zero_mem' := by simp [d0]
      neg_mem' := fun {x} a => by rwa [Set.mem_ofPred_eq, Subring.coe_neg, map_neg, neg_sub_neg, v.map_sub] }
  have w := sl_ind (N := L.toSubfield) (z := z) S (fun x m => (d _ m).trans ((mul_le_of_le_one_right d0 x.2).trans (le_max_left _ _))) (le_max_right δ _ :)
  refine ⟨_, le_max_of_le_left d0, e1, fun a m => ?_⟩
  obtain ⟨c, cN, x, y, hx, hy, rfl⟩ := pd a m
  rw [div_eq_mul_inv]
  exact senAuxiliaryCondition_mul hv e1 (senAuxiliaryCondition_mul hv e1 (senAuxiliaryCondition_mono (le_max_left _ _) (d c cN)) (by rw [senAuxiliaryCondition, hx, mul_one]; exact w x)) (d0_pi hv e1 (by rw [senAuxiliaryCondition, hy, mul_one]; exact w y))
theorem d0_u2 (h : inertiaMovesBoundedly v L) (le : L ≤ L') (m : s ∈ L') (v1 : v s = 1) (e : ∀ a ∈ L', ∃ b : Fin p → L, a = ∑ i, (b i).1 * s ^ i.1 ∧ ∀ i, v (b i) ≤ v a) : inertiaMovesBoundedly v L' := fun σ k => by
  obtain ⟨δ, d0, d1, d⟩ := h σ fun a m => k a (le m)
  have e1 := max_lt d1 (k s m v1.le)
  have e0 : 0 ≤ max δ (v (σ s - s)) := le_max_of_le_left d0
  refine ⟨_, e0, e1, fun a m => ?_⟩
  obtain ⟨b, rfl, n⟩ := e a m
  rw [senAuxiliaryCondition, map_sum σ, ← Finset.sum_sub_distrib]
  refine abv_sum_le_of_forall_le hv (by positivity) fun i _ => (senAuxiliaryCondition_mul hv e1 (senAuxiliaryCondition_mono (le_max_left _ _) (d _ (b i).2)) (senAuxiliaryCondition_pow hv e0 e1 (by rw [senAuxiliaryCondition, v1, mul_one]; exact le_max_right _ _) i)).trans ?_
  rw [map_mul, map_pow, v1, one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left (n i) e0
theorem d0_fix {D : Derivation (Qb p) F F} (p2 : p ≠ 2) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (vp : v p < 1) (sm : IsSmoothWithCoordinate v D L s) (h : inertiaMovesBoundedly v L) (e : σ s = s)
    (k : ∀ a ∈ L, v a ≤ 1 → v (σ a - a) < 1) : ∀ a ∈ L, σ a = a := by
  obtain ⟨δ, d0, d1, d⟩ := h σ k
  obtain ⟨s1, s2⟩ := s0_holds p F v D L p2 hv hc s sm
  have r0 : 0 ≤ max δ (v p) := le_max_of_le_left d0
  have r1 := max_lt d1 vp
  have st (n : ℕ) : ∀ a ∈ L, senAuxiliaryCondition v σ (δ * max δ (v p) ^ n) a := by
    induction n with
    | zero => simpa using d
    | succ n i =>
      intro a m
      rw [pow_succ, ← mul_assoc]
      have e0 : 0 ≤ δ * max δ (v p) ^ n := by positivity
      have e1 : δ * max δ (v p) ^ n ≤ δ := mul_le_of_le_one_right d0 (pow_le_one₀ r0 r1.le)
      generalize δ * max δ (v p) ^ n = ε at *
      obtain ⟨b, q⟩ := (s2 a m).1
      have q1 : v (∑ j, s ^ j.1 * (b j).1 ^ p) ≤ v a := by simpa using abv_sub_le_of_le_of_le hv le_rfl (q.trans (mul_le_of_le_one_right (v.nonneg _) vp.le))
      rw [senAuxiliaryCondition, show σ a - a = σ (a - ∑ j, s ^ j.1 * (b j).1 ^ p) - (a - ∑ j, s ^ j.1 * (b j).1 ^ p) + ∑ j, s ^ j.1 * (σ (b j) ^ p - (b j).1 ^ p) by
        simp [e, mul_sub]; ring]
      refine abv_add_le_of_le_of_le hv ((i _ (sub_mem m (sum_mem fun j _ => mul_mem (pow_mem sm.1.1 _) (pow_mem (b j).2 _)))).trans ?_) (abv_sum_le_of_forall_le hv (by positivity) fun j _ => ?_)
      · rw [mul_assoc, mul_comm _ (v a)]
        exact mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (v.nonneg _))) e0
      by_cases o : (b j).1 = 0
      · simp [o]; positivity
      have x1 : v (σ (b j) / b j - 1) ≤ ε := by rw [div_sub_one o, map_div₀, div_le_iff₀ (v.pos o)]; exact i _ (b j).2
      obtain ⟨c, c1, c2⟩ := exists_one_add_pow_prime_eq₂ hv hp.out (x1.trans (e1.trans d1.le))
      rw [add_sub_cancel, div_pow, div_eq_iff (pow_ne_zero _ o)] at c2
      generalize σ (b j) / b j - 1 = x at x1 c2
      rw [c2, ← sub_one_mul, map_mul, map_mul, map_pow v (b j).1, ← mul_assoc]
      refine mul_le_mul ((mul_le_of_le_one_left (v.nonneg _) (by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) sm.1.2.1)).trans ?_) ((s1 b j).trans q1) (by positivity) (by positivity)
      rw [add_assoc, add_sub_cancel_left]
      refine abv_add_le_of_le_of_le hv ?_ ?_
      · rw [map_pow, ← mul_pow_sub_one hp.out.ne_zero]
        exact mul_le_mul x1 ((pow_le_of_le_one (v.nonneg _) (x1.trans (e1.trans d1.le)) (Nat.sub_ne_zero_of_lt hp.out.one_lt)).trans (x1.trans (e1.trans (le_max_left _ _)))) (by positivity) e0
      · rw [map_mul, map_mul, mul_comm (v p)]
        refine (mul_le_of_le_one_right (by positivity) (abv_add_le_of_le_of_le hv v.map_one.le ?_)).trans (mul_le_mul x1 (le_max_right _ _) (v.nonneg _) e0)
        exact (abv_mul_lt_of_lt_of_le_one (x1.trans_lt (e1.trans_lt d1)) c1).le
  refine fun a m => sub_eq_zero.1 (v.eq_zero.1 (le_antisymm (ge_of_tendsto' (x := atTop) ?_ fun n => st n a m) (v.nonneg _)))
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul δ).mul_const (v a)
omit hv
variable (p) in
def cofiniteClassFilter : Filter {c : Qb p // ‖c‖ ≤ 1} := ⨅ d : Qb p, 𝓟 {c | 1 ≤ ‖c.1 - d‖}
theorem d0_ev (d : Qb p) : ∀ᶠ c in cofiniteClassFilter p, 1 ≤ ‖c.1 - d‖ := mem_iInf_of_mem d (mem_principal_self _)
instance cofiniteClassFilter_neBot : (cofiniteClassFilter p).NeBot := by
  classical
  have ex (T : Finset (Qb p)) : ∃ c : Qb p, ‖c‖ ≤ 1 ∧ ∀ d ∈ T, 1 ≤ ‖c - d‖ := by
    let S := insert 0 (T.filter (‖·‖ ≤ 1))
    have S1 : ∀ d ∈ S, ‖d‖ ≤ 1 := by simp [S]
    obtain ⟨c, e⟩ := IsAlgClosed.exists_root (∏ d ∈ S, (X - C d) - 1) (by
      rw [degree_sub_eq_left_of_degree_lt] <;> simp [degree_prod, Finset.insert_ne_empty, S, Finset.card_pos])
    replace e : ∏ d ∈ S, ‖c - d‖ = 1 := by rw [← norm_prod, show ∏ d ∈ S, (c - d) = 1 by simpa [eval_prod, sub_eq_zero] using e, norm_one]
    have na : IsNonarchimedean (NormedField.toAbsoluteValue (Qb p)) := IsUltrametricDist.norm_add_le_max
    have c1 : ‖c‖ ≤ 1 := not_lt.1 fun o => (Finset.prod_induction_nonempty _ (1 < ·) (fun _ _ a b => a.trans_le (le_mul_of_one_le_right (zero_lt_one.trans a).le b.le)) ⟨0, Finset.mem_insert_self _ _⟩ fun d m =>
      o.trans_eq (abv_eq_of_abv_sub_lt₂ na (a := c - d) (b := c) (by rw [sub_sub_cancel_left, AbsoluteValue.map_neg]; exact (S1 d m).trans_lt o)).symm).ne' e
    refine ⟨c, c1, fun d m => not_lt.1 fun o => ?_⟩
    have m' : d ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨m, sub_sub_cancel c d ▸ abv_sub_le_of_le_of_le na (a := c) c1 o.le⟩)
    rw [← Finset.mul_prod_erase _ _ m'] at e
    exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) o (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun x n => abv_sub_le_of_le_of_le na c1 (S1 x (Finset.mem_of_mem_erase n)))).ne e
  refine ⟨fun o => ?_⟩
  obtain ⟨T, fT, t, h, e⟩ := mem_iInf.1 (o ▸ mem_bot : (∅ : Set _) ∈ cofiniteClassFilter p)
  obtain ⟨c, c1, k⟩ := ex fT.toFinset
  exact (e.ge (Set.mem_iInter.2 fun d => h d (show (⟨c, c1⟩ : {c : Qb p // ‖c‖ ≤ 1}) ∈ _ from k d (fT.mem_toFinset.2 d.2))) :)
end ProPGrothendieck.SO.G
