import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Monic.Balls
noncomputable section
namespace ArtinAllFields.Kron.MonicAffineCocycles
open NumberField Topology
open ArtinSoluble.Z.K (Af Pl idem box)
open ArtinSoluble.Z.K.Ad (ev val ev_ext ev_idem val_eq val_alg)
variable {E k : Type} [Field E] [NumberField E] [Field k] {p : ℕ} {P : Set (Pl E)} {a : Eˣ} {m t z z' : E}
  {d : Eˣ × E → Eˣ × E → Set (Af E) → k}

def disc (P : Set (Pl E)) (m z : E) : Set (Af E) := ball (sp P m 1) (sp P z 0)

theorem isTest_disc (h : m ≠ 0) (z : E) : IsTest .univ (disc P m z) := isTest_ball (isUnit_piecewiseAdele h one_ne_zero) _

theorem disc_eq (h : ∀ w ∈ P, w.valuation E (z - z') ≤ w.valuation E m) : disc P m z = disc P m z' :=
  ball_eq fun w => by by_cases k : w ∈ P <;> simp [piecewiseAdele_sub, val_piecewiseAdele, k, h]

theorem Wild.mul_disc (W : Wild p P) : (sp P (1 + p)⁻¹ (1 + p) * ·) '' disc P m ((1 + p) * z) = ball (sp P m (1 + p)) (sp P z 0) := by
  rw [disc, mul_ball (isUnit_piecewiseAdele (inv_ne_zero succ_ne) succ_ne), piecewiseAdele_mul, piecewiseAdele_mul, inv_mul_cancel_left₀ succ_ne, mul_zero]
  refine ball_congr fun w => ?_
  by_cases k : w ∈ P
  · simp [val_piecewiseAdele, k, Valuation.map_one_add_of_lt _ (W.lt w k)]
  · simp [val_piecewiseAdele, k]

structure Line (p : ℕ) (P : Set (Pl E)) (a : Eˣ) (d : Eˣ × E → Eˣ × E → Set (Af E) → k) : Prop extends Wild p P where
  dist : ∀ u v, IsDist .univ (d u v)
  closed : ∀ {V}, IsTest .univ V → ∀ u v w, d u v V + d v w V = d u w V
  supp : ∀ {V}, IsTest .univ V → (∀ x ∈ V, idem Pᶜ * x ≠ 0) → ∀ u v, d u v V = 0
  add : ∀ {V}, IsTest .univ V → ∀ t g x, d (1, t) (g, t + x) ((sp P t 0 + ·) '' V) = d (1, 0) (g, x) V
  mul : ∀ {V}, IsTest .univ V → ∀ x, d (a, 0) (a, x) ((sp P (1 + p)⁻¹ (1 + p) * ·) '' V) = d (1, 0) (1, (1 + p) * x) V

namespace Line
variable (L : Line p P a d)
include L

theorem shrink (h : m ≠ 0) (u v) : d u v (ball (sp P m (1 + p)) (sp P z 0)) = d u v (disc P m z) := by
  have un : IsUnit (sp P m (1 + p)) := isUnit_piecewiseAdele h succ_ne
  rw [disc, ball_split (L.dist u v) (isUnit_piecewiseAdele h one_ne_zero) un succ_mem_lat (Set.subset_univ _),
    L.supp ((isTest_ball (isUnit_piecewiseAdele h one_ne_zero) _).diff (isTest_ball un _).isClopen) fun _ => shell_ne, add_zero]

theorem add_disc (h : m ≠ 0) (t g x) : d (1, t) (g, t + x) (disc P m t) = d (1, 0) (g, x) (disc P m 0) := by
  rw [← L.add (isTest_disc h 0) t, disc, disc, add_ball, piecewiseAdele_add, add_zero, add_zero]

theorem move (h : m ≠ 0) (le : ∀ w ∈ P, w.valuation E (p * t) ≤ w.valuation E m) :
    d (1, 0) (a, 0) (disc P m t) = d (1, 0) (a, 0) (disc P m 0) - d (1, 0) (1, p * t) (disc P m 0) := by
  have c := L.closed (isTest_disc (P := P) h t)
  have e := L.mul (isTest_disc (P := P) h ((1 + p) * t)) t
  rw [L.mul_disc, L.shrink h, add_mul, one_mul, disc_eq (z := t + p * t) (z' := t) (by simpa using le)] at e
  have f := L.add_disc h t a 0
  rw [add_zero] at f
  linear_combination c (1, 0) (a, 0) (a, t) - c (1, 0) (1, t) (a, t) - e + c (1, 0) (1, t) (1, t + p * t) + f - L.add_disc h t 1 (p * t)

theorem neg (h : m ≠ 0) (le : ∀ w ∈ P, w.valuation E t ≤ w.valuation E m) :
    d (1, 0) (1, -t) (disc P m 0) = -d (1, 0) (1, t) (disc P m 0) := by
  have c := L.closed (isTest_disc (P := P) h 0)
  rw [← L.add_disc h t, add_neg_cancel, disc_eq (z := t) (z' := 0) (by simpa using le)]
  linear_combination c (1, 0) (1, t) (1, 0) + c (1, 0) (1, 0) (1, 0)

variable [CharP k p] (odd : p ≠ 2)
include odd

theorem centre : d (1, 0) (a, 0) (disc P p 0) = 0 := by
  have p2 := mul_ne_zero L.p_ne L.p_ne
  have un : IsUnit (sp P (p * p) 1) := isUnit_piecewiseAdele p2 one_ne_zero
  have le : sp P (p * p) 1 ∈ lat (sp P p 1) := fun w => by
    by_cases h : w ∈ P <;> simp [val_piecewiseAdele, h, mul_le_of_le_one_left' (val_nat_le (w := w) p)]
  obtain ⟨Q, _, _, π, f, surj, ord, hf, sum⟩ :=
    partition (y := sp P 0 0) L.prime (L.dist (1, 0) (a, 0)) (isUnit_piecewiseAdele L.p_ne one_ne_zero) un le (Set.subset_univ _)
  obtain ⟨w, hw⟩ := L.ne
  have card := (ord ⟨_, fun _ => le_rfl⟩ w (L.lt w hw) (by
    simpa only [val_piecewiseAdele, if_pos hw, map_mul] using
      mul_lt_of_lt_one_left ((Valuation.pos_iff (w.valuation E)).2 L.p_ne) (L.lt w hw))).trans addOrderOf_dvd_card
  have aff (q) : f q + f (-q) = 2 * d (1, 0) (a, 0) (disc P (p * p) 0) := by
    obtain ⟨s, rfl⟩ := surj q
    obtain ⟨t, ht⟩ := ArtinSoluble.Z.K.denseRange_algebraMap.exists_mem_open (isTest_ball un s).isOpen ⟨_, self_mem_ball⟩
    have near : s - sp P t 0 ∈ lat (sp P (p * p) 1) := fun w => by
      by_cases h : w ∈ P
      · rw [val_sub_piecewiseAdele, if_pos h, Valuation.map_sub_swap]; exact ht w
      · simpa [val_sub_piecewiseAdele, val_piecewiseAdele, h] using s.2 w
    have small (w) (h : w ∈ P) : w.valuation E (p * t) ≤ w.valuation E (p * p) := by
      rw [map_mul, map_mul]
      exact mul_le_mul' le_rfl (by simpa [val_piecewiseAdele, h] using (lat _).sub_mem s.2 (lat_le le near) w)
    have near' : (-s).1 - sp P (-t) 0 ∈ lat (sp P (p * p) 1) := by
      convert (lat _).neg_mem near using 1
      rw [AddSubgroup.coe_neg]; generalize s.1 = s
      simp only [sp, map_neg, map_zero]; ring
    rw [← map_neg, hf, hf, piecewiseAdele_self, map_zero, zero_add, zero_add, ball_eq near, ball_eq near', ← disc, ← disc, L.move p2 small,
      L.move (t := -t) p2 (by simpa using small), mul_neg, L.neg p2 small]
    ring
  have := Finset.sum_congr (s₁ := .univ) rfl fun q _ => aff q
  rw [Finset.sum_add_distrib, Fintype.sum_equiv (Equiv.neg Q) (fun q => f (-q)) f fun _ => rfl, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, (CharP.cast_eq_zero_iff k p _).2 card, zero_mul, ← two_mul] at this
  exact sum.trans ((mul_eq_zero.1 this).resolve_left (Ring.two_ne_zero (by rwa [ringChar.eq k p])))

theorem dilation : d (1, 0) (a, 0) (ball (sp P p (1 + p)) (sp P 1 0)) = -d (1, 0) (1, p) (disc P p 0) := by
  rw [L.shrink L.p_ne, L.move L.p_ne (by simp), L.centre odd, mul_one, zero_sub]

end Line
end ArtinAllFields.Kron.MonicAffineCocycles
