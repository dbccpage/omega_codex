import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Defs

noncomputable section

namespace PadicSections
namespace G
namespace InducedModuleAugmentationCriterion

section
variable {G : Type} [Group G] {N : Subgroup G} {B : Type} [AddCommGroup B]

def ev (z : G ⧸ N) : InducedCosetFunctions G N B →+ B := Pi.evalAddMonoidHom (fun _ => B) z

theorem ext_ev {a b : InducedCosetFunctions G N B} (h : ∀ y, ev y a = ev y b) : a = b := funext h

theorem ev_smul (g : G) (y : G ⧸ N) (φ : InducedCosetFunctions G N B) : ev y (g • φ) = ev (g⁻¹ • y) φ := rfl

def mkI (φ : G ⧸ N → B) : InducedCosetFunctions G N B := φ

theorem ev_mkI (φ : G ⧸ N → B) (y : G ⧸ N) : ev y (mkI (N := N) φ) = φ y := rfl
end

variable {G : Type} [Group G] {N : Subgroup G} [N.Normal] {B : Type} [AddCommGroup B]

theorem smul_quotient_eq_mul₂ (g : G) (y : G ⧸ N) : g • y = (g : G ⧸ N) * y := by
  induction y using QuotientGroup.induction_on with
  | H a => rfl

theorem smul_triv (g : G) (hg : (g : G ⧸ N) = 1) (φ : InducedCosetFunctions G N B) : g • φ = φ := by
  apply ext_ev; intro y
  rw [ev_smul, smul_quotient_eq_mul₂, QuotientGroup.mk_inv, hg, inv_one, one_mul]

def nOp (c : G) (φ : InducedCosetFunctions G N B) : InducedCosetFunctions G N B :=
  ∑ j ∈ Finset.range (orderOf (c : G ⧸ N)), c ^ j • φ

theorem nOp_apply (c : G) (φ : InducedCosetFunctions G N B) (y : G ⧸ N) :
    ev y (nOp c φ) = ∑ j ∈ Finset.range (orderOf (c : G ⧸ N)), ev (((c : G ⧸ N))⁻¹ ^ j * y) φ := by
  unfold nOp
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ev_smul, smul_quotient_eq_mul₂, QuotientGroup.mk_inv, QuotientGroup.mk_pow, inv_pow]

theorem crit [Finite (G ⧸ N)] (c : G) (φ : InducedCosetFunctions G N B) :
    (∃ m : InducedCosetFunctions G N B, φ = c • m - m) ↔ ∀ y, ev y (nOp c φ) = 0 := by
  classical
  constructor
  · rintro ⟨m, rfl⟩ y
    have : nOp c (c • m - m) = 0 := by
      unfold nOp
      have h : ∀ j : ℕ, c ^ j • (c • m - m) = c ^ (j + 1) • m - c ^ j • m := by
        intro j; rw [smul_sub, ← mul_smul, ← pow_succ]
      simp_rw [h]
      rw [Finset.sum_range_sub (fun j => c ^ j • m), pow_zero, one_smul,
        smul_triv _ (by rw [QuotientGroup.mk_pow, pow_orderOf_eq_one]), sub_self]
    rw [this, map_zero]
  · intro h
    set p : G ⧸ N := ((c : G ⧸ N))⁻¹ with hp
    set n := orderOf (c : G ⧸ N) with hn
    have hpn : orderOf p = n := orderOf_inv _
    have hn0 : 0 < n := orderOf_pos _
    have hev : ∀ y, ev y (nOp c φ) = ∑ j ∈ Finset.range n, ev (p ^ j * y) φ := fun y => nOp_apply c φ y
    let S := QuotientGroup.rightRel (Subgroup.zpowers p)
    let r : G ⧸ N → G ⧸ N := fun y => (Quotient.mk S y).out
    have hr : ∀ y, y * (r y)⁻¹ ∈ Subgroup.zpowers p := fun y =>
      QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := S) y)
    have hrp : ∀ y, r (p * y) = r y := fun y => by
      show (Quotient.mk S (p * y)).out = (Quotient.mk S y).out
      congr 1
      apply Quotient.sound
      show S (p * y) y
      rw [QuotientGroup.rightRel_apply, mul_inv_rev, mul_inv_cancel_left]
      exact Subgroup.inv_mem _ (Subgroup.mem_zpowers p)
    have hex : ∀ y, ∃ j, j < n ∧ p ^ j * r y = y := by
      intro y
      obtain ⟨j, hj, hj'⟩ := Finset.mem_image.1 ((mem_zpowers_iff_mem_range_orderOf).1 (hr y))
      refine ⟨j, hpn ▸ Finset.mem_range.1 hj, ?_⟩
      rw [hj', inv_mul_cancel_right]
    have huniq : ∀ y a b, a < n → b < n → p ^ a * y = p ^ b * y → a = b := by
      intro y a b ha hb hab
      exact pow_injOn_Iio_orderOf (x := p) (by rw [Set.mem_Iio, hpn]; exact ha)
        (by rw [Set.mem_Iio, hpn]; exact hb) (mul_right_cancel hab)
    choose j hjn hj using hex
    let m : InducedCosetFunctions G N B := mkI fun y => ∑ t ∈ Finset.range (j y), ev (p ^ t * r y) φ
    refine ⟨m, ext_ev fun y => ?_⟩
    rw [map_sub, ev_smul, smul_quotient_eq_mul₂, QuotientGroup.mk_inv, ← hp]
    simp only [m, ev_mkI]
    have e1 := hj (p * y)
    rw [hrp] at e1
    rw [hrp]
    by_cases hlt : j y + 1 < n
    · have e2 : p ^ (j y + 1) * r y = p * y := by rw [pow_succ', mul_assoc, hj y]
      have : j (p * y) = j y + 1 := huniq (r y) _ _ (hjn _) hlt (e1.trans e2.symm)
      rw [this, Finset.sum_range_succ, add_sub_cancel_left, hj y]
    · have hjeq : j y + 1 = n := by have := hjn y; omega
      have e2 : p ^ 0 * r y = p * y := by
        calc p ^ 0 * r y = p ^ n * r y := by rw [pow_zero, ← hpn, pow_orderOf_eq_one]
          _ = p * (p ^ j y * r y) := by rw [← hjeq, pow_succ', mul_assoc]
          _ = p * y := by rw [hj y]
      have : j (p * y) = 0 := huniq (r y) _ _ (hjn _) hn0 (e1.trans e2.symm)
      rw [this, Finset.range_zero, Finset.sum_empty, zero_sub]
      have hsum := (hev (r y)).symm.trans (h (r y))
      rw [← hjeq, Finset.sum_range_succ, hj y] at hsum
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hsum

theorem aug [Fintype (G ⧸ N)] (x : InducedCosetFunctions G N B) :
    x ∈ AddSubgroup.closure {x : InducedCosetFunctions G N B | ∃ g : G, ∃ m, x = g • m - m} ↔
      ∑ y, ev y x = 0 := by
  classical
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, m, rfl⟩ := hx
      simp only [map_sub, ev_smul]
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun y => ev y m)
    | zero => simp only [map_zero, Finset.sum_const_zero]
    | add x y _ _ hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | neg x _ hx => simp only [map_neg, Finset.sum_neg_distrib, hx, neg_zero]
  · intro hs
    let δ : G ⧸ N → B → InducedCosetFunctions G N B := fun y b => mkI (Pi.single y b)
    have hδe : ∀ (y : G ⧸ N) (b : B) (z : G ⧸ N), ev z (δ y b) = (Pi.single y b : G ⧸ N → B) z :=
      fun _ _ _ => rfl
    have hδ : ∀ (g : G) (b : B), g • δ 1 b = δ (g : G ⧸ N) b := by
      intro g b; apply ext_ev; intro z
      rw [ev_smul, hδe, hδe, smul_quotient_eq_mul₂, QuotientGroup.mk_inv]
      by_cases hz : z = (g : G ⧸ N)
      · subst hz; rw [inv_mul_cancel]; simp
      · rw [Pi.single_eq_of_ne hz, Pi.single_eq_of_ne]
        intro h; apply hz; exact (inv_mul_eq_one.1 h).symm
    have hx : x = ∑ y, ((Quotient.out y : G) • δ 1 (ev y x) - δ 1 (ev y x)) := by
      apply ext_ev; intro z
      rw [map_sum]
      simp only [map_sub, hδ, QuotientGroup.out_eq', hδe]
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ y, (Pi.single y (ev y x) : G ⧸ N → B) z = ev z x := by
        rw [Finset.sum_pi_single]; simp
      have h2 : ∑ y, (Pi.single (1 : G ⧸ N) (ev y x) : G ⧸ N → B) z = 0 := by
        by_cases hz : z = 1
        · subst hz; simp only [Pi.single_eq_same]; exact hs
        · simp only [Pi.single_eq_of_ne hz, Finset.sum_const_zero]
      exact ((congrArg₂ (· - ·) h1 h2).trans (sub_zero _)).symm
    rw [hx]
    exact AddSubgroup.sum_mem _ fun y _ => AddSubgroup.subset_closure ⟨_, _, rfl⟩

end InducedModuleAugmentationCriterion
end G
end PadicSections

end
