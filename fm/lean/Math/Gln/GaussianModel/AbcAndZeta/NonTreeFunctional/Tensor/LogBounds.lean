import Gln.ForMathlib.Topology.CompactMinimal
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Tensor.Functional

open Finset Real Filter

theorem AddSubmonoid.exists_forall_add_mem {A ι : Type*} [AddCommMonoid A] {C : ι → AddSubmonoid A}
    {Γ : AddSubmonoid A} (le : ∀ i, Γ ≤ C i) {p : ι → A} {s : Set ι} (hs : s.Finite)
    (h : ∀ i ∈ s, ∃ u ∈ Γ, p i + u ∈ C i) : ∃ u ∈ Γ, ∀ i ∈ s, p i + u ∈ C i := by
  classical
  lift s to Finset ι using hs
  choose! u mem moved using h
  refine ⟨∑ i ∈ s, u i, Γ.sum_mem mem, fun i hi => ?_⟩
  rw [← s.add_sum_erase u hi, ← add_assoc]
  exact add_mem (moved i hi) (le i (Γ.sum_mem fun j hj => mem j (Finset.mem_of_mem_erase hj)))

namespace Tensor

open Classes

variable {K P V : Type} [CommRing K] [ValuedDomainWithHeight K]
  {U Γ : AddSubmonoid (Classes K P × ℝ)} {a : Classes K P} {x : ℝ}

variable (K) in
theorem wire_identityTensor_mem_logMassBounds (p q : P) : (boolEdgeWire K p q, log 2) ∈ logMassBounds K P := by
  refine push_mem_logMassBounds ⟨⟨⊥, (1 : Bool → K)⟩, ghz_eq_classOf.symm, ?_⟩ _
  simp [LogMassLE, exp_log, ValuedDomainWithHeight.height_one]

def Functional.logBounds (F : Functional K P) : AddSubmonoid (Classes K P × ℝ) where
  carrier := {q | F q.1 ≤ exp q.2}
  zero_mem' := by simp
  add_mem' hp hq := by simpa [exp_add] using mul_le_mul hp hq (F.nonneg _) (exp_nonneg _)

@[simp] theorem Functional.mem_logBounds {F : Functional K P} {q} :
    q ∈ F.logBounds ↔ F q.1 ≤ exp q.2 := .rfl

def Functional.logGraph (F : Functional K P) : AddSubmonoid (Classes K P × ℝ) where
  carrier := {q | F q.1 = exp q.2}
  zero_mem' := by simp
  add_mem' := by simp +contextual [exp_add]

theorem exists_mem_impliedBounds (o : P) (wired : ∀ p, ∃ y, (boolEdgeWire K o p, y) ∈ impliedBounds U) (a) :
    ∃ x, (a, x) ∈ impliedBounds U := by
  choose y wired using wired
  obtain ⟨Q, n, moved⟩ := a.exists_push_le_push_add_sum_boolEdgeWire
  obtain ⟨ρ, gathered⟩ := a.exists_push_const_rel_scalar_one
  have total : (push (fun _ => o) a, ρ) + ∑ v : Q, n • (boolEdgeWire K o v, y v) ∈ impliedBounds U :=
    add_mem (trans_singleton (gathered o) (zero_mem (impliedBounds U)))
      (sum_mem fun v _ => nsmul_mem (wired v) n)
  have le : a ≤ push (fun _ => o) a + ∑ v : Q, n • boolEdgeWire K o v := by
    simpa using moved (fun _ => o) id
  exact ⟨_, rel_mono total (by simpa [Prod.fst_sum] using le) le_rfl⟩

open AddSubmonoid

variable (Γ) in
@[mk_iff] structure IsSubfunctional (c : Classes K P → ℝ) : Prop extends Obeys c where
  add_le (a b) : c (a + b) ≤ c a * c b
  apply_pin : ∀ u ∈ Γ, c u.1 = exp u.2
  le_add_pin : ∀ u ∈ Γ, ∀ a, c a * exp u.2 ≤ c (a + u.1)

theorem exists_isSubfunctional (finite : ∀ a, ∃ x, (a, x) ∈ impliedBounds U) (goods : Γ ≤ U)
    (pinned : ∀ u ∈ Γ, ∀ x, (u.1, x) ∈ impliedBounds U → u.2 ≤ x) :
    ∃ c, IsSubfunctional Γ c ∧ (∀ p ∈ U, c p.1 ≤ exp p.2) ∧
      ∀ p, c p.1 < exp p.2 → ∃ u ∈ Γ, p + u ∈ impliedBounds U := by
  let X (a : Classes K P) := {x | ∃ u ∈ Γ, (a, x) + u ∈ impliedBounds U}
  let c (a) := sInf (exp '' X a)
  have lower (a) : 0 ∈ lowerBounds (exp '' X a) := Set.forall_mem_image.2 fun x _ => exp_nonneg x
  have nonneg (a) : 0 ≤ c a := sInf_nonneg (lower a)
  have c_le (p u) (hu : u ∈ Γ) (cost : p + u ∈ impliedBounds U) : c p.1 ≤ exp p.2 :=
    csInf_le ⟨0, lower _⟩ ⟨_, ⟨u, hu, cost⟩, rfl⟩
  have net (p : Classes K P × ℝ) (lt : c p.1 < exp p.2) : ∃ u ∈ Γ, p + u ∈ impliedBounds U := by
    have nonempty : (X p.1).Nonempty := (finite _).imp fun _ cost => ⟨0, zero_mem Γ, by simpa⟩
    obtain ⟨_, ⟨x, ⟨u, hu, cost⟩, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (nonempty.image _) lt
    exact ⟨u, hu, rel_mono cost le_rfl (by simpa using lt.le)⟩
  clear_value c
  have below (p) (hp : p ∈ U) : c p.1 ≤ exp p.2 :=
    c_le p 0 (zero_mem Γ) (by simpa using le_impliedBounds hp)
  have obeys : Obeys c := .of_lt nonneg fun p B hB rel lt => by
    obtain ⟨u, hu, moved⟩ := Γ.exists_forall_add_mem (fun _ => goods.trans le_impliedBounds) hB
      fun q hq => net q (lt q hq)
    exact c_le p u hu ((rel.add_right u).trans (Set.forall_mem_image.2 moved))
  have add_le (a b) : c (a + b) ≤ c a * c b := le_mul_of_forall_lt₀ fun x hx y hy => by
    obtain ⟨x, rfl⟩ := range_exp.ge ((nonneg a).trans_lt hx)
    obtain ⟨y, rfl⟩ := range_exp.ge ((nonneg b).trans_lt hy)
    obtain ⟨⟨u, hu, cost⟩, u', hu', cost'⟩ := And.intro (net (a, x) hx) (net (b, y) hy)
    simpa [exp_add] using c_le ((a, x) + (b, y)) _ (add_mem hu hu')
      (by simpa only [add_add_add_comm _ u] using add_mem cost cost')
  have apply_pin (u) (hu : u ∈ Γ) : c u.1 = exp u.2 :=
    (below u (goods hu)).antisymm <| le_of_forall_lt_exp (nonneg _) fun x lt => by
      obtain ⟨u', hu', cost : (u.1, x) + u' ∈ impliedBounds U⟩ := net (u.1, x) lt
      simpa using pinned _ (add_mem hu hu') _ cost
  have cancel (u) (hu : u ∈ Γ) (a) : c a * exp u.2 ≤ c (a + u.1) :=
    le_of_forall_lt_exp (nonneg _) fun x lt => by
      obtain ⟨u', hu', cost⟩ := net (a + u.1, x) lt
      have cancelled : (a, x - u.2) + (u + u') ∈ impliedBounds U := by
        simpa [← add_assoc, Prod.add_def] using cost
      simpa [exp_sub, le_div_iff₀ (exp_pos _)] using c_le _ _ (add_mem hu hu') cancelled
  exact ⟨c, ⟨obeys, add_le, apply_pin, cancel⟩, below, net⟩

namespace IsSubfunctional

variable {c : Classes K P → ℝ} (h : IsSubfunctional Γ c)
include h

theorem exists_le_pin {a y} (eq : c a = exp y) :
    ∃ c' ≤ c, IsSubfunctional (Γ ⊔ multiples (a, y)) c' := by
  let U : AddSubmonoid (Classes K P × ℝ) :=
    { carrier := {p | c p.1 ≤ exp p.2}
      zero_mem' := (h.apply_pin 0 (zero_mem Γ)).le
      add_mem' hp hq := (h.add_le ..).trans
        ((mul_le_mul hp hq (h.nonneg _) (exp_nonneg _)).trans_eq (exp_add ..).symm) }
  have closed {p} (rel : p ≼ U) : c p.1 ≤ exp p.2 := h.le_exp rel fun _ => id
  have pinned : ∀ v ∈ Γ ⊔ multiples (a, y), ∀ x, (v.1, x) ∈ impliedBounds U → v.2 ≤ x := by
    intro _ pin x cost
    obtain ⟨u, hu, _, ⟨n, rfl⟩, rfl⟩ := mem_sup.1 pin
    let r := (x - u.2 + y) / (n + 1)
    have cancelled : c (n • a) ≤ exp (x - u.2) := by
      grw [exp_sub, le_div_iff₀ (exp_pos _), h.le_add_pin u hu]
      simpa [add_comm u.1] using closed cost
    have power : (n + 1) • (a, r) ∈ U :=
      calc c ((n + 1) • a) ≤ exp (x - u.2 + y) := by
            grw [succ_nsmul, h.add_le, cancelled, eq, exp_add]
            exact h.nonneg a
        _ = exp ((n + 1) • r) := by simp [r, field]
    have root : y ≤ r := by simpa [eq] using closed (.of_nsmul n.succ_pos (rel_of_mem power))
    have total : u.2 + n * y ≤ x := by linarith [(le_div_iff₀ n.cast_add_one_pos).1 root]
    simpa using total
  obtain ⟨c', sub, below, -⟩ := exists_isSubfunctional
    (fun b => ⟨_, le_impliedBounds (le_exp_log (c b))⟩)
    (sup_le (h.apply_pin · · |>.le) (multiples_le.2 eq.le)) pinned
  exact ⟨c', fun b => le_of_forall_lt_exp (h.nonneg b) fun x lt => below (b, x) lt.le, sub⟩

theorem exists_functional : ∃ F : Functional K P, (∀ a, F a ≤ c a) ∧ Γ ≤ F.logGraph := by
  have closed : IsClosed {φ | IsSubfunctional Γ φ} := by
    simp only [isSubfunctional_iff, Set.ofPred_and, Set.ofPred_forall]
    refine isClosed_setOf_obeys.inter (.inter ?add_le (.inter ?apply_pin ?le_add_pin)) <;>
      repeat refine isClosed_iInter fun _ => ?_
    case apply_pin => exact isClosed_eq (by fun_prop) continuous_const
    all_goals exact isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨φ, le, minimal⟩ := ((isCompact_Icc (a := 0)).inter_right closed).exists_le_minimal
    (x := c) ⟨⟨h.nonneg, le_rfl⟩, h⟩
  have sub : IsSubfunctional Γ φ := minimal.prop.2
  have map_add (a b) : φ (a + b) = φ a * φ b := by
    refine (sub.add_le a b).antisymm ?_
    obtain zero | pos := (sub.nonneg b).eq_or_lt'
    · simp [zero, sub.nonneg]
    obtain ⟨ψ, lower, hψ⟩ := sub.exists_le_pin (exp_log pos).symm
    have old : IsSubfunctional Γ ψ := ⟨hψ.toObeys, hψ.add_le,
      (hψ.apply_pin · <| mem_sup_left ·), (hψ.le_add_pin · <| mem_sup_left ·)⟩
    obtain rfl : ψ = φ := lower.antisymm (minimal.le_of_le ⟨⟨hψ.nonneg, lower.trans le⟩, old⟩ lower)
    simpa [exp_log pos] using hψ.le_add_pin _ (mem_sup_right (mem_multiples _)) a
  have one : φ 0 = 1 := by simpa using sub.apply_pin 0 (zero_mem Γ)
  exact ⟨⟨⟨φ, one, map_add⟩, sub.toObeys⟩, le, sub.apply_pin⟩

end IsSubfunctional

variable (finite : ∀ a, ∃ x, (a, x) ∈ impliedBounds U)
include finite

theorem exists_forall_lt_mem_impliedBounds (goods : Γ ≤ U)
    (pinned : ∀ u ∈ Γ, ∀ x, (u.1, x) ∈ impliedBounds U → u.2 ≤ x) (s) :
    ∃ F : Functional K P, U ≤ F.logBounds ∧ Γ ≤ F.logGraph ∧
      ∀ y, F s < exp y → ∃ u ∈ Γ, (s, y) + u ∈ impliedBounds U := by
  obtain ⟨c, sub, below, net⟩ := exists_isSubfunctional finite goods pinned
  suffices ∃ F : Functional K P, (∀ a, F a ≤ c a) ∧ Γ ≤ F.logGraph ∧ c s ≤ F s from
    this.imp fun F ⟨le, value, largest⟩ => ⟨fun p hp => (le _).trans (below p hp), value,
      fun y lt => net (s, y) (largest.trans_lt lt)⟩
  obtain zero | pos := (sub.nonneg s).eq_or_lt'
  · exact sub.exists_functional.imp fun F ⟨le, value⟩ => ⟨le, value, zero.trans_le (F.nonneg s)⟩
  obtain ⟨c', lower, sub'⟩ := sub.exists_le_pin (exp_log pos).symm
  obtain ⟨F, le, value⟩ := sub'.exists_functional
  have largest : F s = c s := (value (mem_sup_right (mem_multiples _))).trans (exp_log pos)
  exact ⟨F, fun a => (le a).trans (lower a), le_sup_left.trans value, largest.ge⟩

theorem mem_impliedBounds_of_forall_lt (h : ∀ F : Functional K P, U ≤ F.logBounds → F a < exp x) :
    (a, x) ∈ impliedBounds U := by
  by_cases! consistent : ∀ y, (0, y) ∈ impliedBounds U → 0 ≤ y
  · obtain ⟨F, below, -, dual⟩ :=
      exists_forall_lt_mem_impliedBounds finite bot_le (by simpa using consistent) a
    simpa using dual x (h F below)
  obtain ⟨y, free, neg⟩ := consistent
  obtain ⟨z, cost⟩ := finite a
  obtain ⟨n, large⟩ := exists_lt_nsmul (neg_pos.2 neg) (z - x)
  exact rel_mono (add_mem cost (nsmul_mem free n)) (by simp) (by simp at large ⊢; linarith)

theorem Functional.exists_comp_le {O : Type} [CommRing O] [ValuedDomainWithHeight O]
    (F : Functional O V) (ι : Classes O V →+ Classes K P) {Γ} (graph : Γ ≤ F.logGraph)
    (goods : ∀ q ∈ F.logBounds, (ι q.1, q.2) ∈ U)
    (pins : ∀ u ∈ Γ, ∀ x, (ι u.1, x) ∈ impliedBounds U → u.2 ≤ x) (s) :
    ∃ G : Functional K P, U ≤ G.logBounds ∧ (∀ b, G (ι b) ≤ F b) ∧
      (∀ e, (∀ z, F e = exp z → (e, z) ∈ Γ) → G (ι e) = F e) ∧
      ∀ y, G s < exp y → ∃ u ∈ Γ, (s + ι u.1, y + u.2) ∈ impliedBounds U := by
  obtain ⟨G, below : ∀ q ∈ U, G q.1 ≤ exp q.2, pinned, dual⟩ :=
    exists_forall_lt_mem_impliedBounds finite (Γ := Γ.map (ι.prodMap (.id ℝ)))
      (Set.forall_mem_image.2 fun u hu => goods u (graph hu).le) (Set.forall_mem_image.2 pins) s
  have le (b) : G (ι b) ≤ F b :=
    le_of_forall_lt_exp (F.nonneg b) fun x lt => below (ι b, x) (goods (b, x) lt.le)
  have ge (e) (pin : ∀ z, F e = exp z → (e, z) ∈ Γ) : F e ≤ G (ι e) := by
    obtain zero | pos := (F.nonneg e).eq_or_lt'
    · exact zero.trans_le (G.nonneg _)
    have value : G (ι e) = exp (log (F e)) := @pinned (_, _) ⟨_, pin _ (exp_log pos).symm, rfl⟩
    rw [value, exp_log pos]
  exact ⟨G, below, le, fun e he => (le e).antisymm (ge e he),
    fun y lt => (Set.exists_mem_image.1 (dual y lt) :)⟩

end Tensor
