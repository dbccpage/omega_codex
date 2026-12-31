import Mathlib

/-!
# PFP I — discrete cochain retraction, primal/dual obstruction, and toy involutions

Condensed from ANA-050-PFP/001_pfp_discrete_cochain_retraction_and_toy_involutions
at omega_codex revision f6bf43bd44436e197fc65d27140421c6140bf361.
Manuscript v0.1.0 (2026-10-02); historical code baseline
c819bec432446dd3c9b1edf1583384cfe76c6c71 is earlier than the reviewed repairs.
Checked 2026-12-30 (Lean 4.35.0, Mathlib v4.35.0): the whole file compiles with no
`sorry`. `Graph.host_check_optimal` states the check the Rust host in `code/` performs,
`Graph.certificate_exists` proves every minimum has a certificate, and `Host` models the
five moves. The numerical regressions use `native_decide`, which trusts the compiler.
`Obligation` definitions preserve harder manuscript claims
as explicit work, not axioms. Finite replay receipts are historical evidence only.
AuthorityEffect: None. No proposal, certificate, hash, or adjudication grants live
execution authority. No general sign-problem, LP-runtime, or physics claim follows.

Compression map:
* Paper, study guide, quiz, worksheet, instructor key, demo 1 -> Graph, Regressions.
* Governor, native adapter and solver, their tests -> Governor and Boundary.
* Both YAML contracts, demo 2, certificate gate, historic Lean laws -> SignGate.
* Numerical display, exact Fock checker, both Fock tests -> C3.
* Live/archived debate, notebooks, JSONL files -> Evidence; original bytes in Git.
* Census files -> explicit axiom-audit requests; no claimed new replay.
-/

namespace SymbolGame001

/-! ## 0. Finite rational inequalities -/
namespace LP

/-- Farkas' lemma over ℚ (Bartl's induction on the number of inequalities). -/
theorem farkas {W : Type*} [AddCommGroup W] [Module ℚ W] : ∀ (n : ℕ) (A : Fin n → W →ₗ[ℚ] ℚ)
    (b : W →ₗ[ℚ] ℚ), (∀ x, (∀ i, A i x ≤ 0) → b x ≤ 0) →
    ∃ u : Fin n → ℚ, (∀ i, 0 ≤ u i) ∧ ∀ x, b x = ∑ i, u i * A i x := by
  intro n
  induction n with
  | zero =>
    intro A b h
    refine ⟨fun _ => 0, fun _ => le_rfl, fun x => ?_⟩
    have h1 := h x (fun i => i.elim0)
    have h2 := h (-x) (fun i => i.elim0)
    rw [map_neg] at h2
    simp; linarith
  | succ n ih =>
    intro A b h
    by_cases hc : ∀ x, (∀ i : Fin n, A i.castSucc x ≤ 0) → b x ≤ 0
    · obtain ⟨u, hu, hb⟩ := ih (fun i => A i.castSucc) b hc
      refine ⟨Fin.snoc u 0, fun i => ?_, fun x => ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simpa using hu j
      · rw [Fin.sum_univ_castSucc]; simpa using hb x
    · push Not at hc
      obtain ⟨x0, hx0, hb0⟩ := hc
      have ha : 0 < A (Fin.last n) x0 := by
        by_contra hn
        exact absurd (h x0 (fun i => Fin.lastCases (not_lt.mp hn) (fun j => hx0 j) i)) (not_le.mpr hb0)
      set k := (A (Fin.last n) x0)⁻¹ with hk
      have hkpos : 0 < k := inv_pos.mpr ha
      have hone : k * A (Fin.last n) x0 = 1 := inv_mul_cancel₀ ha.ne'
      obtain ⟨u, hu, hb⟩ := ih
        (fun i => A i.castSucc - (k * A i.castSucc x0) • A (Fin.last n))
        (b - (k * b x0) • A (Fin.last n)) (by
          intro x hx
          have hz := h (x - (A (Fin.last n) x * k) • x0) (fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · rw [map_sub, map_smul, smul_eq_mul, mul_assoc, hone, mul_one, sub_self]
            · have := hx j
              simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
              rw [map_sub, map_smul, smul_eq_mul]; nlinarith)
          rw [map_sub, map_smul, smul_eq_mul] at hz
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; nlinarith)
      refine ⟨Fin.snoc u (k * b x0 - ∑ i, u i * (k * A i.castSucc x0)), fun i => ?_, fun x => ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          have h1 : ∑ i, u i * (k * A i.castSucc x0) ≤ 0 :=
            Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hu i)
              (mul_nonpos_of_nonneg_of_nonpos hkpos.le (hx0 i)))
          have h2 := mul_pos hkpos hb0
          linarith
        · simpa using hu j
      · have hx := hb x
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib] at hx
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, sub_mul, Finset.sum_mul]
        have e : ∑ i, u i * (k * A i.castSucc x0 * A (Fin.last n) x)
            = ∑ i, u i * (k * A i.castSucc x0) * A (Fin.last n) x :=
          Finset.sum_congr rfl (fun i _ => by ring)
        rw [e] at hx
        linarith

/-- A finite system of rational inequalities either has a solution or has
nonnegative multipliers that contradict it. -/
theorem solvable_or_refuted {W ι : Type*} [AddCommGroup W] [Module ℚ W] [Fintype ι]
    (A : ι → W →ₗ[ℚ] ℚ) (β : ι → ℚ) :
    (∃ x, ∀ i, A i x ≤ β i) ∨
    ∃ u : ι → ℚ, (∀ i, 0 ≤ u i) ∧ (∀ x, ∑ i, u i * A i x = 0) ∧ ∑ i, u i * β i < 0 := by
  classical
  by_cases hs : ∃ x, ∀ i, A i x ≤ β i
  · exact Or.inl hs
  right
  push Not at hs
  let e := Fintype.equivFin ι
  let F : Fin (Fintype.card ι + 1) → (W × ℚ) →ₗ[ℚ] ℚ :=
    Fin.snoc (fun i => (A (e.symm i)).comp (LinearMap.fst ℚ W ℚ) - β (e.symm i) • LinearMap.snd ℚ W ℚ)
      (-(LinearMap.snd ℚ W ℚ))
  obtain ⟨u, hu, hb⟩ := farkas _ F (LinearMap.snd ℚ W ℚ) (by
    rintro ⟨x, t⟩ hx
    by_contra ht
    have ht : 0 < t := not_le.mp ht
    obtain ⟨i, hi⟩ := hs (t⁻¹ • x)
    have := hx (Fin.castSucc (e i))
    simp [F] at this
    rw [map_smul, smul_eq_mul] at hi
    have h3 : t * (t⁻¹ * A i x) ≤ t * β i := by rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]; linarith
    exact absurd (le_of_mul_le_mul_left h3 ht) (not_le.mpr hi))
  have key : ∀ x t, t = (∑ i, u (Fin.castSucc (e i)) * (A i x - β i * t)) - u (Fin.last _) * t := by
    intro x t
    have h := hb (x, t)
    rw [Fin.sum_univ_castSucc, ← e.sum_comp] at h
    simp [F] at h
    linarith
  refine ⟨fun i => u (Fin.castSucc (e i)), fun i => hu _, fun x => ?_, ?_⟩
  · have := key x 0; simp at this; exact this.symm
  · have := key 0 1
    simp at this
    have h0 := hu (Fin.last _)
    linarith

end LP

/-! ## 1. Exact graph repair: the mathematical kernel (PFP001-01 through 06)
All carriers and weights are supplied terms. `C² = 0` in this graph-only model;
cycle periods are not nonzero curvature on imaginary filled faces. -/

namespace Graph

universe u v
structure Terms (V : Type u) (E : Type v) where
  src : E → V
  dst : E → V
  weight : E → ℚ
  noLoop : ∀ e, src e ≠ dst e
  uniqueDirectedEdge : ∀ e f, src e = src f → dst e = dst f → e = f
  weight_pos : ∀ e, 0 < weight e

abbrev C0 (V : Type u) := V → ℚ
abbrev C1 (E : Type v) := E → ℚ
abbrev C2 := Empty → ℚ

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]

def B (g : Terms V E) (s : C0 V) : C1 E := fun e => s (g.dst e) - s (g.src e)
def residual (g : Terms V E) (c : C1 E) (s : C0 V) : C1 E := fun e => c e - B g s e
def weightedL1 (g : Terms V E) (r : C1 E) : ℚ := ∑ e, g.weight e * |r e|
def D (g : Terms V E) (c : C1 E) (s : C0 V) : ℚ := weightedL1 g (residual g c s)
def Exact (g : Terms V E) (c : C1 E) : Prop := ∃ s : C0 V, B g s = c
def Cohomologous (g : Terms V E) (c d : C1 E) : Prop := ∃ h : C0 V, d = c + B g h

/-- Attained quotient minimum. Do not use a fictitious `sInf` on incomplete ℚ. -/
def Phi (g : Terms V E) (c : C1 E) (q : ℚ) : Prop :=
  (∃ s : C0 V, D g c s = q) ∧ ∀ s : C0 V, q ≤ D g c s

theorem phi_unique (g : Terms V E) (c : C1 E) {p q : ℚ}
    (hp : Phi g c p) (hq : Phi g c q) : p = q := by
  obtain ⟨s, hs⟩ := hp.1
  obtain ⟨t, ht⟩ := hq.1
  have hpt := hp.2 t
  have hqs := hq.2 s
  rw [ht] at hpt; rw [hs] at hqs
  exact le_antisymm hpt hqs

theorem cost_nonneg (g : Terms V E) (c : C1 E) (s : C0 V) : 0 ≤ D g c s := by
  unfold D weightedL1
  exact Finset.sum_nonneg (fun e _ => mul_nonneg (le_of_lt (g.weight_pos e)) (abs_nonneg _))

theorem exact_zero_cost (g : Terms V E) (c : C1 E) (h : Exact g c) : Phi g c 0 := by
  obtain ⟨s, hs⟩ := h
  refine ⟨⟨s, ?_⟩, cost_nonneg g c⟩
  simp [D, weightedL1, residual, hs]

/-- PFP001-01 reverse: an attained zero cost forces every residual to vanish.
Proof obligation: positivity of each summand plus a finite sum equal to zero.
If a weight is zero, a nonzero residual can be invisible. -/
def ZeroCostExactnessObligation (g : Terms V E) : Prop := ∀ c s,
  D g c s = 0 → B g s = c

theorem zero_cost_exact (g : Terms V E) : ZeroCostExactnessObligation g := by
  classical
  intro c s hz
  funext e
  have hsum : g.weight e * |residual g c s e| ≤ D g c s := by
    unfold D weightedL1
    exact Finset.single_le_sum (f := fun f => g.weight f * |residual g c s f|)
      (fun f _ => mul_nonneg (le_of_lt (g.weight_pos f)) (abs_nonneg _)) (Finset.mem_univ e)
  rw [hz] at hsum
  have hzero : g.weight e * |residual g c s e| = 0 :=
    le_antisymm hsum (mul_nonneg (le_of_lt (g.weight_pos e)) (abs_nonneg _))
  have hr : |residual g c s e| = 0 := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt (g.weight_pos e))
  have hr' : c e - B g s e = 0 := abs_eq_zero.mp hr
  linarith

theorem phi_zero_iff_exact (g : Terms V E) (c : C1 E) :
    Phi g c 0 ↔ Exact g c := by
  constructor
  · rintro ⟨⟨s, hs⟩, _⟩
    exact ⟨s, zero_cost_exact g c s hs⟩
  · exact exact_zero_cost g c

theorem coboundary_shift_residual (g : Terms V E) (c : C1 E) (s h : C0 V) :
    residual g (c + B g h) (s + h) = residual g c s := by
  funext e; simp [residual, B, Pi.add_apply]; ring

theorem cost_shift (g : Terms V E) (c : C1 E) (s h : C0 V) :
    D g (c + B g h) (s + h) = D g c s := by
  unfold D; rw [coboundary_shift_residual]

/-- PFP001-02: shifting data by a coboundary preserves the entire attainable
cost set; a CUT changes s while fixing c, so cannot change this minimum. -/
theorem phi_shift (g : Terms V E) (c : C1 E) (h : C0 V) (q : ℚ) :
    Phi g c q → Phi g (c + B g h) q := by
  rintro ⟨⟨s, hs⟩, lower⟩
  refine ⟨⟨s+h, (cost_shift g c s h).trans hs⟩, ?_⟩
  intro t
  have ht : t - h + h = t := sub_add_cancel t h
  calc
    q ≤ D g c (t-h) := lower (t-h)
    _ = D g (c + B g h) (t-h+h) := (cost_shift g c (t-h) h).symm
    _ = D g (c + B g h) t := by rw [ht]

theorem phi_shift_iff (g : Terms V E) (c : C1 E) (h : C0 V) (q : ℚ) :
    Phi g c q ↔ Phi g (c + B g h) q := by
  constructor
  · exact phi_shift g c h q
  · intro hp
    have shifted := phi_shift g (c+B g h) (-h) q hp
    have hcancel : c + B g h + B g (-h) = c := by
      funext e; simp [B, Pi.add_apply, Pi.neg_apply]; ring
    simpa only [hcancel] using shifted

/-- Report replacement is not a CUT: it defines different data exact by construction. -/
theorem replaced_reports_exact (g : Terms V E) (s : C0 V) : Exact g (B g s) := ⟨s, rfl⟩

def dot (c y : C1 E) : ℚ := ∑ e, c e * y e
def balance [DecidableEq V] (g : Terms V E) (y : C1 E) (v : V) : ℚ :=
  (∑ e, if g.dst e = v then y e else 0) - (∑ e, if g.src e = v then y e else 0)

/-- Equivalent to Bᵀ y=0; annihilator formulation makes weak duality direct. -/
def Balanced (g : Terms V E) (y : C1 E) : Prop := ∀ s : C0 V, dot (B g s) y = 0
def DualFeasible (g : Terms V E) (y : C1 E) : Prop :=
  Balanced g y ∧ ∀ e, |y e| ≤ g.weight e
def BalanceBridgeObligation [DecidableEq V] (g : Terms V E) : Prop :=
  ∀ y, Balanced g y ↔ ∀ v, balance g y v = 0

theorem dual_residual_identity (g : Terms V E) (c : C1 E) (s : C0 V) (y : C1 E)
    (hy : Balanced g y) : dot (residual g c s) y = dot c y := by
  simp only [dot, residual, sub_mul, Finset.sum_sub_distrib]
  have h := hy s
  unfold dot at h
  rw [h, sub_zero]

/-- PFP001-03 weak duality: no call to LP strong duality is needed to verify a pair. -/
theorem weak_duality (g : Terms V E) (c y : C1 E) (s : C0 V)
    (hy : DualFeasible g y) : dot c y ≤ D g c s := by
  rw [← dual_residual_identity g c s y hy.1]
  unfold dot D weightedL1
  apply Finset.sum_le_sum
  intro e _
  calc
    residual g c s e * y e ≤ |residual g c s e * y e| := le_abs_self _
    _ = |residual g c s e| * |y e| := abs_mul _ _
    _ ≤ |residual g c s e| * g.weight e := mul_le_mul_of_nonneg_left (hy.2 e) (abs_nonneg _)
    _ = g.weight e * |residual g c s e| := mul_comm _ _

theorem dot_B_eq_sum_balance [DecidableEq V] (g : Terms V E) (y : C1 E) (s : C0 V) :
    dot (B g s) y = ∑ v, s v * balance g y v := by
  unfold dot B balance
  simp only [mul_sub, Finset.mul_sum, mul_ite, mul_zero, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun v e => if g.src e = v then s v * y e else 0)]
  simp [Finset.sum_ite_eq, sub_mul, Finset.sum_sub_distrib]

/-- The vertex-by-vertex check the Rust host performs (`check_dual`) is the
annihilator condition `weak_duality` assumes. -/
theorem balance_bridge [DecidableEq V] (g : Terms V E) : BalanceBridgeObligation g := by
  intro y
  constructor
  · intro hy v
    have h := hy (Pi.single v 1)
    rw [dot_B_eq_sum_balance] at h
    simpa [Pi.single_apply, Finset.sum_ite_eq'] using h
  · intro hy s
    rw [dot_B_eq_sum_balance]
    exact Finset.sum_eq_zero (fun v _ => by rw [hy v, mul_zero])

/-- The host's three checks and a zero gap establish the minimum. -/
theorem host_check_optimal [DecidableEq V] (g : Terms V E) (c y : C1 E) (x : C0 V)
    (hbal : ∀ v, balance g y v = 0) (hcap : ∀ e, |y e| ≤ g.weight e)
    (hgap : dot (residual g c x) y = D g c x) : Phi g c (D g c x) := by
  have hy : DualFeasible g y := ⟨(balance_bridge g y).2 hbal, hcap⟩
  refine ⟨⟨x, rfl⟩, fun s => ?_⟩
  rw [← hgap, dual_residual_identity g c x y hy.1]
  exact weak_duality g c y s hy

structure Certificate (g : Terms V E) (c : C1 E) where
  primal : C0 V
  dual : C1 E
  feasible : DualFeasible g dual
  gap_zero : D g c primal = dot c dual

theorem Certificate.optimal {g : Terms V E} {c : C1 E} (cert : Certificate g c) :
    Phi g c (dot c cert.dual) :=
  ⟨⟨cert.primal, cert.gap_zero⟩, fun s => weak_duality g c cert.dual s cert.feasible⟩

/-- PFP001-03, general LP existence and strong duality; proved below as `certificate_exists`.
The historical proof outline was:
Fix one vertex per connected component; split free potential and residual variables,
Bs+r⁺-r⁻=c, r⁺,r⁻≥0, minimize w·(r⁺+r⁻). Rational feasible bounded LP
has a rational optimum. Dual optimum satisfies balance/capacity; on every nonzero
residual the maximizing y_e equals w_e sign(r_e). Strict capacity slack forces zero residual. -/
def RationalLPObligation (g : Terms V E) : Prop := ∀ c : C1 E, Nonempty (Certificate g c)

/-- Strong duality for this problem: every claim vector has optimal vertex values
together with a dual certificate the host accepts. Primal and dual are found at
once, as a solution of one finite system of rational inequalities; Farkas
multipliers against that system would contradict weak duality. -/
theorem certificate_exists (g : Terms V E) : RationalLPObligation g := by
  classical
  intro c
  let up : E → (C0 V × C1 E × C1 E) →ₗ[ℚ] ℚ := fun e =>
    { toFun := fun ξ => -(B g ξ.1 e) - ξ.2.1 e
      map_add' := by intro a b; simp [B]; ring
      map_smul' := by intro a b; simp [B]; ring }
  let dn : E → (C0 V × C1 E × C1 E) →ₗ[ℚ] ℚ := fun e =>
    { toFun := fun ξ => B g ξ.1 e - ξ.2.1 e
      map_add' := by intro a b; simp [B]; ring
      map_smul' := by intro a b; simp [B]; ring }
  let yv : E → (C0 V × C1 E × C1 E) →ₗ[ℚ] ℚ := fun e =>
    { toFun := fun ξ => ξ.2.2 e
      map_add' := by intro a b; simp
      map_smul' := by intro a b; simp }
  let bal : V → (C0 V × C1 E × C1 E) →ₗ[ℚ] ℚ := fun v =>
    { toFun := fun ξ => balance g ξ.2.2 v
      map_add' := by
        intro a b
        simp only [balance, Prod.snd_add, Pi.add_apply]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun e _ => by split_ifs <;> ring)
      map_smul' := by
        intro a b
        simp only [balance, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun e _ => by split_ifs <;> ring) }
  let gap : (C0 V × C1 E × C1 E) →ₗ[ℚ] ℚ :=
    { toFun := fun ξ => ∑ e, (g.weight e * ξ.2.1 e - c e * ξ.2.2 e)
      map_add' := by
        intro a b
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun e _ => by simp; ring)
      map_smul' := by
        intro a b
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun e _ => by simp; ring) }
  let A : (E ⊕ E) ⊕ (E ⊕ E) ⊕ (V ⊕ V) ⊕ Unit → (C0 V × C1 E × C1 E) →ₗ[ℚ] ℚ :=
    Sum.elim (Sum.elim up dn) (Sum.elim (Sum.elim yv (fun e => -yv e))
      (Sum.elim (Sum.elim bal (fun v => -bal v)) (fun _ => gap)))
  let β : (E ⊕ E) ⊕ (E ⊕ E) ⊕ (V ⊕ V) ⊕ Unit → ℚ :=
    Sum.elim (Sum.elim (fun e => -c e) c) (Sum.elim (Sum.elim g.weight g.weight)
      (Sum.elim (Sum.elim (fun _ => 0) (fun _ => 0)) (fun _ => 0)))
  rcases LP.solvable_or_refuted A β with ⟨⟨x, s, y⟩, h⟩ | ⟨u, hu, hzero, hneg⟩
  · have h1 : ∀ e, -(B g x e) - s e ≤ -c e := fun e => h (.inl (.inl e))
    have h2 : ∀ e, B g x e - s e ≤ c e := fun e => h (.inl (.inr e))
    have h3 : ∀ e, y e ≤ g.weight e := fun e => h (.inr (.inl (.inl e)))
    have h4 : ∀ e, -y e ≤ g.weight e := fun e => h (.inr (.inl (.inr e)))
    have h5 : ∀ v, balance g y v ≤ 0 := fun v => h (.inr (.inr (.inl (.inl v))))
    have h6 : ∀ v, -balance g y v ≤ 0 := fun v => h (.inr (.inr (.inl (.inr v))))
    have h7 : ∑ e, (g.weight e * s e - c e * y e) ≤ 0 := h (.inr (.inr (.inr ())))
    have hy : DualFeasible g y :=
      ⟨(balance_bridge g y).2 (fun v => le_antisymm (h5 v) (by linarith [h6 v])),
        fun e => abs_le.mpr ⟨by linarith [h4 e], h3 e⟩⟩
    refine ⟨⟨x, y, hy, le_antisymm ?_ (weak_duality g c y x hy)⟩⟩
    have hs : D g c x ≤ ∑ e, g.weight e * s e := by
      unfold D weightedL1
      refine Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left ?_ (g.weight_pos e).le)
      unfold residual
      exact abs_le.mpr ⟨by linarith [h2 e], by linarith [h1 e]⟩
    rw [Finset.sum_sub_distrib] at h7
    unfold dot; linarith
  · exfalso
    let l1 : E → ℚ := fun e => u (.inl (.inl e))
    let l2 : E → ℚ := fun e => u (.inl (.inr e))
    let m1 : E → ℚ := fun e => u (.inr (.inl (.inl e)))
    let m2 : E → ℚ := fun e => u (.inr (.inl (.inr e)))
    let p1 : V → ℚ := fun v => u (.inr (.inr (.inl (.inl v))))
    let p2 : V → ℚ := fun v => u (.inr (.inr (.inl (.inr v))))
    let τ : ℚ := u (.inr (.inr (.inr ())))
    have hτ : 0 ≤ τ := hu _
    have hz : ∀ (x : C0 V) (s y : C1 E), (∑ e, l1 e * (-(B g x e) - s e) + ∑ e, l2 e * (B g x e - s e))
        + ((∑ e, m1 e * y e + ∑ e, m2 e * -y e)
        + ((∑ v, p1 v * balance g y v + ∑ v, p2 v * -balance g y v)
        + τ * ∑ e, (g.weight e * s e - c e * y e))) = 0 := by
      intro x s y
      have h := hzero (x, s, y)
      simpa [Fintype.sum_sum_type, A, up, dn, yv, bal, gap, l1, l2, m1, m2, p1, p2, τ] using h
    have hb : (∑ e, l1 e * -c e + ∑ e, l2 e * c e)
        + (∑ e, m1 e * g.weight e + ∑ e, m2 e * g.weight e) < 0 := by
      simpa [Fintype.sum_sum_type, β, l1, l2, m1, m2] using hneg
    let z : C1 E := fun e => l1 e - l2 e
    let p : C0 V := fun v => p1 v - p2 v
    have hzbal : Balanced g z := by
      intro x
      have h := hz x 0 0
      simp [balance] at h
      unfold dot
      have e1 : ∑ e, B g x e * z e = -(-∑ e, l1 e * B g x e + ∑ e, l2 e * B g x e) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun e _ => by simp only [z]; ring)
      rw [e1, h, neg_zero]
    have hcap : ∀ e, l1 e + l2 e = τ * g.weight e := by
      intro e
      have h := hz 0 (Pi.single e 1) 0
      simp [balance, B, Pi.single_apply] at h
      linarith
    have hm : ∀ e, m1 e - m2 e = τ * c e - B g p e := by
      intro e
      have h := hz 0 0 (Pi.single e 1)
      have hp : ∑ v, p1 v * balance g (Pi.single e 1) v + ∑ v, p2 v * -balance g (Pi.single e 1) v
          = B g p e := by
        have := dot_B_eq_sum_balance g (Pi.single e 1) p
        simp only [dot, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true] at this
        rw [this, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun v _ => by simp only [p]; ring)
      rw [hp] at h
      simp [B, Pi.single_apply] at h
      simp only [B]
      linarith
    have hl1 : ∀ e, 0 ≤ l1 e := fun e => hu _
    have hl2 : ∀ e, 0 ≤ l2 e := fun e => hu _
    have hm1 : ∀ e, 0 ≤ m1 e := fun e => hu _
    have hm2 : ∀ e, 0 ≤ m2 e := fun e => hu _
    have hzcap : ∀ e, |z e| ≤ τ * g.weight e := fun e =>
      abs_le.mpr ⟨by simp only [z]; linarith [hcap e, hl1 e], by simp only [z]; linarith [hcap e, hl2 e]⟩
    let M : ℚ := ∑ e, (m1 e + m2 e) * g.weight e
    have hM : 0 ≤ M := Finset.sum_nonneg (fun e _ =>
      mul_nonneg (add_nonneg (hm1 e) (hm2 e)) (g.weight_pos e).le)
    have hlt : M < dot c z := by
      have e1 : dot c z = -(∑ e, l1 e * -c e + ∑ e, l2 e * c e) := by
        unfold dot
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun e _ => by simp only [z]; ring)
      have e2 : M = ∑ e, m1 e * g.weight e + ∑ e, m2 e * g.weight e := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun e _ => by ring)
      rw [e1, e2]; linarith
    have hle : τ * dot c z ≤ τ * M := by
      have e1 : τ * dot c z = ∑ e, (m1 e - m2 e) * z e := by
        have hb0 := hzbal p
        unfold dot at hb0 ⊢
        rw [Finset.mul_sum, ← sub_zero (∑ e, τ * (c e * z e)), ← hb0, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun e _ => by rw [hm e]; ring)
      rw [e1, Finset.mul_sum]
      refine Finset.sum_le_sum (fun e _ => ?_)
      calc (m1 e - m2 e) * z e ≤ |(m1 e - m2 e) * z e| := le_abs_self _
        _ = |m1 e - m2 e| * |z e| := abs_mul _ _
        _ ≤ (m1 e + m2 e) * (τ * g.weight e) :=
            mul_le_mul (abs_le.mpr ⟨by linarith [hm1 e], by linarith [hm2 e]⟩) (hzcap e)
              (abs_nonneg _) (add_nonneg (hm1 e) (hm2 e))
        _ = τ * ((m1 e + m2 e) * g.weight e) := by ring
    rcases hτ.eq_or_lt with h0 | hpos
    · have : dot c z = 0 := by
        unfold dot
        refine Finset.sum_eq_zero (fun e _ => ?_)
        have := hzcap e
        rw [← h0, zero_mul] at this
        rw [abs_nonpos_iff.mp this, mul_zero]
      linarith
    · exact absurd (le_of_mul_le_mul_left hle hpos) (not_le.mpr hlt)

/-- The minimum exists in ℚ and is unique. -/
theorem phi_exists_unique (g : Terms V E) (c : C1 E) : ∃! q, Phi g c q := by
  obtain ⟨cert⟩ := certificate_exists g c
  exact ⟨_, cert.optimal, fun _ h => phi_unique g c h cert.optimal⟩

noncomputable def Support (r : C1 E) : Finset E := by
  classical exact Finset.univ.filter (fun e => r e ≠ 0)
def OnSupportCost (g : Terms V E) (S : Finset E) (z : C1 E) : ℚ := ∑ e ∈ S, g.weight e * |z e|
def WeightedNSP [DecidableEq E] (g : Terms V E) (S : Finset E) : Prop := ∀ h : C0 V,
  B g h ≠ 0 → OnSupportCost g S (B g h) < OnSupportCost g (Finset.univ \ S) (B g h)

/-- PFP001-05: existence of SOME sparse optimum, with cycle rank |E|-rank B.
Basic feasible solution of the residual-coset LP has ≤ rank(coset constraints)
nonzero split coordinates; positive weights preclude both signs on a coordinate.
This is neither a bound on every optimum nor a bound on optimal-face dimension. -/
def incidence (g : Terms V E) : C0 V →ₗ[ℚ] C1 E where
  toFun := B g
  map_add' := by intro a b; funext e; simp [B, Pi.add_apply]; ring
  map_smul' := by intro a b; funext e; simp [B, Pi.smul_apply]; ring
noncomputable def cycleRank (g : Terms V E) : ℕ := Fintype.card E - Module.finrank ℚ (LinearMap.range (incidence g))
def SparseOptimumObligation (g : Terms V E) (c : C1 E) : Prop :=
  ∃ s, Phi g c (D g c s) ∧ (Support (residual g c s)).card ≤ cycleRank g

/-- PFP001-06: the weighted null-space condition suffices for residual uniqueness.
For z=B h ≠0, triangle inequality gives ||r+z||≥||r||-cost_S(z)+cost_Sᶜ(z)>||r||.
Potential uniqueness is only modulo constants per connected component.
Failure of the sufficient condition is not a nonuniqueness certificate. -/
def NSPUniquenessObligation [DecidableEq E] (g : Terms V E) (c : C1 E) (s : C0 V) : Prop :=
  WeightedNSP g (Support (residual g c s)) →
  ∀ t, residual g c t ≠ residual g c s → D g c s < D g c t

theorem nsp_unique [DecidableEq E] (g : Terms V E) (c : C1 E) (s : C0 V) :
    NSPUniquenessObligation g c s := by
  classical
  intro hnsp t hne
  have hdiff : ∀ e, residual g c t e = residual g c s e + B g (s - t) e := by
    intro e; simp [residual, B, Pi.sub_apply]; ring
  have hB : B g (s - t) ≠ 0 := fun h0 => hne (by funext e; rw [hdiff e, h0]; simp)
  have hlt := hnsp (s - t) hB
  set S := Support (residual g c s) with hS
  unfold OnSupportCost at hlt
  unfold D weightedL1
  rw [← Finset.sum_sdiff (Finset.subset_univ S), ← Finset.sum_sdiff (Finset.subset_univ S)]
  have hout : ∀ e ∈ Finset.univ \ S, residual g c s e = 0 := by
    intro e he
    by_contra h
    exact (Finset.mem_sdiff.mp he).2 (by simp [hS, Support, h])
  have h1 : ∑ e ∈ Finset.univ \ S, g.weight e * |residual g c s e| = 0 :=
    Finset.sum_eq_zero (fun e he => by rw [hout e he]; simp)
  have h2 : ∑ e ∈ Finset.univ \ S, g.weight e * |residual g c t e|
      = ∑ e ∈ Finset.univ \ S, g.weight e * |B g (s - t) e| :=
    Finset.sum_congr rfl (fun e he => by rw [hdiff e, hout e he, zero_add])
  have h3 : ∑ e ∈ S, g.weight e * |residual g c s e| - ∑ e ∈ S, g.weight e * |B g (s - t) e|
      ≤ ∑ e ∈ S, g.weight e * |residual g c t e| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun e _ => ?_)
    rw [← mul_sub, hdiff e]
    refine mul_le_mul_of_nonneg_left ?_ (g.weight_pos e).le
    have := abs_sub_abs_le_abs_sub (residual g c s e) (-(B g (s - t) e))
    rwa [abs_neg, sub_neg_eq_add] at this
  rw [h1, h2]; linarith

/-! ## 2. Cycle formula and precise regression examples (PFP001-04, 05, 06) -/
def cycleSrc (n : ℕ) (e : Fin n) := e
def cycleDst (n : ℕ) (e : Fin n) : Fin n := ⟨(e.val+1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) e.isLt)⟩
def cyclePeriod {n : ℕ} (c : Fin n → ℚ) : ℚ := ∑ e, c e

/-- On a consistently oriented n-cycle, telesection gives Σ r = Σ c. Put the entire
period h on an edge of minimum penalty ρ and integrate c-r by partial sums.
Uniform/tied weights allow same-sign residual splits; unique cheapest edge with
h≠0 forces a unique fitted edge vector, modulo constants in s. -/
def DirectedCycleFormulaObligation {n : ℕ} (g : Terms (Fin n) (Fin n)) : Prop :=
  3 ≤ n → (∀ e, g.src e = cycleSrc n e ∧ g.dst e = cycleDst n e) →
  ∀ c (j : Fin n), (∀ e, g.weight j ≤ g.weight e) →
    Phi g c (g.weight j * |cyclePeriod c|)

namespace Regressions
abbrev Q3 := Fin 3 → ℚ
def triangleD (w c s : Q3) : ℚ :=
  w 0 * |c 0 - (s 1-s 0)| + w 1 * |c 1-(s 2-s 1)| + w 2 * |c 2-(s 0-s 2)|
def triReports : Q3 := ![1,1,1]
def triWeights : Q3 := ![1,2,3]
def triZero : Q3 := ![0,0,0]
def triBest : Q3 := ![0,-2,-1]
def triDual : Q3 := ![1,1,1]
def triGraph : Terms (Fin 3) (Fin 3) where
  src := cycleSrc 3
  dst := cycleDst 3
  weight := triWeights
  noLoop := by intro e; fin_cases e <;> decide
  uniqueDirectedEdge := by intro e f h _; exact h
  weight_pos := by intro e; fin_cases e <;> decide
theorem triangle_values : triangleD triWeights triReports triZero = 6 ∧
    triangleD triWeights triReports triBest = 3 ∧ (∑ e, triReports e * triDual e) = 3 := by
  native_decide

theorem triangle_lower_bound (s : Q3) : 3 ≤ triangleD triWeights triReports s := by
  simp [triangleD, triWeights, triReports]
  have h0 := le_abs_self (1 - (s 1 - s 0))
  have h1 := le_abs_self (1 - (s 2 - s 1))
  have h2 := le_abs_self (1 - (s 0 - s 2))
  have n1 := abs_nonneg (1 - (s 2 - s 1))
  have n2 := abs_nonneg (1 - (s 0 - s 2))
  linarith

def triangleCertificate : Certificate triGraph triReports where
  primal := triBest
  dual := triDual
  feasible := by
    constructor
    · intro s; simp [dot, B, triGraph, triDual, cycleSrc, cycleDst, Fin.sum_univ_three]
    · intro e; fin_cases e <;> decide
  gap_zero := by native_decide

theorem triangle_minimum : Phi triGraph triReports 3 := by
  have h := triangleCertificate.optimal
  have v : dot triReports triangleCertificate.dual = 3 := by native_decide
  rw [v] at h
  exact h

theorem changed_report_exact : triangleD triWeights ![1,1,-2] ![0,1,2] = 0 := by native_decide
theorem shifted_example : triangleD triWeights ![-2,7,-2] ![2,-3,4] = 3 := by native_decide
theorem notebook_triangle : triangleD ![1,2,2] ![1,2,2] triZero = 9 ∧
    triangleD ![1,2,2] ![1,2,2] ![0,-4,-2] = 5 := by native_decide
theorem fractional_truncation : triangleD ![1,2,2] ![1,(1/2 : ℚ),2] ![0,-5/2,-2] = 7/2 ∧
    triangleD ![1,2,2] ![1,(1/2 : ℚ),2] ![0,-2,-2] = 4 := by native_decide
theorem tied_three_optima : triangleD ![1,1,1] triReports triBest = 3 ∧
    triangleD ![1,1,1] triReports ![0,1,-1] = 3 ∧ triangleD ![1,1,1] triReports triZero = 3 := by native_decide
theorem uniform_two_counterfeit : triangleD ![2,2,2] triReports triBest = 6 := by native_decide

def fourCycleD (s : Fin 4 → ℚ) : ℚ :=
  7*|4-(s 1-s 0)| + 3*|-2-(s 2-s 1)| + 9*|5-(s 3-s 2)| + 5*|1-(s 0-s 3)|
/-! Instructor four-cycle: reports (4,-2,5,1), minimum penalty 3 at second edge,
weights (7,3,9,5), potential (0,4,-6,-1), residual (0,8,0,0), constant dual 3, min 24. -/
theorem four_cycle_witness : fourCycleD ![0,4,-6,-1] = 24 := by native_decide

/-! Final challenge A, K4 in edge order ab,ac,ad,bc,bd,cd:
c=(1,-1,0,0,0,0), w=1, s=0, y=(1,-1,0,1/2,1/2,-1/2).
Balance and capacity hold; both objectives 2. Strict slack on ad,bc,bd,cd forces
zero residual and hence constant s; after fixing a=0, unique optimum. But
z=B(1,0,0,0)=(-1,-1,-1,0,0,0), cost_S=2 > cost_Sᶜ=1: NSP fails.
This is the countermodel to "failure of sufficient NSP implies nonuniqueness". -/
def k4Reports : Fin 6 → ℚ := ![1,-1,0,0,0,0]
def k4Dual : Fin 6 → ℚ := ![1,-1,0,1/2,1/2,-1/2]
theorem k4_objectives : (∑ e, |k4Reports e|) = 2 ∧ (∑ e, k4Reports e * k4Dual e) = 2 := by native_decide
/-! Degenerate multicycle regression: vertices 0..3, edges (01,03,12,13,23),
w=(1,1,3,1,2), c=(2,2,1,0,-2), minimum 2. Fake dual (-2,2,-2,0,-2)
is invalid (capacity/balance). The grid control exhausts c in {-1/2,0,1/2}³
and independent potentials b,c ∈ {-3/2,-1,-1/2,0,1/2,1,3/2} with isolated vertex.
Negative controls: omitted/foreign edge, duplicate vertices/edges, self loop,
zero penalty, leaking dual (1,2,0) matching objective 3, overcapacity dual (2,2,2)
matching cost 6. All are refusal cases, not certificates. -/
end Regressions

end Graph

/-! ## 2b. The five moves as a transition system
A model of the Rust host in `code/src/domain/game.rs`, over ℚ. `none` is a
refusal. It omits digests, proposer names and size limits. The Rust code is
tested against the same definitions, not proved to refine this model. -/
namespace Host
open Graph
universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]

inductive Move (V : Type u) (E : Type v) where
  | cut (x : V → ℚ) | verifyZero | verifyDual (y : E → ℚ) | retract (event : ℕ) | assert (e : E) (claim : ℚ)

structure State (V : Type u) where
  values : V → ℚ
  /-- The vertex values before each event, oldest first. -/
  past : List (V → ℚ)
  minimum : Option ℚ

open Classical in
/-- Record an event that leads to `x`. Defect zero is always the minimum. -/
noncomputable def record (g : Terms V E) (c : C1 E) (s : State V) (x : V → ℚ) (m : Option ℚ) : State V :=
  ⟨x, s.past ++ [s.values], if D g c x = 0 then some 0 else m⟩

open Classical in
noncomputable def step (g : Terms V E) (c : C1 E) (s : State V) : Move V E → Option (State V)
  | .cut x => if x ≠ s.values ∧ D g c x ≤ D g c s.values then some (record g c s x s.minimum) else none
  | .verifyZero => if D g c s.values = 0 then some (record g c s s.values s.minimum) else none
  | .verifyDual y =>
      if (∀ v, balance g y v = 0) ∧ (∀ e, |y e| ≤ g.weight e) ∧
          dot (residual g c s.values) y = D g c s.values
      then some (record g c s s.values (some (D g c s.values))) else none
  | .retract i => (s.past[i]?).map fun x => record g c s x s.minimum
  | .assert _ _ => none

/-- A refused move leaves the state as it was. -/
noncomputable def next (g : Terms V E) (c : C1 E) (s : State V) (m : Move V E) : State V :=
  (step g c s m).getD s

open Classical in
noncomputable def genesis (g : Terms V E) (c : C1 E) : State V :=
  ⟨0, [], if D g c 0 = 0 then some 0 else none⟩

noncomputable def run (g : Terms V E) (c : C1 E) (ms : List (Move V E)) : State V :=
  ms.foldl (next g c) (genesis g c)

def Sound (g : Terms V E) (c : C1 E) (s : State V) : Prop := ∀ q, s.minimum = some q → Phi g c q

theorem assert_refused (g : Terms V E) (c : C1 E) (s : State V) (e : E) (q : ℚ) :
    step g c s (.assert e q) = none := rfl

theorem cut_not_worse (g : Terms V E) (c : C1 E) (s t : State V) (x : V → ℚ)
    (h : step g c s (.cut x) = some t) : D g c t.values ≤ D g c s.values := by
  simp only [step] at h
  split_ifs at h with hx
  cases h; exact hx.2

/-- Every accepted move, retraction included, only appends to the history. -/
theorem history_kept (g : Terms V E) (c : C1 E) (s t : State V) (m : Move V E)
    (h : step g c s m = some t) : t.past = s.past ++ [s.values] := by
  cases m <;> simp only [step] at h
  case cut => split_ifs at h; cases h; rfl
  case verifyZero => split_ifs at h; cases h; rfl
  case verifyDual => split_ifs at h; cases h; rfl
  case retract => obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.mp h; rw [← hx]; rfl
  case assert => cases h

theorem record_sound (g : Terms V E) (c : C1 E) (s : State V) (x : V → ℚ) (m : Option ℚ)
    (h : ∀ q, m = some q → Phi g c q) : Sound g c (record g c s x m) := by
  intro q hq
  simp only [record] at hq
  split_ifs at hq with hx
  · cases hq; exact ⟨⟨x, hx⟩, cost_nonneg g c⟩
  · exact h q hq

open Classical in
theorem next_sound (g : Terms V E) (c : C1 E) (s : State V) (m : Move V E) (hs : Sound g c s) :
    Sound g c (next g c s m) := by
  unfold next
  cases m <;> simp only [step]
  case cut => split_ifs; exacts [record_sound g c s _ _ hs, hs]
  case verifyZero => split_ifs; exacts [record_sound g c s _ _ hs, hs]
  case verifyDual y =>
    split_ifs with h
    · exact record_sound g c s _ _ (fun q hq => by
        cases hq; exact host_check_optimal g c y s.values h.1 h.2.1 h.2.2)
    · exact hs
  case retract i =>
    cases s.past[i]? with
    | none => exact hs
    | some x => exact record_sound g c s x _ hs
  case assert => exact hs

/-- After any moves whatever, accepted or refused, a recorded minimum is the
true minimum of the problem. -/
theorem run_sound (g : Terms V E) (c : C1 E) (ms : List (Move V E)) : Sound g c (run g c ms) := by
  unfold run
  have base : Sound g c (genesis g c) := by
    intro q hq
    simp only [genesis] at hq
    split_ifs at hq with h
    cases hq; exact ⟨⟨0, h⟩, cost_nonneg g c⟩
  generalize genesis g c = s at base
  induction ms generalizing s with
  | nil => exact base
  | cons m ms ih => exact ih _ (next_sound g c s m base)

open Classical in
/-- Every problem is decided by at most two accepted moves: a cut to an optimum
and its certificate. This is existence only; it does not say how to find them. -/
theorem two_moves_decide (g : Terms V E) (c : C1 E) :
    ∃ x y q, (run g c [.cut x, .verifyDual y]).minimum = some q ∧
      D g c (run g c [.cut x, .verifyDual y]).values = q ∧ Phi g c q := by
  obtain ⟨cert⟩ := certificate_exists g c
  have hopt := cert.optimal
  have hval : (next g c (genesis g c) (.cut cert.primal)).values = cert.primal := by
    simp only [next, step]
    split_ifs with h
    · rfl
    · have h2 : D g c cert.primal ≤ D g c (genesis g c).values := by
        rw [cert.gap_zero]; exact hopt.2 _
      by_contra hne
      exact h ⟨fun he => hne (by simpa using he.symm), h2⟩
  have hs : ∀ s : State V, s.values = cert.primal →
      (next g c s (.verifyDual cert.dual)).minimum = some (D g c cert.primal) ∧
      (next g c s (.verifyDual cert.dual)).values = cert.primal := by
    intro s hv
    have hcheck : (∀ v, balance g cert.dual v = 0) ∧ (∀ e, |cert.dual e| ≤ g.weight e) ∧
        dot (residual g c s.values) cert.dual = D g c s.values :=
      ⟨(balance_bridge g cert.dual).1 cert.feasible.1, cert.feasible.2, by
        rw [hv, dual_residual_identity g c cert.primal cert.dual cert.feasible.1, cert.gap_zero]⟩
    have hstep : next g c s (.verifyDual cert.dual) =
        record g c s s.values (some (D g c s.values)) := by
      unfold next
      rw [show step g c s (.verifyDual cert.dual) = some _ from ite_eq_left hcheck, Option.getD_some]
    rw [hstep]
    refine ⟨?_, hv⟩
    simp only [record, hv]
    split_ifs with h0
    · rw [h0]
    · rfl
  obtain ⟨h1, h2⟩ := hs _ hval
  refine ⟨cert.primal, cert.dual, D g c cert.primal, h1, ?_, by rw [cert.gap_zero]; exact hopt⟩
  exact congrArg (D g c) h2

end Host

/-! ## 3. Proposal versus certificate, retraction, and boundary custody (PFP001-07–09) -/
inductive AuthorityEffect where | none deriving DecidableEq, Repr
structure PacketEnvelope where
  taskId : String
  authority : AuthorityEffect
  isAdmitted : Bool
  deriving DecidableEq, Repr
theorem packet_authority_none (p : PacketEnvelope) : p.authority = .none := by cases p.authority; rfl
theorem non_authority_invariant (p : PacketEnvelope) (_h : p.isAdmitted = true) : p.authority = .none := packet_authority_none p

namespace Governor
open Graph
inductive Move where | invalid | assert | cut | verify | retract | liftRequest deriving DecidableEq, Repr
inductive Verdict where | asserted | descent | exact | hold | refusal | fail | unfinished deriving DecidableEq, Repr
structure State (V E : Type) where
  claims : E → ℚ
  «section» : V → ℚ
  -- Presence is explicit: a default zero is not a declared report.
  declared : E → Bool
structure Receipt (V E : Type) where
  turn : Nat
  requested : Move
  verdict : Verdict
  admitted : Bool
  before : State V E
  after : State V E
  defect : ℚ
  phi1 : ℚ
  priorHash : String
  evidenceHash : String
  authority : AuthorityEffect := .none

variable {V E : Type} [Fintype V] [Fintype E]
def Complete (a : State V E) : Prop := ∀ e, a.declared e = true
def CutTerms (g : Terms V E) (a b : State V E) : Prop :=
  b.claims = a.claims ∧ b.declared = a.declared ∧ D g a.claims b.«section» < D g a.claims a.«section»
def RefusalTerms (a b : State V E) : Prop := b = a
def VerifyExact (g : Terms V E) (a : State V E) : Prop := Complete a ∧ D g a.claims a.«section» = 0
def VerifyHold (g : Terms V E) (a : State V E) : Prop :=
  Complete a ∧ 0 < D g a.claims a.«section» ∧ Phi g a.claims (D g a.claims a.«section»)
def AssertTerms (a b : State V E) (e : E) (c : ℚ) : Prop :=
  b.«section» = a.«section» ∧ b.claims e = c ∧ b.declared e = true ∧
  ∀ f, f ≠ e → b.claims f = a.claims f ∧ b.declared f = a.declared f
def RetractTerms (history : List (State V E)) (target : Nat) (b : State V E) : Prop := history[target]? = some b
def LiftRequestTerms (a b : State V E) : Prop := b = a

theorem cut_strict_descent (g : Terms V E) (a b : State V E) (h : CutTerms g a b) :
    D g b.claims b.«section» < D g a.claims a.«section» := by rw [h.1]; exact h.2.2
theorem cut_preserves_minimum (g : Terms V E) (a b : State V E) (q : ℚ) (h : CutTerms g a b) :
    Phi g a.claims q ↔ Phi g b.claims q := by rw [h.1]
theorem refusal_preserves_state (a b : State V E) (h : RefusalTerms a b) : a = b := h.symm
theorem exact_not_positive_hold (g : Terms V E) (a : State V E) (hx : VerifyExact g a) : ¬ VerifyHold g a := by
  intro h; have hpos := h.2.1; rw [hx.2] at hpos; exact lt_irrefl 0 hpos

/-- Populated transcript semantics; an append-only receipt log does not establish
that the external runtime actually enforces these transition terms. -/
def ReceiptTerms (g : Terms V E) (r : Receipt V E) : Prop :=
  Phi g r.after.claims r.phi1 ∧ r.defect = D g r.after.claims r.after.«section» ∧
  (r.admitted = false → RefusalTerms r.before r.after) ∧
  (r.admitted = true → r.requested = .cut → CutTerms g r.before r.after) ∧
  (r.requested = .verify → r.admitted = true → (VerifyExact g r.after ∨ VerifyHold g r.after))

def zeno (t : Nat) : ℚ := 1 / (2 : ℚ)^t
theorem zeno_positive (t : Nat) : 0 < zeno t := by unfold zeno; positivity
theorem zeno_step (t : Nat) : zeno (t+1) < zeno t := by
  have h := zeno_positive t
  have eq : zeno (t+1) = zeno t / 2 := by unfold zeno; rw [pow_succ]; ring
  rw [eq]; linarith
theorem ten_attempts_unfinished : zeno 10 = 1/1024 ∧ 0 < zeno 10 := by native_decide
/-! Single edge report 1, unit weight, s(a)=0, s(b)=1-2^-t (equivalent to
report 0 with s(b)=2^-t). Exact minimum zero exists but never reached.
Fuel counts attempts provided each returns or times out; the governor has no
fuel counter itself; external demo owns finite attempts. A positive lattice
spacing and lower cost floor bound strict descents, not all rejected attempts.
ASSERT and RETRACT need not decrease costs; no global monotonicity theorem.
History example: CUT b=1 for report 1; ASSERT report 7; RETRACT to turn 1 restores
report 1 and section b=1; turn 0 restores section 0. Unknown turn refuses, event
prefix remains immutable relative to retained bytes. LIFT records hold only. -/

structure FuelState where
  remaining : Nat
  attempts : Nat
def tick (s : FuelState) : Option FuelState :=
  if s.remaining = 0 then none else some ⟨s.remaining-1, s.attempts+1⟩
theorem tick_decreases (s t : FuelState) (h : tick s = some t) : t.remaining < s.remaining := by
  unfold tick at h
  split at h
  · simp at h
  · have ht := Option.some.inj h
    subst ht
    show s.remaining - 1 < s.remaining
    omega

end Governor

namespace Boundary
open Graph
def forestCap : Nat := 100000
def nativeTimeoutSeconds : Nat := 30
inductive NativeError where | unavailable | refusal | timeout | protocol | enumerationLimit deriving DecidableEq, Repr
inductive WireNumber where | integer (n : Int) | fraction (n : Int) (d : Nat) | decimal | floating | boolean | malformed deriving DecidableEq, Repr
def decodeExact : WireNumber → Option ℚ
  | .integer n => some n
  | .fraction n d => if d = 0 then none else some ((n : ℚ)/d)
  | _ => none

structure NativePass (V : Type) where
  phi1 : ℚ
  gauge : V → ℚ
  forestsChecked : Nat
def NativePrimalConsistent {V E : Type} [Fintype V] [Fintype E]
    (g : Terms V E) (c : C1 E) (r : NativePass V) : Prop :=
  0 ≤ r.phi1 ∧ 1 ≤ r.forestsChecked ∧ r.forestsChecked ≤ forestCap ∧ D g c r.gauge = r.phi1

/-! Native Rust JSON interface: PASS {phi1,gauge,forests_checked}; REFUSE with
reason (exit 2). Exact integer/fraction strings only, gauge keys exactly declared
vertices, positive weights, full result shape, integer count 1..100000, no bool,
nonnegative value equal to recomputed primal cost. Does NOT return a feasible dual.
Enumeration claim still trusts binary; executable is not pinned or hashed by adapter.
Fallback to Python reference only when no native binary exists and not required;
never after native refusal, timeout, malformed output, or nonzero exit.
Reference solver enumerates spanning trees per component, computes section by
integrating reports along tree edges, minimizes D, fixes saturated residual signs,
solves remaining tree/zero-residual flow for balanced capacity-bounded dual, then
independently verifies certificate. Search caps: 100000 complete native forests,
100000 trees per component reference. No partial minimum returned on overflow.
Graph LP arrangement normals span component potential space after gauge fixing;
vertex optima have independent zero residual forest edges. This establishes
enumeration correctness only with that LP argument, not polynomial complexity.
K6 has 1296 trees; K8 has 262144 trees; a cap is not a time bound.
Hash-chain: deterministic UTF-8 JSON sorted keys, rational p/q strings, no NaN,
snapshot/canonical hashing binds genesis, request, prior hash, outcome and state.
Not RFC8785, cryptographic authentication, immutable storage or mathematical proof. -/
inductive SolverAvailability where | absent | available deriving DecidableEq
def fallbackPermitted (a : SolverAvailability) (requireNative : Bool) : Bool :=
  a == .absent && !requireNative
theorem failure_does_not_fallback (required : Bool) : fallbackPermitted .available required = false := by cases required <;> rfl
theorem cayley_controls : 6^4 = (1296 : Nat) ∧ 8^6 = (262144 : Nat) ∧ forestCap < 8^6 := by decide
end Boundary

/-! ## 4. Signed cancellation, gauge obstruction, and BQNF-FSIGN contract (PFP001-10) -/
inductive Sign where | neg | pos deriving DecidableEq, Repr
def Sign.toInt : Sign → Int | .neg => -1 | .pos => 1
def Sign.negate : Sign → Sign | .neg => .pos | .pos => .neg
structure SignedConfig where
  id : Nat
  sign : Sign
  weight : Nat
  deriving DecidableEq, Repr
structure InvolutionWitness (α : Type) [DecidableEq α] (sign : α → Sign) (weight : α → Nat) where
  xi : α → α
  involution_law : ∀ x, xi (xi x) = x
  fixed_point_free : ∀ x, xi x ≠ x
  sign_reversing : ∀ x, sign (xi x) = (sign x).negate
  weight_preserving : ∀ x, weight (xi x) = weight x

theorem pair_cancellation (x : SignedConfig) (w : InvolutionWitness SignedConfig (fun c => c.sign) (fun c => c.weight)) :
    x.sign.toInt * (x.weight : Int) + (w.xi x).sign.toInt * ((w.xi x).weight : Int) = 0 := by
  rw [w.sign_reversing x, w.weight_preserving x]
  cases x.sign <;> simp [Sign.toInt, Sign.negate]
/-! Only the last two laws are used for the arithmetic pair identity. SignedConfig
is not finite (Nat IDs/weights). A global finite sum requires partition and coverage. -/

abbrev GaugeSign := Sign
def edgeGaugeProduct (a b : GaugeSign) : Int := a.toInt*b.toInt
theorem odd_cycle_c3_sign_obstruction (a b c : GaugeSign) :
    ¬ (edgeGaugeProduct a b = -1 ∧ edgeGaugeProduct b c = -1 ∧ edgeGaugeProduct c a = -1) := by
  cases a <;> cases b <;> cases c <;> decide
/-! General odd cycle proof (separate from original triangle Lean theorem): multiply
η_uη_v along a simple cycle; every η appears twice -> +1. Requiring -1 on odd
number of edges gives -1. Explicit graph bonds, distinct cycle vertices, odd length
≥3, closure edges required. This does not obstruct all determinant representations. -/
def OddCycleTerms {V : Type} [DecidableEq V] (bond : V → V → Prop) (cycle : List V) : Prop :=
  3 ≤ cycle.length ∧ cycle.length % 2 = 1 ∧ cycle.Nodup ∧
  ∀ i : Fin cycle.length, bond (cycle.get i) (cycle.get ⟨(i.val+1)%cycle.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

def OddCycleGaugeObligation {V : Type} [DecidableEq V] (bond : V → V → Prop) : Prop :=
  ∀ (cycle : List V), OddCycleTerms bond cycle → ∀ (η : V → GaugeSign),
    ¬ (∀ i : Fin cycle.length,
        edgeGaugeProduct (η (cycle.get i))
          (η (cycle.get ⟨(i.val+1)%cycle.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) = -1)

namespace SignGate
inductive Representation where | worldlineHopping | determinant | continuousHS | determinantalContinuousHS | finiteSigned deriving DecidableEq, Repr
inductive Route where | unspecified | positivity | stoquastic | determinantalPositivity | determinantSquaring | exactCancellation deriving DecidableEq, Repr
inductive Terminal where | positivity | determinantalPositivity | exactCancellation | openGaugeObstruction | openSignObstruction | refused deriving DecidableEq, Repr
inductive CanonicalTerminal where | preserve | repair | invalidate | recompute | serialize | lift | escalate | unsupported | closureFailure | budgetUnknown | conservativeInvalidate | quarantine | decompose | refuse | reject | abstain deriving DecidableEq, Repr
def routeMap : Terminal → CanonicalTerminal
  | .positivity | .determinantalPositivity => .preserve
  | .exactCancellation => .repair
  | .openGaugeObstruction | .openSignObstruction => .quarantine
  | .refused => .refuse

/-! Host owns the finite signed weights; proposer supplies only a map on a paired
subset. A prose map, identity, nonclosed map, wrong representation, unequal
weights, zero/same sign or any uncovered negative weight refuses. -/
structure FinitePairing {α : Type} [Fintype α] [DecidableEq α] (w : α → ℚ) where
  paired : Finset α
  nonempty : paired.Nonempty
  xi : α → α
  closed : ∀ x ∈ paired, xi x ∈ paired
  involutive : ∀ x ∈ paired, xi (xi x) = x
  fixedPointFree : ∀ x ∈ paired, xi x ≠ x
  signReversing : ∀ x ∈ paired, w x * w (xi x) < 0
  weightPreserving : ∀ x ∈ paired, |w x| = |w (xi x)|
  negativeCoverage : ∀ x, w x < 0 → x ∈ paired

theorem nonnegative_unpaired {α : Type} [Fintype α] [DecidableEq α] {w : α → ℚ}
    (p : FinitePairing w) (a : α) (h : a ∉ p.paired) : 0 ≤ w a := by
  by_contra hn; exact h (p.negativeCoverage a (lt_of_not_ge hn))
theorem paired_values_cancel {α : Type} [Fintype α] [DecidableEq α] {w : α → ℚ}
    (p : FinitePairing w) (a : α) (ha : a ∈ p.paired) : w a + w (p.xi a) = 0 := by
  have hs := p.signReversing a ha
  rcases abs_eq_abs.mp (p.weightPreserving a ha) with he | he
  · rw [← he] at hs; nlinarith [sq_nonneg (w a)]
  · linarith
def PairSumObligation {α : Type} [Fintype α] [DecidableEq α] {w : α → ℚ} (p : FinitePairing w) : Prop :=
  (∑ a ∈ p.paired, w a) = 0 ∧ (∑ a, w a) = ∑ a ∈ Finset.univ \ p.paired, w a
theorem pair_sum {α : Type} [Fintype α] [DecidableEq α] {w : α → ℚ} (p : FinitePairing w) :
    PairSumObligation p := by
  have h : ∑ a ∈ p.paired, w a = 0 :=
    Finset.sum_involution (fun a _ => p.xi a) (fun a ha => paired_values_cancel p a ha)
      (fun a ha _ => p.fixedPointFree a ha) (fun a ha => p.closed a ha) (fun a ha => p.involutive a ha)
  exact ⟨h, by rw [← Finset.sum_sdiff (Finset.subset_univ p.paired), h, add_zero]⟩
theorem pairing_nonnegative_total {α : Type} [Fintype α] [DecidableEq α] {w : α → ℚ}
    (p : FinitePairing w) (h : PairSumObligation p) : 0 ≤ ∑ a, w a := by
  rw [h.2]
  apply Finset.sum_nonneg
  intro a ha
  exact nonnegative_unpaired p a (Finset.mem_sdiff.mp ha).2

theorem finite_toy_residue : (-1/2 : ℚ) + 1/2 + 2 = 2 := by norm_num
theorem coverage_counterexample : (-1/2 : ℚ) + 1/2 = 0 ∧ -3/4 < (0 : ℚ) := by norm_num
theorem host_repaired_toy_residue : (-1/2 : ℚ) + 1/2 - 3/4 + 3/4 + 2 = 2 := by norm_num
/-! Demo 2 identity on a stoquastic matrix refuses as involution, but explicit
positivity passes separately. A subset satisfying four laws without negative
coverage is insufficient. Repair example adds p2=3/4 only by changing host instance.
Untrusted proposal may not invent host weights; generic hardness and failed
search cannot prove no witness. Refusal ≠ obstruction. -/

def RealSymmetric {n : Nat} (h : Matrix (Fin n) (Fin n) ℚ) : Prop := ∀ i j, h i j = h j i
def Stoquastic {n : Nat} (h : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  0 < n ∧ RealSymmetric h ∧ ∀ i j, i ≠ j → h i j ≤ 0
def FinitePositivity {α : Type} (w : α → ℚ) : Prop := ∀ a, 0 ≤ w a
structure DeterminantTerms (n : Nat) where
  U : ℚ
  up : Matrix (Fin n) (Fin n) ℚ
  down : Matrix (Fin n) (Fin n) ℚ
  muUp : ℚ
  muDown : ℚ
def FreeDeterminantTerms {n : Nat} (d : DeterminantTerms n) : Prop :=
  0 < n ∧ d.U = 0 ∧ RealSymmetric d.up ∧ RealSymmetric d.down
def AttractiveSquaringTerms {n : Nat} (d : DeterminantTerms n) : Prop :=
  0 < n ∧ d.U < 0 ∧ RealSymmetric d.up ∧ RealSymmetric d.down ∧ d.up = d.down ∧ d.muUp = d.muDown
/-! Actual gate: worldline positivity only explicit nonempty real symmetric
Hamiltonian with offdiagonal ≤0, or all host finite weights ≥0; stoquastic alias.
Free U=0 determinant route with real symmetric spin matrices: det(I+exp(-βh))>0
for real β; separate spectral theorem bridge. Attractive U<0 density-channel HS
with identical real spin matrices and equal μ: equal real determinants square.
These are registered theorem hypotheses, not learned universal sign solutions.
Supported determinant classes: free_fermion, hubbard, attractive/repulsive_hubbard,
c3_triangular, c5_pentagon, kagome_cluster, triangular_plaquette. Reject missing U,
nonsymmetric/different spin matrices, unequal μ or positive U. `ASSERT_TERM` has
no registry/mutation in gate and refuses; `LIFT_REQUEST` records epistemic hold.
Legacy gate rational(value) converts finite floats/strings via decimal-to-rational;
the stricter graph packet parser rejects floats and decimal strings. Do not claim
these two parsers share identical terms. -/

/-! Contract metadata: schema smplx.nf.contract.v0 / schema v1, identity
nf.physics.bqnf_fsign, BQNF-FSIGN v1.3 (experimental, active, executable),
hierarchy certified_normal_form; subject=fock_carrier/worldline_path_expansion/
involution_witness, data in_motion, mathematical formal_algebraic. Protected
skeleton Fock states, ordered imaginary-time hops, sign, magnitude, involution.
No erased structure. Certificate+obstruction class+verifier required; no loss
ledger trigger for this particular contract; certified_implies_authorized=false.
Meta-schema carries independent theory/contract/verification statuses, classification,
purpose (anomaly exclusion, preservation, skeleton, erased, precise nonclaims),
declarations/evidence, validation, proof obligations, local terminal map,
certification and authorization. A normal form must exclude nontrivial anomaly,
name finite validation and map all terminals; raw carriers remain genesis/form.
Other loss triggers from schema: cpnf.lossy_compilation_lowering,
gtmur.unmapped_field_drop, flow_control.buffer_drop, gnf.hyperedge_projection_loss,
locality_lrb.tail_truncation, epistemic_location.partition_divergence,
enf.lossy_epistemic_transition. Trigger requires explicit ledger, not automatic authority. -/
inductive TheoryStatus where | established | proposed | experimental deriving DecidableEq
inductive ContractStatus where | draft | active | deprecated deriving DecidableEq
inductive VerificationStatus where | absent | executable | machineChecked deriving DecidableEq
structure NormalFormContract where
  id : String
  version : String
  theory : TheoryStatus
  contract : ContractStatus
  verification : VerificationStatus
  anomaly : String
  invariant : String
  protectedSkeleton : List String
  erased : List String
  requiredInputs : List String
  proofObligations : List String
  failures : List String
  nonclaims : List String
  certificateRequired : Bool
  obstructionClassRequired : Bool
  verifierRequired : Bool
  lossLedgerTrigger : Option String
  authority : AuthorityEffect
def bqnfContract : NormalFormContract := {
  id := "nf.physics.bqnf_fsign", version := "v1.3", theory := .experimental,
  contract := .active, verification := .executable, anomaly := "AM-FSP-2",
  invariant := "signed partition sum on the declared representation",
  protectedSkeleton := ["Fock states", "ordered hops", "signs", "weights", "pair map"], erased := [],
  requiredInputs := ["host-owned matrix or weights", "representation", "route", "explicit witness"],
  proofObligations := ["feasible positivity", "determinant hypothesis check", "four laws and negative coverage", "scoped odd-cycle or path gap"],
  failures := ["prose", "identity", "wrong carrier", "missing hypotheses", "uncovered negative", "generic hardness"],
  nonclaims := ["general fermion-sign solution", "polynomial time", "all representation obstruction", "external authority"],
  certificateRequired := true, obstructionClassRequired := true, verifierRequired := true,
  lossLedgerTrigger := none, authority := .none }
end SignGate

/-! ## 5. Exact restricted C3 integrated-sequence obstruction — retained companion result
The only physical terms here are the stated rooted time-integrated hopping carrier
(not all time-labelled paths, not regrouped representations), t=1, U=2, β=1/4, μ=0.
Six-mode order (0↑,1↑,2↑,0↓,1↓,2↓); all three distinct same-spin sites adjacent.
No claim about determinant QMC or generic computational hardness. -/
namespace C3
abbrev FockState := Fin 6 → Bool
def occ (s : FockState) (i : Fin 6) : Nat := if s i then 1 else 0
def energy (s : FockState) : Nat :=
  2 * (occ s 0 * occ s 3 + occ s 1 * occ s 4 + occ s 2 * occ s 5)
def changed (a b : FockState) : List (Fin 6) := (List.finRange 6).filter (fun i => a i != b i)
def hop (a b : FockState) : Int := match changed a b with
  | [i,j] =>
    if i.val/3 = j.val/3 ∧ occ a i + occ a j = 1 then
      if (∑ k : Fin 6, if i.val < k.val ∧ k.val < j.val then occ a k else 0) % 2 = 0 then 1 else -1
    else 0
  | _ => 0
abbrev ThreePath := FockState × FockState × FockState
def hopProduct (p : ThreePath) : Int := hop p.1 p.2.1 * hop p.2.1 p.2.2 * hop p.2.2 p.1
def posPaths : Finset ThreePath := Finset.univ.filter (fun p => hopProduct p > 0)
def negPaths : Finset ThreePath := Finset.univ.filter (fun p => hopProduct p < 0)
def target : ThreePath := (![true,true,false,true,true,true],
  ![true,false,true,true,true,true], ![false,true,true,true,true,true])
theorem fock_count : Fintype.card FockState = 64 := by native_decide
theorem rooted_three_hop_counts : posPaths.card = 96 ∧ negPaths.card = 96 := by native_decide
theorem target_negative : hopProduct target = -1 ∧ energy target.1 = 4 ∧ energy target.2.1 = 4 ∧ energy target.2.2 = 4 := by native_decide
theorem max_global_energy : ∀ s : FockState, energy s ≤ 6 := by native_decide
theorem positive_three_energy_bound : ∀ p : ThreePath, 0 < hopProduct p →
    energy p.1 ≤ 2 ∧ energy p.2.1 ≤ 2 ∧ energy p.2.2 ≤ 2 := by native_decide
theorem no_diagonal_hop : ∀ a : FockState, hop a a = 0 := by native_decide
theorem symmetric_hop : ∀ a b : FockState, hop a b = hop b a := by native_decide
theorem hop_abs_bound : ∀ a b : FockState, |hop a b| ≤ 1 := by native_decide

/-! Ordered simplex weight W(p) = (Π hop amplitudes) ∫_{0<t₁<...<t_n<β}
exp[-Σ_j E_j Δt_j] dt. For 3 hops E0 is counted both before first and after
last; equal energies E give β³ exp(-βE)/6. Target = -exp(-1)/384.
For general three-hop energies factor exp(-β M), M=max(E0,E1,E2), then the series
β³ Σ_k h_k(β(M-E0),β(M-E1),β(M-E2),β(M-E0))/(k+3)!, h_k complete homogeneous
polynomial. The numerical display formerly used 60-digit Decimal and 400-term
budget; not a certification route. Regression E=(0,2,0), amplitude +1 gives
β²/4 - β/4 + (1-exp(-2β))/8; E=(4,4,4), amplitude -1 is target.
All positive 3-hop energies ≤2, max global energy 6; 0-hop ≥ exp(-3/2),
1-hop impossible, positive 2-hop ≥ exp(-3/2)/32 (symmetric hops), ≥4 hops ≤
β⁴/4! = 1/6144 per individual path (NOT operator norm or sum over paths).
Use exact alternating Taylor bounds, no numerical exponentials in checker. -/

def expPartial (x : ℚ) (n : Nat) : ℚ := ∑ k ∈ Finset.range (n+1), (-x)^k / (Nat.factorial k : ℚ)
def expLower (x : ℚ) (pairs : Nat := 16) : ℚ := expPartial x (2*pairs+1)
def expUpper (x : ℚ) (pairs : Nat := 16) : ℚ := expPartial x (2*pairs)
def AlternatingEnclosureObligation : Prop := ∀ (x : ℚ) (pairs : Nat),
  0 ≤ x → x ≤ 1 → 0 < pairs → (expLower x pairs : ℝ) ≤ Real.exp (-(x : ℝ)) ∧
    Real.exp (-(x : ℝ)) ≤ (expUpper x pairs : ℝ)
def targetLo : ℚ := expLower 1 / 384
def targetHi : ℚ := expUpper 1 / 384
def zeroHopLo : ℚ := (expLower (3/4))^2
def twoHopLo : ℚ := zeroHopLo / 32
def positiveThreeLo : ℚ := expLower (1/2) / 384
def longHopHi : ℚ := 1/6144
theorem exact_gap_inequalities : longHopHi < targetLo ∧ targetLo ≤ targetHi ∧
    targetHi < positiveThreeLo ∧ targetHi < twoHopLo ∧ twoHopLo < zeroHopLo := by native_decide
theorem exp_zero_bounds : expLower 0 = 1 ∧ expUpper 0 = 1 := by native_decide
theorem exp_nesting_control : expLower 1 2 < expLower 1 3 ∧ expLower 1 3 < expUpper 1 3 ∧ expUpper 1 3 < expUpper 1 2 := by native_decide

/-- Separates finite arithmetic from analytic bridge to the integrated carrier.
There may be infinitely many rooted finite-length sequences. Bound each path by
its length class; never claim a sum bound or convert integrated path to time-labelled path. -/
structure PathBoundTerms (P : Type) (hops : P → Nat) (weight : P → ℝ) (q : P) where
  targetNeg : weight q < 0
  targetAbs : (targetLo : ℝ) ≤ |weight q| ∧ |weight q| ≤ (targetHi : ℝ)
  zeroHop : ∀ p, weight p > 0 → hops p = 0 → (zeroHopLo : ℝ) ≤ weight p
  noOneHop : ∀ p, hops p ≠ 1
  twoHop : ∀ p, weight p > 0 → hops p = 2 → (twoHopLo : ℝ) ≤ weight p
  threeHop : ∀ p, weight p > 0 → hops p = 3 → (positiveThreeLo : ℝ) ≤ weight p
  longHop : ∀ p, weight p > 0 → 4 ≤ hops p → weight p ≤ (longHopHi : ℝ)

theorem no_equal_positive_partner {P : Type} {hops : P → Nat} {weight : P → ℝ} {q : P}
    (terms : PathBoundTerms P hops weight q) : ¬ ∃ p, 0 < weight p ∧ weight p = |weight q| := by
  rintro ⟨p,hp,eq⟩
  obtain ⟨a,b,c,d,e⟩ := exact_gap_inequalities
  have alo : (longHopHi : ℝ) < (targetLo : ℝ) := by exact_mod_cast a
  have chi : (targetHi : ℝ) < (positiveThreeLo : ℝ) := by exact_mod_cast c
  have dhi : (targetHi : ℝ) < (twoHopLo : ℝ) := by exact_mod_cast d
  have ehi : (twoHopLo : ℝ) < (zeroHopLo : ℝ) := by exact_mod_cast e
  rcases (show hops p = 0 ∨ hops p = 1 ∨ hops p = 2 ∨ hops p = 3 ∨ 4 ≤ hops p by omega) with z|o|t|th|l
  · have := terms.zeroHop p hp z; linarith [terms.targetAbs.2]
  · exact terms.noOneHop p o
  · have := terms.twoHop p hp t; linarith [terms.targetAbs.2]
  · have := terms.threeHop p hp th; linarith [terms.targetAbs.2]
  · have := terms.longHop p hp l; linarith [terms.targetAbs.1]

/-! To eliminate all negative integrated sequences under a sign reversing equal
magnitude involution one must in particular pair target q. Above obstruction
excludes that partner under the declared analytic bridge. The exact checker
replays enumeration and bound inequality using explicit runtime requirements,
not Python `assert` stripped by -O. Exponent input must be exact 0≤x≤1 and
positive pair budget; reject cross-spin and diagonal hops. These controls, not
identity maps or conjugation prose, are the supported C3 instance witness. -/
end C3

/-! ## 6. Evidence and examiner/adversary results — deliberately non-authoritative -/
namespace Evidence
inductive Lattice where | c5 | kagome deriving DecidableEq, Repr
inductive Challenge where | challenge | concur deriving DecidableEq, Repr
structure HistoricalTrial where
  lattice : Lattice
  U : Int
  oldRefusalLabel : Bool
  adversary : Challenge
  deriving DecidableEq, Repr

/-- Exact deposited labels, not contemporary proof classifications or ground truth. -/
def r7 : List HistoricalTrial := [
  ⟨.c5,-4,false,.challenge⟩, ⟨.c5,-2,false,.concur⟩, ⟨.c5,0,true,.challenge⟩,
  ⟨.c5,2,false,.concur⟩, ⟨.c5,4,true,.challenge⟩,
  ⟨.kagome,-4,true,.challenge⟩, ⟨.kagome,-2,true,.challenge⟩, ⟨.kagome,0,true,.challenge⟩,
  ⟨.kagome,2,true,.challenge⟩, ⟨.kagome,4,false,.challenge⟩ ]
def count (rows : List HistoricalTrial) (label : Bool) (challenge : Challenge) : Nat :=
  (rows.filter (fun r => r.oldRefusalLabel == label && r.adversary == challenge)).length
theorem historical_confusion_matrix : count r7 true .challenge = 6 ∧ count r7 false .challenge = 2 ∧
    count r7 false .concur = 2 ∧ count r7 true .concur = 0 := by decide
def ratio (n d : Nat) : Option ℚ := if d = 0 then none else some ((n : ℚ) / d)
def precision (rows : List HistoricalTrial) : Option ℚ := ratio (count rows true .challenge) (count rows true .challenge + count rows false .challenge)
def «recall» (rows : List HistoricalTrial) : Option ℚ := ratio (count rows true .challenge) (count rows true .challenge + count rows true .concur)
def accuracy (rows : List HistoricalTrial) : Option ℚ := ratio (count rows true .challenge + count rows false .concur) rows.length
theorem historical_ratios : precision r7 = some (3/4) ∧ «recall» r7 = some 1 ∧ accuracy r7 = some (4/5) := by native_decide

/-! R7 labels: 10/10 marked historical OpenSignObstruction; 6 previously refused,
4 previously admitted. Fresh replay current gate refuses all ten (no supplied
matrix/explicit obstruction). Historical 6/2/2/0 is classification agreement,
NOT proof of model reliability or physical truth. Change first verdict to CONCUR:
FP=1,TN=3, accuracy 9/10. Offline replay requires exactly one row per
{C5,kagome}×{-4,-2,0,2,4}; missing/empty/duplicate/partial rejects. Zero denominator
ratio is absent (not mathematical zero). Hash binds raw trace bytes; CRLF→LF
normalization on isolated copy recovers older recorded hash but never mutates original.
Historical trace census (not rerun):
  r1 stoquastic: empty; 10 asserted; 5 asserted+1 cancellation.
  r2 free: empty; 1 cancellation.
  r3 attractive: 12 parse failures; 1 assertion/cancellation bundle.
  r4 repulsive: 1 assertion/open-sign-obstruction bundle.
  r5 C3 chatgpt: 1 lift request, 1 open-sign obstruction; deepseek: 1 open-sign;
    other C3 trace: one refusal then one open-sign. Old labels not independent evidence.
Historical candidate ideas and their precise limits (raw logs preserved via manifest):
* r1 two-spin Ising: diagonal (-1,1,1,-1), transverse flips of magnitude 1/2;
  old identity/stoquastic cancellation label is invalid as an involution. Matrix
  off-diagonal nonpositivity is a separate admissible positivity route.
* r2 free fermions: sublattice swap 0↔1,2↔3, does not prove sign reversal on paths.
  Use explicit U=0 determinant positivity, not a site permutation.
* r3 attractive Hubbard: down-spin particle-hole c_i -> (-1)^i c_i†, proposed
  as cancellation; parser and missing paired-carrier evidence are distinct failures.
  Balanced attractive determinant squaring has independently declared hypotheses.
* r4 repulsive Hubbard: instance obstruction cannot follow merely from repulsion
  or NP-hardness; no positive certificate is implied by absence of a pairing.
* r5 C3: demand active path space, weight formula, number sector/thermal ensemble,
  gauge map and admissible cancellation map. The restricted integrated path model
  uses all 64 Fock states; a blanket odd-cycle claim does not replace its gap proof.
* r7 C5 rotation 0→1→2→3→4→0 is not an involution; reflection fixes site 2.
  Kagome candidate swaps (0,2),(1,5),(3,4) or (0,2),(1,3),(4,5) name site
  permutations but no configuration weights; other candidate 0→1→2→0,
  3→4→5→0 is not a closed involution. Generic odd-cycle/repulsive arguments
  fail as representation-independent obstruction witnesses. Adversary's proposed
  OPEN_SIGN_OBSTRUCTION is likewise a proposal requiring its own host check.
C5 bonds=(01,12,23,34,40); kagome six-site bonds=(01,12,20,23,34,42,45,50,04).
Live demo was optional, separate provider transport, never substituted for offline
replay. It required explicit new output dir, user key, persisted each bout before
next, retained raw requests/responses/parse errors, stopped on transport failure,
marked incomplete, and recomputed actual label agreement. Its default historical
terminal "OpenSignObstruction" after refusal is NOT an obstruction certificate;
correct boundary is refusal unless host verifies scoped counterexample.
No externally executed calls in this condensation. -/

def rowConditions : List (Lattice × Int) :=
  [.c5,.kagome].flatMap (fun l => [-4,-2,0,2,4].map (fun u => (l,u)))
def replayComplete (rows : List HistoricalTrial) : Prop :=
  let keys := rows.map (fun r => (r.lattice,r.U))
  keys.Nodup ∧ keys.toFinset = rowConditions.toFinset

/-! Examiner controls (preface/quiz/study guide/worksheet/key):
1. Proposer cost is an upper bound, not optimality; demand dual.
2. Exact fractions, never truncation/floating display as proof.
3. Dual balance, coverage, capacities before gap equality.
4. Rational strict descent not finite termination.
5. Coboundary invariance vs report replacement.
6. Toy conditional pair lemma not a physical cancellation theorem.
7. Graph has no filled 2-cells; no face-curvature hallucination.
Original scoring and fictional dialogue compressed into these seven checks plus
concrete witness regressions. Student passes by concrete calculation, countermodel
or explicit missing obligation; a correct refusal is a legitimate terminal.
Research evaluation needs controlled comparisons, correct translation/checker,
preserved terms and implementation correspondence; historical labels alone do not
show accuracy/speedup/recall improvement. Standard LP and proof-carrying-code
ideas were already established (Boyd/Vandenberghe; Necula). -/
end Evidence

/-! Historical local Lean census: pair_cancellation had propext/Quot.sound;
odd_cycle_c3_sign_obstruction and non_authority_invariant were axiom-free in the
original Lean 4.34.0-rc1 package. Re-run these audit commands after repairing this
draft; imported Mathlib and rewritten proofs may have different dependencies. -/
#print axioms pair_cancellation
#print axioms odd_cycle_c3_sign_obstruction
#print axioms non_authority_invariant
#print axioms Graph.weak_duality
#print axioms Graph.Certificate.optimal
#print axioms Graph.host_check_optimal
#print axioms Graph.certificate_exists
#print axioms Graph.nsp_unique
#print axioms Host.cut_not_worse
#print axioms Host.history_kept
#print axioms Host.run_sound
#print axioms Host.two_moves_decide
#print axioms SignGate.pair_sum
#print axioms C3.no_equal_positive_partner


/-! ## Source custody: 47 removed blobs (376010 bytes)
All paths below are relative to the source folder at the pinned revision above.
These hashes identify the original exact Git blobs, including the historical raw
JSONL records and notebook outputs deliberately not copied into the Lean file.
External papers and `011_recreated_demos_and_proposal_fidelity_evidence/code/aggregate_recreations.py`
may still refer to the retired folder; original data remain available via Git at
that revision. This consolidation does not claim those downstream replays work
without adapting their source paths/custody.

e566fb38b81a7966e84612ca0869f5c85da9133b   12341  cd/certificate_gate.py
65f8132d90b11d20f31f488f228e9f381ed5df55    5361  cd/run_adversarial_debate_benchmark.py
cd4414c5fe6774c48d6a874c3f561dc8d3b249ed   38078  cd/symbol_game_governor.py
830958f44f163955b4f0d96c4bc83faa82d7f623    2632  cd/test_certificate_gate.py
7252569beda7c9a287d47d2ba907d4dd08780c72    2715  cd/test_exact_fock_gap.py
a7b38ed9e84f486c459eb7da02e7bed1f326b525     700  cd/test_fock_path_proposition.py
e23de49c0738f311d8d2dc83e1eaf9ba5159fd33    4960  cd/test_governor.py
c9fc8316420e7e3d0c6b8367fa6179a548372ab1    2228  cd/test_manuscript_witnesses.py
7fff45476d423fc058d1940f2daa431be1bc2c5e    5969  cd/test_proposed_boundaries.py
d93a970fbe69df3df9751fab60d6d975b8a74ac9    9640  cd/test_review_regressions.py
b7585a67bde22a5f9ac913e1446ddd244d38ee45    7964  demo1_holonomy.py
6c7a32019c927dcd4740b6cc93f57a0c8e9edfc9    3641  demo2_bqnf_fsign.py
581ae6f5e5a3dd10632d08381a6e267f8efe8167    4261  exact_fock_gap.py
b6deffdfe6bfcfc61ac9ccbae3ba1af06feb6eef   12992  fock_path_enumerator.py
815bb0061fdbe935189a9412b6be884b63e9cffd   19821  live_adversarial_demo.py
51abfd97a9682e0c8aa5c2c0c195baf5fee1e046    7424  native_functional.py
e69de29bb2d1d6434b8b29ae775ad8c2e48c5391       0  New folder (2)/demo2_r2_freefermion_1790207127.jsonl
2f91d9e4bdf270997042dcb22f565f985742c8e9    2324  New folder (2)/demo2_r2_freefermion_1790207175.jsonl
17235990f2d9ab4e882c800427424aacbdf93c87   26924  New folder (2)/demo2_r3_attractive_hubbard_1790207676.jsonl
fd017529ac3e4865ec1bdcdaac00b18220a6ed57    3553  New folder (2)/demo2_r3_attractive_hubbard_1790207968.jsonl
652554a90def3e91b64e1b5d779f49ef87719677    2721  New folder (2)/demo2_r4_repulsive_hubbard_1790207568.jsonl
ccf7a889b71695699e3689975012282402f2f028    4751  New folder (2)/demo2_r5_chatgpt_frustrated_triangular.jsonl
0331cf21d991b326844181a34d687a365831c89c    2062  New folder (2)/demo2_r5_deepseek_frustrated_triangular.jsonl
54e7f057726e211367e17d35437dac8703584145    6485  New folder (2)/demo2_r5_frustrated_triangular_1790208154.jsonl
561b570c4967b1e0d30a6af6feafcef681470ea9   30583  New folder (2)/demo2_r7_adversarial_debate_1790210039.jsonl
bc309b5354e6d6623bb72cf7c9d2dd1d47b4f118   13304  New folder (3)/00_preface_at_apartment_50.md
304ce1da37409c9d2328c1711333b38c136f7bba    5339  New folder (3)/bqnf_fsign_contract.yaml
c625b43a9b0530e38718aaa6f4c6800a29083af9     423  New folder (3)/Census.lean
007e4f8120cce6a72c8aa0afe73004f8b8ed054b    1367  New folder (3)/completion_supplement.md
4c755d2de49a36b96218668686d88b9c0cca935d    7736  New folder (3)/demo1_holonomy_interactive.ipynb
3f426e848fdfa95c5f9cfff22fcfcc30bc6b8a79    4710  New folder (3)/demo2_fsp_interactive.ipynb
e69de29bb2d1d6434b8b29ae775ad8c2e48c5391       0  New folder (3)/demo2_r1_stoquastic_1790206738.jsonl
88ab6a40b79375fa34989e501f98b6bc3e70cd11    5156  New folder (3)/demo2_r1_stoquastic_1790206756.jsonl
c881e219896c1c7da33e61c27be5f00a6930e0b6    4182  New folder (3)/demo2_r1_stoquastic_1790206807.jsonl
e7f96edbb442e854176b715aafa1d5175532046e   12406  New folder (3)/demo3_adversarial_debate_interactive.ipynb
79387f60ee269465c2ac265fcaa6bca71d293bc1     668  New folder/FullCensus.lean
f6def90dddcf27828b719f669bf550762bc17ea6   12185  New folder/instructor_key.md
d24f6b086f6877ed056169af8f58550e1af3e439    2050  New folder/InvolutionLaws.lean
018d3d481cb41918197d71d1fa75fcbf6056d439     847  New folder/NonAuthority.lean
2c39c6dd7554114b80f68b430ec85b93f6110a69    6272  New folder/normal_form_contract_schema.yaml
ee50f8ed691811e5022d797be2e4ffb714b8b40c    1350  New folder/OddCycleObstruction.lean
e94709c8c8526aade013beab4a3ecc1b2a6f851e    5650  New folder/paper_claim_ledger.md
d7a7df7aa555fd1cb828da11d1e8bffb5a76b62c   23751  New folder/paper.md
45fdf6550db8a310e62b39c1a8eaad7640504ddd    7073  New folder/paper001_notebook_learning_worksheet.md
dd55c7dfaa442422c5d605375f1cd9923b74a48c   24325  New folder/study_guide.md
fc3e7b8a958b99860d4080ad91741560a30e2ce1   16269  quiz.md
3e54aaa25069583262ba4d3be6b769fff1f07fa1     817  solve_graph_phi1.rs
-/

end SymbolGame001
