import Init
import Init.Omega

/-!
# Aleph.Models.CodaAxiomatics — CODA Primitive Axiomatics

AuthorityEffect: None. GenesisEffect: None.

Consolidated from `ANA-100-CODA/ANA-110-CODA-PRIM-AXIOMATICS/lean4/`
(8 standalone modules, 33 theorems, zero Mathlib).
-/

namespace Aleph.Models.CodaAxiomatics

namespace TriangleReplay
/-
Paper 000, Tier 1: filled-triangle replay certificate.

Vertices carry integer potentials f0,f1,f2.  Edges are ordered as
(01,12,02), with the coboundary

  d0 f = (f1 - f0, f2 - f1, f2 - f0)

and the worked defect delta = (1,1,0).  The residual
delta - d0 f has closure charge 2 for every potential f, so its
l1 mass is at least 2 by the integer triangle inequality.
-/

def l000_triangle_d0_01 (f0 f1 : Int) : Int := f1 - f0

def l000_triangle_d0_12 (f1 f2 : Int) : Int := f2 - f1

def l000_triangle_d0_02 (f0 f2 : Int) : Int := f2 - f0

def l000_triangle_residual01 (f0 f1 : Int) : Int := 1 - (f1 - f0)

def l000_triangle_residual12 (f1 f2 : Int) : Int := 1 - (f2 - f1)

def l000_triangle_residual02 (f0 f2 : Int) : Int := 0 - (f2 - f0)

def l000_triangle_l1_residual (f0 f1 f2 : Int) : Nat :=
  (l000_triangle_residual01 f0 f1).natAbs
    + (l000_triangle_residual12 f1 f2).natAbs
    + (l000_triangle_residual02 f0 f2).natAbs

def l000_triangle_closure (x01 x12 x02 : Int) : Int :=
  x01 + x12 - x02

def l000_triangle_phi_dot (x01 x12 x02 : Int) : Int :=
  1 * x01 + 1 * x12 + (-1) * x02

theorem triangle_replay_closure_constant (f0 f1 f2 : Int) :
    l000_triangle_closure
      (l000_triangle_residual01 f0 f1)
      (l000_triangle_residual12 f1 f2)
      (l000_triangle_residual02 f0 f2) = 2 := by
  simp [
    l000_triangle_closure,
    l000_triangle_residual01,
    l000_triangle_residual12,
    l000_triangle_residual02,
  ]
  omega

theorem triangle_d1_d0_eq_zero (f0 f1 f2 : Int) :
    l000_triangle_closure
      (l000_triangle_d0_01 f0 f1)
      (l000_triangle_d0_12 f1 f2)
      (l000_triangle_d0_02 f0 f2) = 0 := by
  simp only [
    l000_triangle_closure,
    l000_triangle_d0_01,
    l000_triangle_d0_12,
    l000_triangle_d0_02,
  ]
  omega

theorem triangle_d1_delta_eq_two :
    l000_triangle_closure 1 1 0 = 2 := by
  rfl

theorem triangle_gamma2_eq_two :
    (l000_triangle_closure 1 1 0).natAbs = 2 := by
  rfl

theorem triangle_l1_dominates_closure (x y z : Int) :
    (x + y - z).natAbs ≤ x.natAbs + y.natAbs + z.natAbs := by
  have htri1 : (x + y - z).natAbs ≤ (x + y).natAbs + z.natAbs := by
    change (x + y + -z).natAbs ≤ (x + y).natAbs + z.natAbs
    simpa [Int.natAbs_neg] using Int.natAbs_add_le (x + y) (-z)
  have htri2 : (x + y).natAbs ≤ x.natAbs + y.natAbs :=
    Int.natAbs_add_le x y
  exact Nat.le_trans htri1 (Nat.add_le_add_right htri2 z.natAbs)

theorem triangle_primal_witness_l1_eq_two :
    l000_triangle_l1_residual 0 1 0 = 2 := by
  rfl

theorem triangle_dual_pairing_eq_two :
    1 * 1 + 1 * 1 + (-1) * 0 = (2 : Int) := by
  rfl

theorem triangle_dual_witness_divergence_free (f0 f1 f2 : Int) :
    l000_triangle_phi_dot
      (l000_triangle_d0_01 f0 f1)
      (l000_triangle_d0_12 f1 f2)
      (l000_triangle_d0_02 f0 f2) = 0 := by
  simp [
    l000_triangle_phi_dot,
    l000_triangle_d0_01,
    l000_triangle_d0_12,
    l000_triangle_d0_02,
  ]
  omega

theorem triangle_dual_witness_linf_le_one :
    (1 : Int).natAbs ≤ 1
      ∧ (1 : Int).natAbs ≤ 1
      ∧ (-1 : Int).natAbs ≤ 1 := by
  exact ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1⟩

theorem triangle_dual_witness_linf_eq_one :
    (1 : Int).natAbs = 1
      ∧ (1 : Int).natAbs = 1
      ∧ (-1 : Int).natAbs = 1 := by
  exact ⟨rfl, rfl, rfl⟩

theorem triangle_defect_lower_bound (f0 f1 f2 : Int) :
    2 ≤ l000_triangle_l1_residual f0 f1 f2 := by
  let x := l000_triangle_residual01 f0 f1
  let y := l000_triangle_residual12 f1 f2
  let z := l000_triangle_residual02 f0 f2
  have hclosure : x + y - z = 2 := by
    simpa [x, y, z, l000_triangle_closure] using
      triangle_replay_closure_constant f0 f1 f2
  have habs : (x + y - z).natAbs = 2 := by
    rw [hclosure]
    rfl
  have htri : (x + y - z).natAbs ≤ x.natAbs + y.natAbs + z.natAbs :=
    triangle_l1_dominates_closure x y z
  have hmain : 2 ≤ x.natAbs + y.natAbs + z.natAbs := by
    rw [← habs]
    exact htri
  simpa [l000_triangle_l1_residual, x, y, z] using hmain

/-- R_cl = Γ₂/Φ₁ = 1 for the worked triangle, encoded division-free as
    Γ₂ = Φ₁ (both sides the certified value 2). -/
theorem triangle_rcl_eq_one :
    (l000_triangle_closure 1 1 0).natAbs = l000_triangle_l1_residual 0 1 0 := by
  rfl

theorem triangle_replay_certificate :
    l000_triangle_l1_residual 0 1 0 = 2
      ∧ 1 * 1 + 1 * 1 + (-1) * 0 = (2 : Int)
      ∧ (∀ f0 f1 f2 : Int,
        l000_triangle_phi_dot
          (l000_triangle_d0_01 f0 f1)
          (l000_triangle_d0_12 f1 f2)
          (l000_triangle_d0_02 f0 f2) = 0)
      ∧ ((1 : Int).natAbs ≤ 1
        ∧ (1 : Int).natAbs ≤ 1
        ∧ (-1 : Int).natAbs ≤ 1)
      ∧ (∀ f0 f1 f2 : Int, 2 ≤ l000_triangle_l1_residual f0 f1 f2) := by
  exact ⟨triangle_primal_witness_l1_eq_two, triangle_dual_pairing_eq_two,
    triangle_dual_witness_divergence_free, triangle_dual_witness_linf_le_one,
    triangle_defect_lower_bound⟩
end TriangleReplay

namespace KappaWellDefined
/-
Paper 000, Tier 2: closure descent is well-defined.

Changing a representative by an exact repair h' = h + d0 alpha does not
change d1 h, provided d1 is additive and d1(d0 alpha)=0.
-/

theorem kappa_well_defined {C0 C1 C2 : Type}
    [Add C1] [Add C2] [Zero C2]
    (d0 : C0 → C1) (d1 : C1 → C2)
    (d1_add : ∀ x y : C1, d1 (x + y) = d1 x + d1 y)
    (d1_d0_zero : ∀ α : C0, d1 (d0 α) = 0)
    (zero_right : ∀ z : C2, z + 0 = z)
    (h h' : C1) (α : C0)
    (hrep : h' = h + d0 α) :
    d1 h' = d1 h := by
  rw [hrep, d1_add, d1_d0_zero, zero_right]
end KappaWellDefined

namespace ExactSequence
/-
Paper 000, Tier 2: exact sequence by construction.

For any descended closure map kappa : Q1 -> Z, define H1 as its kernel
and im(kappa) as its range.  The inclusion H1 -> Q1 lands exactly in
the kernel of the projection Q1 -> im(kappa), and that projection is
surjective by definition of range.
-/

def l000_Kernel {Q Z : Type} [Zero Z] (kappa : Q → Z) : Type :=
  {q : Q // kappa q = 0}

def l000_Range {Q Z : Type} (kappa : Q → Z) : Type :=
  {z : Z // ∃ q : Q, kappa q = z}

def l000_kernel_inclusion {Q Z : Type} [Zero Z] (kappa : Q → Z) :
    l000_Kernel kappa → Q :=
  fun k => k.1

def l000_kappa_to_range {Q Z : Type} (kappa : Q → Z) :
    Q → l000_Range kappa :=
  fun q => ⟨kappa q, ⟨q, rfl⟩⟩

theorem kernel_range_exact_by_construction {Q Z : Type} [Zero Z] (kappa : Q → Z) :
    (∀ k : l000_Kernel kappa,
        kappa (l000_kernel_inclusion kappa k) = 0)
      ∧ (∀ q : Q,
        kappa q = 0 → ∃ k : l000_Kernel kappa,
          l000_kernel_inclusion kappa k = q)
      ∧ (∀ r : l000_Range kappa,
        ∃ q : Q, l000_kappa_to_range kappa q = r) := by
  constructor
  · intro k
    exact k.2
  constructor
  · intro q hq
    exact ⟨⟨q, hq⟩, rfl⟩
  · intro r
    rcases r with ⟨z, ⟨q, hq⟩⟩
    cases hq
    exact ⟨q, rfl⟩
end ExactSequence

namespace ClosureRatioBound
/-
Paper 000, Tier 2: closure-ratio bound.

This natural-number kernel records the guarded arithmetic content of
Theorem E: if Gamma <= ||d1|| * Phi, then the integer-scaled ratio
Gamma / Phi is bounded by ||d1||.
-/

theorem closure_ratio_bound (phi gamma opNorm : Nat)
    (_hphi : 0 < phi)
    (operator_bound : gamma ≤ opNorm * phi) :
    gamma / phi ≤ opNorm := by
  exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using operator_bound)
end ClosureRatioBound

namespace ObserverPassivity
/-
Paper 000, Tier 3: observer passivity / no creation.

The observer quotient supplies the passivity inequality
PhiO (O q) <= Phi q.  The theorem packages the inequality and the
strict-positive contrapositive: an observed positive obstruction must
come from a positive core obstruction.
-/

theorem observer_passivity {Q R : Type}
    (O : Q → R) (Phi : Q → Nat) (PhiO : R → Nat)
    (passive : ∀ q : Q, PhiO (O q) ≤ Phi q)
    (q : Q) :
    PhiO (O q) ≤ Phi q ∧ (0 < PhiO (O q) → 0 < Phi q) := by
  constructor
  · exact passive q
  · intro hpositive
    have hle : PhiO (O q) ≤ Phi q := passive q
    exact Nat.lt_of_lt_of_le hpositive hle
end ObserverPassivity

namespace ObserverFamilyPoset
/-
Paper 000, Tier 3: declared observer-family kernel order.

An observer is represented by its report type and report map.  Kernel
inclusion O <= P means that whenever O identifies two core classes, P
also identifies them.  This relation is reflexive and transitive, and
antisymmetry holds after quotienting observers by equality of kernels.
-/

structure l000_Observer (Q : Type) where
  Report : Type
  map : Q → Report

def l000_KernelLe {Q : Type} (O P : l000_Observer Q) : Prop :=
  ∀ x y : Q, O.map x = O.map y → P.map x = P.map y

def l000_SameKernel {Q : Type} (O P : l000_Observer Q) : Prop :=
  l000_KernelLe O P ∧ l000_KernelLe P O

theorem observer_kernel_preorder {Q I : Type}
    (family : I → l000_Observer Q) :
    (∀ i : I, l000_KernelLe (family i) (family i))
      ∧ (∀ i j k : I,
        l000_KernelLe (family i) (family j) →
        l000_KernelLe (family j) (family k) →
        l000_KernelLe (family i) (family k))
      ∧ (∀ i j : I,
        l000_KernelLe (family i) (family j) →
        l000_KernelLe (family j) (family i) →
        l000_SameKernel (family i) (family j)) := by
  constructor
  · intro i x y hxy
    exact hxy
  constructor
  · intro i j k hij hjk x y hxy
    exact hjk x y (hij x y hxy)
  · intro i j hij hji
    exact ⟨hij, hji⟩

theorem observer_same_kernel_equivalence {Q : Type} :
    Equivalence (@l000_SameKernel Q) := by
  constructor
  · intro O
    exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  · intro O P h
    exact ⟨h.2, h.1⟩
  · intro O P R hOP hPR
    exact ⟨
      fun x y hxy => hPR.1 x y (hOP.1 x y hxy),
      fun x y hxy => hOP.2 x y (hPR.2 x y hxy)
    ⟩
end ObserverFamilyPoset

namespace GrammarBound
open Classical

set_option linter.unusedVariables false

/-!
Paper 000, Tier 3: grammar cardinality / observer resolution bound.

The visible report classes of a deterministic finite grammar are bounded
by the grammar list that contains them.  Consequently, if the core class
list is longer than the grammar, an injective report assignment is
impossible: at least two core classes must be identified by grammar
(Proposition O6, Pigeonhole Principle).

This implementation is 100% self-contained in pure Lean 4 core,
using canonical finite types `Fin n` and `List`, with zero Mathlib dependencies.
-/

theorem grammar_bound {Report : Type} (visible grammar : List Report)
    (visible_subgrammar : visible.Sublist grammar) :
    visible.length ≤ grammar.length :=
  List.Sublist.length_le visible_subgrammar

/-- Theorem `grammar_cardinality_bound` (Proposition O6 / I7):
    The visible report count of any subgrammar cannot exceed total grammar capacity. -/
theorem grammar_cardinality_bound {Report : Type} (visible grammar : List Report)
    (visible_subgrammar : visible.Sublist grammar) :
    visible.length ≤ grammar.length :=
  grammar_bound visible grammar visible_subgrammar

theorem grammar_no_injective_visible_count_if_over_capacity {Core Report : Type}
    (classes : List Core) (visible grammar : List Report)
    (visible_subgrammar : visible.Sublist grammar)
    (over_capacity : grammar.length < classes.length) :
    ¬ classes.length ≤ visible.length := by
  intro injective_visible_count
  have hbound : visible.length ≤ grammar.length :=
    grammar_bound visible grammar visible_subgrammar
  exact Nat.not_lt_of_ge (Nat.le_trans injective_visible_count hbound) over_capacity

/-- Helper: Decrement an index strictly greater than a pivot `i`. -/
def fin_pred_val (i : Nat) (j : Nat) : Nat :=
  if j < i then j else j - 1

theorem fin_pred_val_inj (i j1 j2 : Nat) (hj1 : j1 ≠ i) (hj2 : j2 ≠ i)
    (h_eq : fin_pred_val i j1 = fin_pred_val i j2) : j1 = j2 := by
  dsimp [fin_pred_val] at h_eq
  split at h_eq <;> split at h_eq
  · omega
  · omega
  · omega
  · omega

/-- Projective removal of one element from `Fin (n + 1)`. -/
def fin_pred_above {n : Nat} (i : Fin (n + 1)) (j : Fin (n + 1)) (hne : j ≠ i) : Fin n :=
  ⟨fin_pred_val i.1 j.1, by
    dsimp [fin_pred_val]
    split
    · have hj := j.2
      have hi := i.2
      omega
    · have hj := j.2
      have hi := i.2
      have hne_val : j.1 ≠ i.1 := fun h => hne (Fin.ext h)
      omega⟩

theorem fin_pred_above_inj {n : Nat} (i : Fin (n + 1)) (j1 j2 : Fin (n + 1))
    (h1 : j1 ≠ i) (h2 : j2 ≠ i)
    (heq : fin_pred_above i j1 h1 = fin_pred_above i j2 h2) :
    j1 = j2 := by
  have heq_val : (fin_pred_above i j1 h1).1 = (fin_pred_above i j2 h2).1 :=
    congrArg Fin.val heq
  dsimp [fin_pred_above] at heq_val
  have hne1 : j1.1 ≠ i.1 := fun h => h1 (Fin.ext h)
  have hne2 : j2.1 ≠ i.1 := fun h => h2 (Fin.ext h)
  apply Fin.ext
  exact fin_pred_val_inj i.1 j1.1 j2.1 hne1 hne2 heq_val

/-- Core Combinatorial Pigeonhole: No map from `Fin n` to `Fin m` with `m < n` can be injective. -/
theorem not_injective_fin_of_lt : ∀ (m n : Nat), m < n → ∀ (f : Fin n → Fin m), ¬ Function.Injective f
  | 0, n, hlt, f => by
    intro h_inj
    have x : Fin n := ⟨0, hlt⟩
    exact Fin.elim0 (f x)
  | m + 1, 0, hlt, f => by
    omega
  | m + 1, n + 1, hlt, f => by
    intro h_inj
    let target := f ⟨0, Nat.succ_pos n⟩
    have h_ne : ∀ (x : Fin n), f ⟨x.1 + 1, Nat.succ_lt_succ x.2⟩ ≠ target := by
      intro x h_eq
      have h_same : (⟨x.1 + 1, Nat.succ_lt_succ x.2⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ :=
        h_inj h_eq
      have hval := congrArg Fin.val h_same
      dsimp at hval
      omega
    let g : Fin n → Fin m := fun x =>
      fin_pred_above target (f ⟨x.1 + 1, Nat.succ_lt_succ x.2⟩) (h_ne x)
    have g_inj : Function.Injective g := by
      intro x y hgy
      have hf_eq : f ⟨x.1 + 1, Nat.succ_lt_succ x.2⟩ = f ⟨y.1 + 1, Nat.succ_lt_succ y.2⟩ :=
        fin_pred_above_inj target _ _ (h_ne x) (h_ne y) hgy
      have hxy := h_inj hf_eq
      have hval := congrArg Fin.val hxy
      dsimp at hval
      apply Fin.ext
      omega
    have h_lt_mn : m < n := by omega
    exact not_injective_fin_of_lt m n h_lt_mn g g_inj

/-- Existence of an explicit collision in over-capacity assignments. -/
theorem fin_collision_of_lt {n m : Nat} (hlt : m < n) (f : Fin n → Fin m) :
    ∃ x y : Fin n, x ≠ y ∧ f x = f y := by
  apply byContradiction
  intro hcollision
  have hinj : Function.Injective f := by
    intro x y hxy
    apply byContradiction
    intro hne
    exact hcollision ⟨x, y, hne, hxy⟩
  exact not_injective_fin_of_lt m n hlt f hinj

/-- Combinatorial Pigeonhole Collision: Any map from `Fin n` to `Fin m` with `m < n` admits a collision. -/
theorem fin_pigeonhole_collision {n m : Nat} (hlt : m < n) (f : Fin n → Fin m) :
    ∃ x y : Fin n, x ≠ y ∧ f x = f y :=
  fin_collision_of_lt hlt f

/-- Proposition O6 / I7 Pigeonhole Resolution Limit:
    Any report mapping with fewer available reports than input states cannot be injective. -/
theorem pigeonhole_resolution_limit {n m : Nat} (hlt : m < n) (f : Fin n → Fin m) :
    ∃ x y : Fin n, x ≠ y ∧ f x = f y :=
  fin_collision_of_lt hlt f

/-- Backward-compatible alias for non-injectivity under over-capacity. -/
theorem not_injective_of_card_lt {m n : Nat} (h : m < n) (f : Fin n → Fin m) :
    ¬ Function.Injective f :=
  not_injective_fin_of_lt m n h f

/-- Backward-compatible alias for collision existence under over-capacity. -/
theorem grammar_collision_of_card_lt {m n : Nat} (h : m < n) (f : Fin n → Fin m) :
    ∃ x y : Fin n, x ≠ y ∧ f x = f y :=
  fin_collision_of_lt h f
end GrammarBound

namespace ConstructorIncrement
/-
Paper 000, Tier 3: Constructor Increment Factorization and Subcategory Boundary.
Formalization of Lemma S6 (PL-000-1) morphism factorization and Conjecture K2 subcategory boundary.

Note on claim scoping:
- Candidate constructor increment generation and certificate minimality under ≤_cert
  is evaluated computationally in Python (`code/search_s6_countermodel.py`).
- This module supplies the structural morphism factorization theorems on confluent
  increments and demonstrates in a finite model that unconstrained factorization fails.
-/

structure RawSystem (V C : Type) where
  profile : V → Nat
  action : C → V → V

def ContextWitness {V C : Type} (S : RawSystem V C) (x y : V) (c : C) : Prop :=
  S.profile x = S.profile y ∧ S.profile (S.action c x) ≠ S.profile (S.action c y)

def CongSystem {V C : Type} (S : RawSystem V C) : Prop :=
  ∀ x y c, ¬ ContextWitness S x y c

structure SystemHom {V_S V_T C : Type} (S : RawSystem V_S C) (T : RawSystem V_T C) where
  toFun : V_S → V_T
  congruence_preserving : ∀ x y, S.profile x = S.profile y → T.profile (toFun x) = T.profile (toFun y)
  action_intertwining : ∀ c x, toFun (S.action c x) = T.action c (toFun x)

def HomEq {V_S V_T C : Type} {S : RawSystem V_S C} {T : RawSystem V_T C}
    (f g : SystemHom S T) : Prop :=
  ∀ x, f.toFun x = g.toFun x

def ConfluentIncrement {V_S V_S' C : Type}
    (S : RawSystem V_S C) (S' : RawSystem V_S' C) (eta : SystemHom S S') : Prop :=
  ∀ {V_M : Type} (M : RawSystem V_M C),
    CongSystem M →
    ∀ (f : SystemHom S M),
      (∀ u v, eta.toFun u = eta.toFun v → f.toFun u = f.toFun v) ∧
      (∀ y, ∃ x, eta.toFun x = y)

-- Theorem: On a confluent constructor increment, factorization exists and is unique.
theorem confluent_increment_initiality
    {V_S V_S' V_M C : Type}
    {S : RawSystem V_S C} {S' : RawSystem V_S' C} {M : RawSystem V_M C}
    (eta : SystemHom S S') (f : SystemHom S M)
    (h_ker : ∀ u v, eta.toFun u = eta.toFun v → f.toFun u = f.toFun v)
    (h_surj : ∀ y, ∃ x, eta.toFun x = y) :
    ∃ (f_bar_fun : V_S' → V_M),
      (∀ x, f_bar_fun (eta.toFun x) = f.toFun x) ∧
      (∀ (g : V_S' → V_M), (∀ x, g (eta.toFun x) = f.toFun x) → g = f_bar_fun) := by
  have h_bar : ∃ f_bar : V_S' → V_M, ∀ x, f_bar (eta.toFun x) = f.toFun x := by
    let f_bar := fun y => f.toFun (Classical.choose (h_surj y))
    refine ⟨f_bar, ?_⟩
    intro x
    have h_eq := Classical.choose_spec (h_surj (eta.toFun x))
    exact h_ker (Classical.choose (h_surj (eta.toFun x))) x h_eq
  rcases h_bar with ⟨f_bar, h_fac⟩
  refine ⟨f_bar, h_fac, ?_⟩
  intro g hg
  funext y
  rcases h_surj y with ⟨x, rfl⟩
  rw [hg x, h_fac x]

-- Full SystemHom Factorization Theorem
theorem confluent_system_hom_factorization
    {V_S V_S' V_M C : Type}
    {S : RawSystem V_S C} {S' : RawSystem V_S' C} {M : RawSystem V_M C}
    (eta : SystemHom S S') (f : SystemHom S M)
    (h_ker : ∀ u v, eta.toFun u = eta.toFun v → f.toFun u = f.toFun v)
    (h_surj : ∀ y, ∃ x, eta.toFun x = y)
    (h_prof_desc : ∀ y1 y2 x1 x2, eta.toFun x1 = y1 → eta.toFun x2 = y2 →
      S'.profile y1 = S'.profile y2 → S.profile x1 = S.profile x2)
    (h_act_lift : ∀ c x, S'.action c (eta.toFun x) = eta.toFun (S.action c x)) :
    ∃ (f_bar : SystemHom S' M),
      (∀ x, f_bar.toFun (eta.toFun x) = f.toFun x) := by
  rcases confluent_increment_initiality eta f h_ker h_surj with ⟨f_bar_fun, h_fac, _⟩
  have h_cp : ∀ y1 y2, S'.profile y1 = S'.profile y2 → M.profile (f_bar_fun y1) = M.profile (f_bar_fun y2) := by
    intro y1 y2 h_py
    rcases h_surj y1 with ⟨x1, rfl⟩
    rcases h_surj y2 with ⟨x2, rfl⟩
    rw [h_fac x1, h_fac x2]
    have h_sx : S.profile x1 = S.profile x2 := h_prof_desc (eta.toFun x1) (eta.toFun x2) x1 x2 rfl rfl h_py
    exact f.congruence_preserving x1 x2 h_sx
  have h_ai : ∀ c y, f_bar_fun (S'.action c y) = M.action c (f_bar_fun y) := by
    intro c y
    rcases h_surj y with ⟨x, rfl⟩
    rw [h_fac x]
    rw [h_act_lift c x]
    rw [h_fac (S.action c x)]
    exact f.action_intertwining c x
  refine ⟨⟨f_bar_fun, h_cp, h_ai⟩, h_fac⟩

-- Theorem: Countermodel demonstrating that unconstrained initiality fails.
theorem unconstrained_initiality_fails :
    ∃ (V_S V_S' V_M : Type) (C : Type)
      (S : RawSystem V_S C) (S' : RawSystem V_S' C) (M : RawSystem V_M C)
      (eta : SystemHom S S') (f : SystemHom S M),
      CongSystem M ∧
      (¬ ∃ (f_bar : V_S' → V_M), ∀ x, f_bar (eta.toFun x) = f.toFun x) := by
  let V_S := Bool
  let V_S' := Unit
  let V_M := Bool
  let C := Unit
  let S : RawSystem V_S C := {
    profile := fun b => if b then 1 else 0,
    action := fun _ b => b
  }
  let S' : RawSystem V_S' C := {
    profile := fun _ => 0,
    action := fun _ _ => ()
  }
  let M : RawSystem V_M C := {
    profile := fun b => if b then 1 else 0,
    action := fun _ b => b
  }
  let eta : SystemHom S S' := {
    toFun := fun _ => (),
    congruence_preserving := fun _ _ _ => rfl,
    action_intertwining := fun _ _ => rfl
  }
  let f : SystemHom S M := {
    toFun := id,
    congruence_preserving := fun _ _ h => h,
    action_intertwining := fun _ _ => rfl
  }
  have h_M_cong : CongSystem M := by
    intro x y c h_wit
    rcases h_wit with ⟨h_eq, h_neq⟩
    dsimp [M] at h_eq h_neq
    exact h_neq h_eq
  refine ⟨V_S, V_S', V_M, C, S, S', M, eta, f, h_M_cong, ?_⟩
  intro ⟨f_bar, h_fac⟩
  have h_true := h_fac true
  have h_false := h_fac false
  dsimp [eta, f] at h_true h_false
  have h_contra : true = false := by
    calc true = id true := rfl
      _ = f_bar () := h_true.symm
      _ = id false := h_false
      _ = false := rfl
  cases h_contra
end ConstructorIncrement

end Aleph.Models.CodaAxiomatics

#print axioms Aleph.Models.CodaAxiomatics.TriangleReplay.triangle_replay_closure_constant
#print axioms Aleph.Models.CodaAxiomatics.TriangleReplay.triangle_d1_d0_eq_zero
#print axioms Aleph.Models.CodaAxiomatics.TriangleReplay.triangle_d1_delta_eq_two
#print axioms Aleph.Models.CodaAxiomatics.TriangleReplay.triangle_gamma2_eq_two
#print axioms Aleph.Models.CodaAxiomatics.TriangleReplay.triangle_l1_dominates_closure
#print axioms Aleph.Models.CodaAxiomatics.TriangleReplay.triangle_primal_witness_l1_eq_two
#print axioms Aleph.Models.CodaAxiomatics.TriangleReplay.triangle_dual_pairing_eq_two
#print axioms Aleph.Models.CodaAxiomatics.TriangleReplay.triangle_dual_witness_divergence_free
#print axioms Aleph.Models.CodaAxiomatics.TriangleReplay.triangle_dual_witness_linf_le_one
#print axioms Aleph.Models.CodaAxiomatics.TriangleReplay.triangle_dual_witness_linf_eq_one
#print axioms Aleph.Models.CodaAxiomatics.TriangleReplay.triangle_defect_lower_bound
#print axioms Aleph.Models.CodaAxiomatics.TriangleReplay.triangle_rcl_eq_one
#print axioms Aleph.Models.CodaAxiomatics.TriangleReplay.triangle_replay_certificate
#print axioms Aleph.Models.CodaAxiomatics.KappaWellDefined.kappa_well_defined
#print axioms Aleph.Models.CodaAxiomatics.ExactSequence.kernel_range_exact_by_construction
#print axioms Aleph.Models.CodaAxiomatics.ClosureRatioBound.closure_ratio_bound
#print axioms Aleph.Models.CodaAxiomatics.ObserverPassivity.observer_passivity
#print axioms Aleph.Models.CodaAxiomatics.ObserverFamilyPoset.observer_kernel_preorder
#print axioms Aleph.Models.CodaAxiomatics.ObserverFamilyPoset.observer_same_kernel_equivalence
#print axioms Aleph.Models.CodaAxiomatics.GrammarBound.grammar_bound
#print axioms Aleph.Models.CodaAxiomatics.GrammarBound.grammar_cardinality_bound
#print axioms Aleph.Models.CodaAxiomatics.GrammarBound.grammar_no_injective_visible_count_if_over_capacity
#print axioms Aleph.Models.CodaAxiomatics.GrammarBound.fin_pred_val_inj
#print axioms Aleph.Models.CodaAxiomatics.GrammarBound.fin_pred_above_inj
#print axioms Aleph.Models.CodaAxiomatics.GrammarBound.not_injective_fin_of_lt
#print axioms Aleph.Models.CodaAxiomatics.GrammarBound.fin_collision_of_lt
#print axioms Aleph.Models.CodaAxiomatics.GrammarBound.fin_pigeonhole_collision
#print axioms Aleph.Models.CodaAxiomatics.GrammarBound.pigeonhole_resolution_limit
#print axioms Aleph.Models.CodaAxiomatics.GrammarBound.not_injective_of_card_lt
#print axioms Aleph.Models.CodaAxiomatics.GrammarBound.grammar_collision_of_card_lt
#print axioms Aleph.Models.CodaAxiomatics.ConstructorIncrement.confluent_increment_initiality
#print axioms Aleph.Models.CodaAxiomatics.ConstructorIncrement.confluent_system_hom_factorization
#print axioms Aleph.Models.CodaAxiomatics.ConstructorIncrement.unconstrained_initiality_fails
