import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Fractions

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal
open Rigidity WithZero Series Point Filter
open Polynomial (aeval)

variable {k E : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing E] [Algebra k E] [IsFunctionRing k E]
  {G : Type} [Group G] [Fintype G] [MulSemiringAction G E] [SMulCommClass G k E] {n g : ℕ}

theorem Coordinate.exists_residue_eq (j : Coordinate k G n E) (f a : E) {P : Point k E} (hP : j.x ∈ P.stalk 0)
    (ha : a ∈ P.stalk 0) (s : Finset (Point k E)) : ∃ w, (∀ Q : Point k E, j.x ∈ Q.stalk 0 → w ∈ Q.stalk 0) ∧
      P.eval w = P.eval a ∧ (∀ Q ∈ s, Q ≠ P → j.x ∈ Q.stalk 0 → Q.eval w = 0) ∧
      Series.residue (j.expand (f * w)) = P.residue j.x (f * a) := by
  classical
  have hx := j.isNonconstant
  choose b hb using fun Q : Point k E => Q.exists_mem_stalk f
  obtain ⟨w, h₁, h₂⟩ := hx.exists_single hP a (-b P - 1) (m := fun Q => if Q ∉ s ∧ f ∈ Q.stalk 0 then 0 else -b Q - 1)
    ((s.eventually_cofinite_notMem.and (eventually_mem_stalk k f)).mono fun Q h => by simp [h])
  refine ⟨w, fun Q hQ => ?_, coeff_congr h₁, fun Q h e hQ => coeff_eq_zero (h₂ Q e hQ) (by simp [h]; omega), ?_⟩
  · rcases eq_or_ne Q P with rfl | e
    · exact (Submodule.sub_mem_iff_left _ ha).1 (mem_of_le h₁)
    · exact mem_of_le (h₂ Q e hQ) (by split_ifs <;> omega)
  rw [j.residue_expand _ {P} (by simpa) fun Q e hQ => ?_, Finset.sum_singleton, ← sub_eq_zero, ← map_sub, ← mul_sub]
  · have := ordDiff_nonneg hx hP
    exact Point.residue_eq_zero hx (Point.mul_mem (hb P) h₁)
  have := ordDiff_nonneg hx hQ
  have hw := h₂ Q (by simpa using e) hQ
  split_ifs at hw with h
  exacts [Point.residue_eq_zero hx (Point.mul_mem h.2 hw), Point.residue_eq_zero hx (Point.mul_mem (hb Q) hw)]

namespace Gluing
variable {X : Gluing k E} {P Q : Point k E} {f h x : E} {l m : ℕ}

@[simp] theorem partner_mem_iff : X.partner P ∈ X.branches ↔ P ∈ X.branches := by simp [mem_branches, eq_comm]

theorem partner_mem (hP : P ∈ X.branches) : X.partner P ∈ X.branches := partner_mem_iff.2 hP

theorem partner_ne (hP : P ∈ X.branches) : X.partner P ≠ P := (X.mem_branches P).1 hP

theorem partner_eq (hP : P ∉ X.branches) : X.partner P = P := by simpa [mem_branches] using hP

theorem partner_eq_iff : X.partner P = Q ↔ P = X.partner Q := Function.Involutive.eq_iff X.partner_partner

theorem regular_partner : X.regular (X.partner P) = X.regular P := by
  ext f; simp only [mem_regular, partner_partner]; grind

theorem regular_of_notMem (hP : P ∉ X.branches) : X.regular P = P.stalk 0 := by ext; simp [mem_regular, partner_eq hP]

theorem eval_partner (hf : f ∈ X.regular P) : (X.partner P).eval f = P.eval f := hf.2.2

theorem mem_regular_of_vanishing (h₁ : f ∈ P.stalk (-1)) (h₂ : f ∈ (X.partner P).stalk (-1)) : f ∈ X.regular P :=
  X.mem_regular.2 ⟨mem_of_le h₁, mem_of_le h₂, by rw [coeff_eq_zero h₁, coeff_eq_zero h₂]⟩

theorem mul_mem_regular (hf : f ∈ X.regular P) (hh : h ∈ X.regular P) : f * h ∈ X.regular P :=
  X.mem_regular.2 ⟨Point.mul_mem hf.1 hh.1, Point.mul_mem hf.2.1 hh.2.1, by
    rw [eval_mul hf.1 hh.1, eval_mul hf.2.1 hh.2.1, eval_partner hf, eval_partner hh]⟩

theorem canonical_of_mem (hP : P ∈ X.branches) : X.canonical x P = P.ordDiff x + 1 := by simp [canonical, hP]

theorem canonical_of_notMem (hP : P ∉ X.branches) : X.canonical x P = P.ordDiff x := by simp [canonical, hP]

variable (X x P) in
theorem canonical_bounds : P.ordDiff x ≤ X.canonical x P ∧ X.canonical x P ≤ P.ordDiff x + 1 := by
  unfold canonical; split_ifs <;> omega

variable (X x) in
theorem eventually_canonical : ∀ᶠ P in cofinite, X.canonical x P = 0 :=
  (X.branches.eventually_cofinite_notMem.and (eventually_ordDiff k x)).mono fun _ h => by simp [canonical, h]

variable (X x) in
def critical : Finset (Point k E) :=
  Set.Finite.toFinset (s := {P | 0 < X.canonical x P}) <|
    (eventually_cofinite.1 (X.eventually_canonical x)).subset fun P (h : 0 < X.canonical x P) => h.ne'

theorem mem_critical : P ∈ X.critical x ↔ 0 < X.canonical x P := Set.Finite.mem_toFinset _

variable (X x m) in
def affineForms : Submodule k E where
  carrier := {f | ∀ P : Point k E, x ∈ P.stalk 0 → X.IsDifferentialAt x m f P}
  zero_mem' _ _ := ⟨zero_mem _, by simp⟩
  add_mem' hf hh P hP := ⟨add_mem (hf P hP).1 (hh P hP).1, fun e => by simp [(hf P hP).2 e, (hh P hP).2 e, mul_add]⟩
  smul_mem' a f hf P hP := ⟨Submodule.smul_mem _ _ (hf P hP).1, fun e => by simp [(hf P hP).2 e, mul_left_comm]⟩

theorem IsDifferentialAt.mem_of_node (hf : X.IsDifferentialAt x m f P) (hP : P ∈ X.branches) :
    f ∈ P.stalk (m * (P.ordDiff x + 1)) := canonical_of_mem (x := x) hP ▸ hf.1

variable {j : Coordinate k G n E} {W : Cover G n k}

theorem finite_of_critical (hP : 0 < X.canonical j.x P) : j.x ∈ P.stalk 0 :=
  mem_of_ordDiff j.isNonconstant (by have := X.canonical_bounds P j.x; omega)

variable (X) in
theorem canonical_nonneg (hP : j.x ∈ P.stalk 0) : 0 ≤ X.canonical j.x P :=
  (ordDiff_nonneg j.isNonconstant hP).trans (X.canonical_bounds P j.x).1

theorem canonical_eq_zero (hP : j.x ∈ P.stalk 0) (h : P ∉ X.critical j.x) : X.canonical j.x P = 0 :=
  le_antisymm (not_lt.1 (mt mem_critical.2 h)) (X.canonical_nonneg hP)

theorem forall_mem_regular (hx : ∀ P ∈ X.branches, x ∈ P.stalk 0) :
    (∀ P : Point k E, x ∈ P.stalk 0 → f ∈ X.regular P) ↔
      (∀ P : Point k E, x ∈ P.stalk 0 → f ∈ P.stalk 0) ∧ ∀ P ∈ X.branches, (X.partner P).eval f = P.eval f := by
  refine ⟨fun h => ⟨fun P hP => (h P hP).1, fun P hP => eval_partner (h P (hx P hP))⟩, fun h P hP => ?_⟩
  by_cases e : P ∈ X.branches
  · exact ⟨h.1 P hP, h.1 _ (hx _ (partner_mem e)), h.2 P e⟩
  · exact regular_of_notMem e ▸ h.1 P hP

variable (X j) in
theorem exists_presents (hG : ∀ (γ : G) P, X.partner (γ • P) = γ • X.partner P)
    (hx : ∀ P ∈ X.branches, j.x ∈ X.regular P) : ∃ W, X.Presents j W := by
  classical
  have fin (P : Point k E) (h : P ∈ X.branches) : j.x ∈ P.stalk 0 := (hx P h).1
  let R : Subalgebra k E :=
    { carrier := {f | ∀ P : Point k E, j.x ∈ P.stalk 0 → f ∈ X.regular P}
      mul_mem' a b P h := mul_mem_regular (a P h) (b P h)
      add_mem' a b P h := add_mem (a P h) (b P h)
      algebraMap_mem' a P _ := by simp [mem_regular] }
  have small {f : E} (h : ∀ P : Point k E, j.x ∈ P.stalk 0 → f ∈ P.stalk 0 ∧ (P ∈ X.branches → P.eval f = 0)) : f ∈ R :=
    (forall_mem_regular fin).2 ⟨fun P e => (h P e).1, fun P e => by
      rw [(h P (fin P e)).2 e, (h _ (fin _ (partner_mem e))).2 (partner_mem e)]⟩
  refine ⟨⟨R.map j.expand, ⟨j.x, (forall_mem_regular fin).2 ⟨fun _ => id, fun P e => eval_partner (hx P e)⟩, j.expand_x⟩,
    ?_, ?_⟩, le_antisymm ?_ ?_, fin, fun f => j.injective.mem_set_image⟩
  · rintro γ _ ⟨f, hf, rfl⟩
    refine ⟨γ • f, (MulAction.surjective γ).forall.2 fun P hP => ?_, j.expand_smul γ f⟩
    obtain ⟨a, b, c⟩ := X.mem_regular.1 (hf P (by simpa using hP))
    simp [mem_regular, hG, a, b, smul_eval γ a, smul_eval γ b, c]
  · obtain ⟨m, hm⟩ := j.exists_sub_mem_degreeLE X.branches
    have h₁ : Disjoint (R.map j.expand).toSubmodule (degreeLE G n k (-1)) := Submodule.disjoint_def.2 <| by
      rintro _ ⟨f, hf, rfl⟩ h
      replace h := j.expand_mem_degreeLE.1 h
      rw [IsFunctionRing.eq_zero (k := k) f fun c => ?_, map_zero]
      obtain ⟨i, rfl⟩ := j.exists_pole_component c
      rw [restrict_eq_eval _ fun v => (j.finite_or_pole _).elim (fun e => (hf _ e).1) fun ⟨i, e⟩ => e ▸ mem_of_le (h i),
        coeff_eq_zero (h i), map_zero]
    have h₂ : Codisjoint (degreeLE G n k m) ((R.map j.expand).toSubmodule ⊔ degreeLE G n k (-1)) :=
      codisjoint_iff_le_sup.2 fun a _ => let ⟨f, e, hf⟩ := hm a
        Submodule.mem_sup.2 ⟨_, e, j.expand f, Submodule.mem_sup_left ⟨f, small hf, rfl⟩, sub_add_cancel ..⟩
    obtain ⟨C, hC, h₂⟩ := h₂.exists_isCompl
    have H := h₁.isCompl_sup_right_of_isCompl_sup_left h₂.symm
    exact ⟨Submodule.projection _ _ H, m, ⟨Submodule.projection_apply_mem H, fun _ => Submodule.projection_apply_of_mem_left H⟩,
      fun f hf => (Submodule.projection_apply_eq_zero_iff H).2 (Submodule.mem_sup_left hf),
      fun f => sup_le (degreeLE_mono (by omega)) hC (Submodule.sub_projection_mem H f)⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨p, hp, h⟩ := exists_aeval_mul_mem j.x f (m := fun P => if P ∈ X.branches then -1 else 0)
      (X.branches.eventually_cofinite_notMem.mono fun _ h => by simp [h])
    exact ⟨p, hp, _, small fun P e => ⟨mem_of_le (h P e) (by split_ifs <;> omega),
      fun b => coeff_eq_zero (h P e) (by simp [b])⟩, by simp [j.expand_aeval]⟩
  · rintro a ⟨p, hp, f, -, e⟩
    obtain ⟨f, rfl⟩ := (j.isNonconstant.isUnit_aeval hp.ne_zero).dvd (a := f)
    exact ⟨f, (isUnit_poly hp).mul_left_cancel (by simpa [j.expand_aeval] using e)⟩

namespace Presents
variable (H : X.Presents j W)
include H

theorem finite_partner (hP : j.x ∈ P.stalk 0) : j.x ∈ (X.partner P).stalk 0 := by
  by_cases e : P ∈ X.branches
  exacts [H.finite _ (partner_mem e), (partner_eq e).symm ▸ hP]

theorem canonical_pos (hP : P ∈ X.branches) : 0 < X.canonical j.x P := by
  have := ordDiff_nonneg j.isNonconstant (H.finite P hP)
  rw [canonical_of_mem hP]; omega

theorem mem_critical (hP : P ∈ X.branches) : P ∈ X.critical j.x := Gluing.mem_critical.2 (H.canonical_pos hP)

theorem pole_notMem (i : G × Fin n) : j.pole i ∉ X.branches := mt (H.finite _) (j.notMem_pole i)

theorem canonical_pole (i : G × Fin n) : X.canonical j.x (j.pole i) = -2 := by
  rw [canonical_of_notMem (H.pole_notMem i), j.ordDiff_pole]

theorem mem_ring_iff : j.expand f ∈ W.ring ↔
    (∀ P : Point k E, j.x ∈ P.stalk 0 → f ∈ P.stalk 0) ∧ ∀ P ∈ X.branches, (X.partner P).eval f = P.eval f := by
  rw [H.mem_ring, forall_mem_regular H.finite]

theorem eval_partner (hf : j.expand f ∈ W.ring) (P : Point k E) : (X.partner P).eval f = P.eval f := by
  by_cases e : P ∈ X.branches
  exacts [(H.mem_ring_iff.1 hf).2 P e, by rw [partner_eq e]]

theorem eval_partner_x (P : Point k E) : (X.partner P).eval j.x = P.eval j.x :=
  H.eval_partner (j.expand_x ▸ W.coord_mem) P

theorem mem_ring_of_eval (h₁ : ∀ P : Point k E, j.x ∈ P.stalk 0 → f ∈ P.stalk 0) (h₂ : ∀ P ∈ X.branches, P.eval f = 0) :
    j.expand f ∈ W.ring := H.mem_ring_iff.2 ⟨h₁, fun P e => by rw [h₂ P e, h₂ _ (partner_mem e)]⟩

theorem mem_ring_of_stalk (h : ∀ P : Point k E, j.x ∈ P.stalk 0 → f ∈ P.stalk (P.ordDiff j.x - X.canonical j.x P)) :
    j.expand f ∈ W.ring :=
  H.mem_ring_of_eval (fun P e => mem_of_le (h P e) (sub_nonpos.2 (X.canonical_bounds ..).1))
    fun P e => coeff_eq_zero (h P (H.finite P e)) (by simp [canonical_of_mem e])

theorem exists_of_mem_ring {w : Series G n k} (hw : w ∈ W.ring) : ∃ f, j.expand f = w :=
  H.range_eq.ge (Nodal.ring_le_fractions W hw)

theorem exists_of_mem_dualizing {w : Series G n k} (hw : w ∈ W.dualizing) : ∃ f, j.expand f = w :=
  H.range_eq.ge (W.dualizing_le_fractions hw)

theorem mem_dualizing {f : E} :
    j.expand f ∈ W.dualizing ↔ ∀ P : Point k E, j.x ∈ P.stalk 0 → f ∈ P.stalk (X.canonical j.x P) ∧
      (X.partner P).residue j.x f = -P.residue j.x f := by
  classical
  have hx := j.isNonconstant
  refine ⟨fun hf P hP => ?_, fun hf w hw => ?_⟩
  · have bound : f ∈ P.stalk (X.canonical j.x P) := by
      by_contra h
      obtain ⟨l, hl, hv⟩ := exists_valuation_eq h
      have := X.canonical_bounds P j.x
      obtain ⟨w, a, b, c, d⟩ := j.exists_residue_eq f _ hP (mem_of_le (P.power_mem (P.ordDiff j.x + 1 - l))) X.branches
      refine residue_ne_zero hx (valuation_mul hv (P.valuation_power (P.ordDiff j.x + 1 - l))) ?_
      rw [← d, map_mul]
      refine hf _ (H.mem_ring_of_eval a fun Q hQ => ?_)
      rcases eq_or_ne Q P with rfl | e
      · rw [canonical_of_mem hQ] at hl
        exact b.trans (coeff_eq_zero (Q.power_mem _))
      · exact c Q hQ e (H.finite Q hQ)
    refine ⟨bound, ?_⟩
    by_cases e : P ∉ X.branches
    · rw [partner_eq e, residue_eq_zero hx (canonical_of_notMem (x := j.x) e ▸ bound), neg_zero]
    have (P : Point k E) (hP : j.x ∈ P.stalk 0) : ∃ w, (∀ Q : Point k E, j.x ∈ Q.stalk 0 → w ∈ Q.stalk 0) ∧
        (∀ Q ∈ X.branches, Q.eval w = if Q = P then 1 else 0) ∧
        Series.residue (j.expand f * j.expand w) = P.residue j.x f := by
      obtain ⟨w, a, b, c, d⟩ := j.exists_residue_eq f 1 hP Point.one_mem X.branches
      refine ⟨w, a, fun Q hQ => ?_, by simpa using d⟩
      split_ifs with e
      exacts [by simpa [e] using b, c Q hQ e (H.finite Q hQ)]
    obtain ⟨w, a, b, c⟩ := this P hP
    obtain ⟨w', a', b', c'⟩ := this _ (H.finite_partner hP)
    rw [eq_neg_iff_add_eq_zero, ← c, ← c', ← map_add, ← mul_add, ← map_add]
    exact hf _ (H.mem_ring_iff.2 ⟨fun Q h => add_mem (a' Q h) (a Q h), fun Q hQ => by
      simp [b, b', hQ, partner_eq_iff, add_comm]⟩)
  obtain ⟨w, rfl⟩ := H.exists_of_mem_ring hw
  have reg {P : Point k E} := j.mem_stalk_of_mem_ring hw (P := P)
  rw [← map_mul, j.residue_expand _ X.branches H.finite fun P e hP =>
    residue_eq_zero hx (Point.mul_mem (hf P hP).1 (reg hP) (by simp [canonical_of_notMem e])),
    Finset.sum_congr rfl fun P e => residue_mul hx (mem_of_le (hf P (H.finite P e)).1 (X.canonical_bounds ..).2)
      (reg (H.finite P e))]
  exact Finset.sum_involution (fun P _ => X.partner P) (fun P e => by simp [(hf P (H.finite P e)).2, H.eval_partner hw])
    (fun P e _ => partner_ne e) (fun _ => partner_mem) (by simp)

theorem mem_affineForms_zero : f ∈ X.affineForms j.x 0 ↔ j.expand f ∈ W.ring := by
  rw [H.mem_ring_iff]
  exact ⟨fun h => ⟨fun P e => by simpa using (h P e).1, fun P e => by simpa using (h P (H.finite P e)).2 e⟩,
    fun h P e => ⟨by simpa using h.1 P e, by simpa using h.2 P⟩⟩

theorem mem_affineForms_one : f ∈ X.affineForms j.x 1 ↔ j.expand f ∈ W.dualizing := by
  rw [H.mem_dualizing]
  change (∀ _ _, _ ∧ _) ↔ _
  simp only [forall_and, Nat.cast_one, one_mul]
  refine and_congr_right fun h => forall₂_congr fun P hP => ?_
  have (P : Point k E) (hP) := iteratedResidue_one j.isNonconstant (mem_of_le (h P hP) (X.canonical_bounds ..).2)
  by_cases e : P ∈ X.branches
  · simp [e, this P hP, this _ (H.finite_partner hP)]
  · simp [e, partner_eq e, residue_eq_zero j.isNonconstant (canonical_of_notMem (x := j.x) e ▸ h P hP)]

theorem mul_mem_affineForms (hf : f ∈ X.affineForms j.x l) (hh : h ∈ X.affineForms j.x m) :
    f * h ∈ X.affineForms j.x (l + m) := fun P hP => by
  refine ⟨Point.mul_mem (hf P hP).1 (hh P hP).1 (by push_cast; linarith), fun e => ?_⟩
  have (P : Point k E) (e) := iteratedResidue_mul ((hf P (H.finite P e)).mem_of_node e) ((hh P (H.finite P e)).mem_of_node e)
  rw [this P e, this _ (partner_mem e), (hf P hP).2 e, (hh P hP).2 e]; ring

theorem exists_generator_at (hP : j.x ∈ P.stalk 0) : ∃ η, j.expand η ∈ W.dualizing ∧
    P.valuation η = exp (X.canonical j.x P) ∧ ∀ Q ≠ P, Q ≠ X.partner P → j.x ∈ Q.stalk 0 → η ∈ Q.stalk 0 := by
  classical
  have hx := j.isNonconstant
  have (P : Point k E) (hP : j.x ∈ P.stalk 0) : ∃ η, P.valuation η = exp (X.canonical j.x P) ∧
      (∀ Q ≠ P, j.x ∈ Q.stalk 0 → η ∈ Q.stalk 0) ∧ ∀ Q : Point k E, j.x ∈ Q.stalk 0 →
        η ∈ Q.stalk (X.canonical j.x Q) ∧ Q.residue j.x η = if Q = P then P.residue j.x η else 0 := by
    obtain ⟨η, a, b⟩ := hx.exists_single hP (P.power (X.canonical j.x P)) (X.canonical j.x P - 1) (m := fun _ => 0) (by simp)
    replace a := valuation_eq_of_sub_mem (P.valuation_power _) a
    refine ⟨η, a, b, fun Q hQ => ?_⟩
    split_ifs with e
    · subst e; exact ⟨a.le, rfl⟩
    · exact ⟨mem_of_le (b Q e hQ) (X.canonical_nonneg hQ), residue_eq_zero hx (mem_of_le (b Q e hQ) (ordDiff_nonneg hx hQ))⟩
  obtain ⟨η, a, b, c⟩ := this P hP
  by_cases! e : P ∉ X.branches
  · refine ⟨η, H.mem_dualizing.2 fun Q hQ => ⟨(c Q hQ).1, ?_⟩, a, fun Q h _ => b Q h⟩
    rw [(c Q hQ).2, (c _ (H.finite_partner hQ)).2, residue_eq_zero hx (mem_of_le a.le (canonical_of_notMem e).le)]; simp
  obtain ⟨η', a', b', c'⟩ := this _ (H.finite_partner hP)
  rw [canonical_of_mem (partner_mem e)] at a'
  refine ⟨η - (P.residue j.x η / (X.partner P).residue j.x η') • η', H.mem_dualizing.2 fun Q hQ =>
    ⟨sub_mem (c Q hQ).1 (Submodule.smul_mem _ _ (c' Q hQ).1), ?_⟩,
    valuation_eq_of_sub_mem a (by simpa using Submodule.smul_mem _ _ (b' P (partner_ne e).symm hP)) (H.canonical_pos e),
    fun Q h h' hQ => sub_mem (b Q h hQ) (Submodule.smul_mem _ _ (b' Q h' hQ))⟩
  simp only [map_sub, map_smul]
  rw [(c Q hQ).2, (c _ (H.finite_partner hQ)).2, (c' Q hQ).2, (c' _ (H.finite_partner hQ)).2]
  simp [partner_eq_iff, residue_ne_zero hx a']

theorem exists_generator (V : Submodule k E) (hV : ∀ P ∈ X.critical j.x, ∃ η ∈ V, j.expand η ∈ W.dualizing ∧
    P.coeff (X.canonical j.x P) η ≠ 0) :
    ∃ η ∈ V, j.expand η ∈ W.dualizing ∧ ∀ P ∈ X.critical j.x, P.valuation η = exp (X.canonical j.x P) := by
  obtain ⟨η, a, b⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (V ⊓ W.dualizing.comap j.expand.toLinearMap)
    (fun P : X.critical j.x => P.1.coeff (X.canonical j.x P)) fun P => (hV P P.2).imp fun _ => and_assoc.2
  exact ⟨η, a.1, a.2, fun P hP =>
    valuation_eq (H.mem_dualizing.1 a.2 P (finite_of_critical (Gluing.mem_critical.1 hP))).1 (b ⟨P, hP⟩)⟩

theorem exists_sub_mul_mem {η : E} (h₁ : j.expand η ∈ W.dualizing)
    (h₂ : ∀ P ∈ X.critical j.x, P.valuation η = exp (X.canonical j.x P)) (hf : f ∈ X.affineForms j.x (m + 1)) :
    ∃ w ∈ X.affineForms j.x m, j.expand (f - w * η) ∈ W.ring := by
  have hx := j.isNonconstant
  rw [← H.mem_affineForms_one] at h₁
  obtain ⟨u, hu⟩ := exists_inverse k η
  obtain ⟨w, a, b⟩ := hx.exists_approximation (X.critical j.x) (fun _ => f * u) fun P => -X.canonical j.x P - 1
  have small (P : Point k E) (e : P ∈ X.critical j.x) : f - w * η ∈ P.stalk (-1) := by
    convert sub_mem ((hu P _ (h₂ P e)).2 f (-1))
      (Point.mul_mem (a P e (finite_of_critical (Gluing.mem_critical.1 e))) (h₂ P e).le) using 1
    ring
  have bound (P : Point k E) (hP : j.x ∈ P.stalk 0) : w ∈ P.stalk (m * X.canonical j.x P) := by
    by_cases e : P ∈ X.critical j.x
    · have := (Submodule.sub_mem_iff_right _ (hf P hP).1).1 (mem_of_le (small P e)
        (le_trans (by omega) (mul_nonneg (Int.natCast_nonneg _) (X.canonical_nonneg hP))))
      simpa [mul_mem_iff (h₂ P e), add_mul] using this
    · simpa [canonical_eq_zero hP e] using b P e hP
  refine ⟨w, fun P hP => ⟨bound P hP, fun e => ?_⟩, H.mem_ring_of_eval (fun P hP => ?_) fun P e =>
    coeff_eq_zero (small P (H.mem_critical e))⟩
  · have (P : Point k E) (e : P ∈ X.branches) :
        P.iteratedResidue j.x (m + 1) f = P.iteratedResidue j.x m w * P.iteratedResidue j.x 1 η := by
      have hP := H.finite P e
      rw [← iteratedResidue_mul (canonical_of_mem (x := j.x) e ▸ bound P hP) ((h₁ P hP).mem_of_node e), ← sub_eq_zero,
        ← map_sub, iteratedResidue_eq_zero_iff hx]
      have := ordDiff_nonneg hx hP
      exact coeff_eq_zero (small P (H.mem_critical e)) (neg_one_lt_zero.trans (by positivity))
    have key := (hf P hP).2 e
    rw [this P e, this _ (partner_mem e), (h₁ P hP).2 e] at key
    refine mul_right_cancel₀ (b := P.iteratedResidue j.x 1 η) ?_ (by linear_combination -key)
    simpa [iteratedResidue_eq_zero_iff hx, canonical_of_mem e] using coeff_ne_zero (h₂ P (H.mem_critical e))
  by_cases e : P ∈ X.critical j.x
  · exact mem_of_le (small P e)
  · have := canonical_eq_zero hP e
    exact sub_mem (mem_of_le (hf P hP).1 (by simp [this])) (Point.mul_mem (b P e hP) (h₁ P hP).1 (by simp [this]))

theorem dualizing_pow (hm : 1 ≤ m) : W.dualizing ^ m = (X.affineForms j.x m).map j.expand.toLinearMap := by
  obtain ⟨η, -, h₁, h₂⟩ := H.exists_generator ⊤ fun P e =>
    (H.exists_generator_at (finite_of_critical (Gluing.mem_critical.1 e))).imp fun _ h => ⟨trivial, h.1, coeff_ne_zero h.2.1⟩
  induction m, hm using Nat.le_induction with
  | base =>
    refine (pow_one _).trans (le_antisymm (fun _ h => ?_) (Submodule.map_le_iff_le_comap.2 fun _ => H.mem_affineForms_one.1))
    obtain ⟨f, rfl⟩ := H.exists_of_mem_dualizing h
    exact ⟨f, H.mem_affineForms_one.2 h, rfl⟩
  | succ m _ ih =>
    refine (pow_succ ..).trans (le_antisymm (Submodule.mul_le.2 fun _ a _ b => ?_) ?_)
    · obtain ⟨f, hf, rfl⟩ := ih.le a
      obtain ⟨h, rfl⟩ := H.exists_of_mem_dualizing b
      exact ⟨_, H.mul_mem_affineForms hf (H.mem_affineForms_one.2 b), map_mul j.expand ..⟩
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨w, a, b⟩ := H.exists_sub_mul_mem h₁ h₂ hf
      simpa using add_mem (Submodule.mul_mem_mul (ih.ge ⟨w, a, rfl⟩) h₁) (Submodule.mul_mem_mul
        (Submodule.pow_mem_pow _ (W.ring_le_dualizing W.ring.one_mem) m) (W.ring_le_dualizing b))

theorem mem_dualizing_pow {m : ℕ} (hm : 1 ≤ m) {f : E} :
    j.expand f ∈ W.dualizing ^ m ↔ ∀ P : Point k E, j.x ∈ P.stalk 0 → X.IsDifferentialAt j.x m f P := by
  rw [H.dualizing_pow hm]; exact j.injective.mem_set_image

theorem mem_differentials {m : ℕ} (hm : 1 ≤ m) {f : E} :
    j.expand f ∈ W.differentials m ↔ ∀ P, X.IsDifferentialAt j.x m f P := by
  have (i : G × Fin n) : f ∈ (j.pole i).stalk (-2 * m) ↔ X.IsDifferentialAt j.x m f (j.pole i) := by
    simp [IsDifferentialAt, H.canonical_pole, H.pole_notMem, mul_comm]
  simp only [Cover.differentials, Submodule.mem_inf, H.mem_dualizing_pow hm, j.expand_mem_degreeLE, this]
  exact ⟨fun h P => (j.finite_or_pole P).elim (h.1 P) fun ⟨i, e⟩ => e ▸ h.2 i, fun h => ⟨fun P _ => h P, fun _ => h _⟩⟩

end Presents
end Gluing
end MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal
