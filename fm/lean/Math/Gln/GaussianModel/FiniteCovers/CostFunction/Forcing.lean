import Gln.GaussianModel.FiniteCovers.CostFunction.LowCostFlags
import Gln.GaussianModel.FiniteCovers.Entropy.Defs

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Plane.Band Entropy

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C} {Ω A S : Type}

variable (Z) in
def Cost.Perms (Ω : Type) : Subgroup (Z → Equiv.Perm Ω) where
  carrier := {g | Stepwise g}
  one_mem' := .const _
  mul_mem' h k := Stepwise.map₂ h k (· * ·)
  inv_mem' h := Stepwise.comp h (·⁻¹)

@[simps!] def Entropy.Lens.perms (l : Lens Ω A) : Cost.Perms Z A →* Cost.Perms Z Ω :=
  .mk' (fun g => ⟨fun z => l.perm (g.1 z), Stepwise.comp g.2 _⟩) fun _ _ => Subtype.ext (funext fun _ => map_mul ..)

structure Entropy.Model.Spare (M : Model G Ω) (τ : Aut L) : Prop where
  commute (γ) : Commute τ (M.gate γ)
  flag {α : Type} (k : Ω → α) : τ • M.flag k = M.flag k
  neg {α : Type} (k : Ω → α) : τ • M.neg k = M.neg k

theorem Entropy.Model.spare_restrict_gate_of_commute (M : Model G Ω) (l : Lens Ω A) {γ : Equiv.Perm Ω} (h : ∀ a s, γ (l.set a s) = l.set a (γ s)) :
    (M.restrict l).Spare (M.gate γ) := by
  have get s : l.get (γ s) = l.get s := by simpa using congrArg l.get (h (l.get s) s)
  have get' s : l.get (γ.symm s) = l.get s := by rw [← get, γ.apply_symm_apply]
  refine ⟨fun δ => ?_, fun k => by simp [flag_restrict, gate_smul_flag_eq_flag_comp_symm, get'], fun k => ?_⟩
  · rw [gate_restrict_eq_gate_perm]; exact Commute.map (by ext; simp [h, get]) _
  · rw [neg_restrict, gate_smul_neg]; exact M.neg_congr fun x y => by simp [get', Lens.rest_eq_iff, γ.eq_symm_apply, h]

theorem Entropy.Model.Spare.restrict {M : Model G Ω} {τ} (h : M.Spare τ) (l : Lens Ω A) : (M.restrict l).Spare τ :=
  ⟨fun _ => by rw [gate_restrict_eq_gate_perm]; exact h.commute _, fun _ => by rw [flag_restrict, h.flag], fun _ => by rw [neg_restrict, h.neg]⟩

variable [off : Fact (G.sites ⊆ P.sitesᶜ)]

namespace Entropy.Model
variable (M : Model G Ω)

theorem model_gate_mem_gate (γ) : M.gate γ ∈ P.Gate := ⟨M.const_graph_gate γ, On.mono (M.on_sites_graph_gate₂ γ) off.1⟩
theorem constW_flag {α : Type*} (k : Ω → α) (c : ℝ) : (c • M.flag k).In P.ConstW := fun t =>
  ⟨(M.const_flag k).smul (isLat_class _) c t, On.mono ((M.on_flag k).smul (isLat_class _) c t) off.1⟩
theorem constW_neg {α : Type*} (k : Ω → α) (c : ℝ) : (c • M.neg k).In P.ConstW := fun t =>
  ⟨(M.const_neg k).smul (isLat_class _) c t, On.mono ((M.on_neg k).smul (isLat_class _) c t) off.1⟩

@[simps!] def gates : Cost.Perms Z Ω →* P.Gates :=
  .mk' (fun g => ⟨fun z => M.gate (g.1 z), Stepwise.comp g.2 _, fun _ => M.model_gate_mem_gate _⟩) fun _ _ => Subtype.ext (funext fun _ => map_mul ..)

theorem gates_restrict (l : Lens Ω A) (g) : (M.restrict l).gates g = M.gates (l.perms g) := Subtype.ext (funext fun _ => M.gate_restrict_eq_gate_perm l _)

def Uses (M : Model G Ω) {B : P.Band} (Y : B.BandFlag) : Prop := ∀ g : P.Gates, (∀ z, M.Spare (g.1 z)) → g • Y = Y

namespace Uses
variable {M} {B : P.Band} {Y Y' : B.BandFlag} {l : Lens Ω A}

theorem of_restrict (h : (M.restrict l).Uses Y) : M.Uses Y := fun g s => h g fun z => (s z).restrict l
theorem add (h : M.Uses Y) (k : M.Uses Y') : M.Uses (Y + Y') := fun g s => by rw [gate_smul_add, h g s, k g s]
theorem smul (h : M.Uses Y) (c : ℝ) : M.Uses (c • Y) := fun g s => by rw [gate_smul_comm, h g s]
theorem mid (h : M.Uses Y) (k : M.Uses Y') : M.Uses (mid Y Y') := (h.add k).smul _

theorem gate (h : M.Uses Y) (g) : M.Uses (M.gates g • Y) := fun k s => by
  rw [← mul_smul, show k * M.gates g = M.gates g * k from Subtype.ext (funext fun z => (s z).commute _), mul_smul, h k s]

theorem cells {y : Z → L.SubspaceFlag} (c : CellIn P.IsSubspaceOfW y) (h : ∀ z τ, M.Spare τ → τ • y z = y z) : M.Uses (B.cells y) := fun g s => by
  simp only [gate_smul_cells g c, h _ _ (s _)]

theorem flag {α : Type} (k : Ω → α) (c : ℝ) : M.Uses (B.cells fun _ => c • M.flag k) :=
  cells (.const fun t => (M.constW_flag k c t).2) fun _ τ s => by rw [aut_smul, s.flag]

theorem neg {α : Type} (k : Ω → α) (c : ℝ) : M.Uses (B.cells fun _ => c • M.neg k) :=
  cells (.const fun t => (M.constW_neg k c t).2) fun _ τ s => by rw [aut_smul, s.neg]

theorem fixed (h : (M.restrict l).Uses Y) {g : Cost.Perms Z Ω} (e : ∀ z a s, g.1 z (l.set a s) = l.set a (g.1 z s)) : M.gates g • Y = Y :=
  h _ fun z => M.spare_restrict_gate_of_commute l (e z)

end Uses
end Entropy.Model

namespace Cost
variable {B : P.Band} {gs : List P.Gates}

def force (gs : List P.Gates) (Y : B.BandFlag) : B.BandFlag := gs.foldr (fun g Y => mid Y (g • Y)) Y

theorem force_induction {Q : B.BandFlag → Prop} {Y : B.BandFlag} (m : ∀ X X', Q X → Q X' → Q (mid X X')) (h : ∀ s : List P.Gates, s.Sublist gs → Q (s.prod • Y)) :
    Q (force gs Y) := by
  induction gs generalizing Q with
  | nil => simpa [force] using h [] .slnil
  | cons g gs ih =>
    exact m _ _ (ih m fun s l => h s (l.cons g)) <| ih (Q := fun X => Q (g • X)) (fun X X' a b => gate_smul_midpoint g X X' ▸ m _ _ a b)
      fun s l => by simpa [mul_smul] using h (g :: s) (l.cons_cons g)

@[simp] theorem force_nil (Y : B.BandFlag) : force [] Y = Y := rfl
theorem force_cons (g) (gs : List P.Gates) (Y : B.BandFlag) : force (g :: gs) Y = mid (force gs Y) (g • force gs Y) := rfl

theorem d2_force_le {Y D : B.BandFlag} {ε : ℝ} (h : ∀ s : List P.Gates, s.Sublist gs → d2 (s.prod • Y) D ≤ ε) : d2 (force gs Y) D ≤ ε :=
  force_induction (Q := (d2 · D ≤ ε)) (fun X X' a b => by have := d2_mid_mid_le X X' D D; rw [mid_self] at this; linarith) h

theorem norm_force_le (gs : List P.Gates) (Y : B.BandFlag) : ‖force gs Y‖ ≤ ‖Y‖ := by simpa using d2_force_le (Y := Y) (D := 0) (ε := ‖Y‖) (gs := gs) (by simp)

theorem moves_force_le {h : P.Gates} (c : ∀ g ∈ gs, Commute h g) (Y : B.BandFlag) : moves h (force gs Y) ≤ moves h Y :=
  force_induction (Q := (moves h · ≤ moves h Y)) (fun X X' a b => by linarith [moves_mid h X X']) fun s l => by
    rw [moves_gate_smul_eq_conj, (Commute.list_prod_right s h fun g m => c g (l.subset m)).symm.inv_mul_cancel]

theorem _root_.FiniteCoverTheory.Entropy.Model.Uses.force {M : Model G Ω} {Y : B.BandFlag} (h : M.Uses Y) (e : ∀ g ∈ gs, ∃ a, M.gates a = g) : M.Uses (force gs Y) :=
  force_induction (fun _ _ => .mid) fun _ l => let ⟨a, e⟩ := M.gates.range.list_prod_mem fun g m => e g (l.subset m); e ▸ h.gate a

theorem exists_forced {r : ℕ} (p : 0 < r) (M : Model G ((Ω × (Fin r → S)) × S)) (a : Perms Z (Ω × S)) {Y : B.BandFlag}
    (u : ((M.restrict .fst).restrict .fst).Uses Y) : ∃ s : List (Fin r), s.Nodup ∧
      ∀ Y', Y' = force (s.map fun i => ((M.restrict .fst).restrict (.prod .id (.apply i))).gates a) Y →
        (M.restrict .fst).Uses Y' ∧ moves ((M.restrict (.prod .fst .id)).gates a) Y' ≤ 2 * ‖Y‖ / √r := by
  set c := fun i => ((M.restrict .fst).restrict (.prod .id (.apply i))).gates a
  set last := (M.restrict (.prod .fst .id)).gates a
  suffices ∃ s : List (Fin r), s.Nodup ∧ moves last (force (s.map c) Y) ≤ 2 * ‖Y‖ / √r from this.imp fun s h => ⟨h.1, fun _ e => e ▸
    ⟨u.of_restrict.force (List.forall_mem_map.2 fun i _ => ⟨_, (Model.gates_restrict ..).symm⟩), h.2⟩⟩
  have symm (s : List (Fin r)) (i) (n : i ∉ s) : moves last (force (s.map c) Y) = moves (c i) (force (s.map c) Y) := by
    let f (x : (Ω × (Fin r → S)) × S) := ((x.1.1, Function.update x.1.2 i x.2), x.1.2 i)
    let e : Equiv.Perm _ := ⟨f, f, fun _ => by simp [f], fun _ => by simp [f]⟩
    let σ : Perms Z ((Ω × (Fin r → S)) × S) := ⟨fun _ => e, Stepwise.const e⟩
    have : moves (M.gates σ) (force (s.map c) Y) ≤ 0 := by
      refine (moves_force_le (List.forall_mem_map.2 fun k m => ?_) Y).trans (dist_le_zero.2 (Model.Uses.fixed (l := .trans .fst .fst) u fun _ _ _ => rfl))
      have ne := ne_of_mem_of_not_mem m n
      simp only [c, Model.gates_restrict]
      exact Commute.map (Subtype.ext (funext fun z => Equiv.ext fun x => by simp [σ, e, f, Lens.apply, Lens.perm, ne, ne.symm, Function.update_comm ne])) _
    conv_lhs => rw [← dist_le_zero.1 this, moves_gate_smul_eq_conj]
    congr 1
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    simp only [c, last, Model.gates_restrict, ← map_mul]
    exact congrArg _ (Subtype.ext (funext fun z => Equiv.ext fun x => by simp [σ, e, f, Lens.apply, Lens.perm]))
  by_contra! big
  have R : (0 : ℝ) < r := by simpa
  have nn : 0 ≤ 2 * ‖Y‖ / √r := by have : 0 ≤ ‖Y‖ := Real.sqrt_nonneg _; positivity
  have (j) (l : j ≤ r) : ∃ s : List (Fin r), s.Nodup ∧ s.length = j ∧ ‖force (s.map c) Y‖ ^ 2 ≤ ‖Y‖ ^ 2 - j * (‖Y‖ ^ 2 / r) := by
    induction j with
    | zero => exact ⟨[], by simp⟩
    | succ j ih =>
      obtain ⟨s, d, rfl, b⟩ := ih (by omega)
      obtain ⟨i, -, n⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := s.toFinset) (t := .univ) (s.toFinset_card_le.trans_lt (by simpa))
      rw [List.mem_toFinset] at n
      refine ⟨i :: s, d.cons n, rfl, ?_⟩
      have k := pow_le_pow_left₀ nn ((big s d).le.trans ((symm s i n).trans_le (moves_le_d2 ..))) 2
      have := d2_mid_sq_le 0 (force (s.map c) Y) (c i • force (s.map c) Y)
      simp only [d2_comm 0, d2_zero, norm_gate_smul] at this
      rw [div_pow, Real.sq_sqrt R.le, mul_pow, mul_div_assoc, d2_comm] at k
      rw [List.map_cons, force_cons]; push_cast; linarith
  obtain ⟨s, d, -, b⟩ := this r le_rfl
  rw [mul_div_cancel₀ _ R.ne', sub_self, sq_nonpos_iff] at b
  have := (big s d).trans_le ((moves_le_d2 ..).trans (d2_triangle _ 0 _))
  simp only [d2_comm 0, d2_zero, norm_gate_smul, b, add_zero] at this
  exact this.not_ge nn

namespace Target
variable [Linear Z] {T : Target P} {Y : T.B.BandFlag} {c x : ℝ}

theorem FunctionalBoundedBy.force (h : T.FunctionalBoundedBy c Y) (e : ∀ g ∈ gs, ∀ y z, g.1 y = g.1 z) : T.FunctionalBoundedBy c (force gs Y) := by
  induction gs with
  | nil => exact h
  | cons g gs ih => rw [List.forall_mem_cons] at e; exact (ih e.2).mid ((ih e.2).bounded_smul_of_gate_const e.1)

theorem Scale.leak_defect_force_le (s : T.Scale x) (h : T.FunctionalBoundedBy x Y) (n : ‖Y‖ ≤ x) (e : ∀ g ∈ gs, ∀ y z, g.1 y = g.1 z) {k : Nat.Primes → P.Gates}
    (m : ∀ g ∈ gs, ∀ p, Commute (k p) g) : T.flagDefectAtScaleLeak x k (force gs Y) ≤ T.flagDefectAtScaleLeak x k Y + gs.length * x⁻¹ ^ 300 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.forall_mem_cons] at e m
    have b := (norm_force_le gs Y).trans n
    have := s.flagDefectLeakAddLe (g := k) (h.force e.2) ((h.force e.2).bounded_smul_of_gate_const e.1) b (by rwa [norm_gate_smul])
    simp only [flagDefectAtScaleLeak_gate_eq_conj, (m.1 _).symm.inv_mul_cancel] at this
    have p : 0 ≤ x⁻¹ ^ 300 := by positivity
    rw [force_cons, mid, flagDefectAtScaleLeak_const_smul (by norm_num), List.length_cons]
    have ih := ih e.2 m.2
    generalize x⁻¹ ^ 300 = y at *
    push_cast; linarith

end Target
end Cost
end FiniteCoverTheory
