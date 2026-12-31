import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.NegativeBoxes
import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.DeterminedVariables

noncomputable section
namespace FiniteCoverTheory.Generic.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Real Cost Cost.Tests

variable {a E E' : ℕ} {Ω X α β κ : Type} {W η η' : ℝ} {ρ ρ' : ℂ}

def shear (A A' : Arr a) : Reg a E × Reg a E' ≃ Reg a E' × Reg a E :=
  (Equiv.prodShear (.refl _) fun x => Equiv.addRight (plus 0 (A' * whole (A * x.vec ())))).trans (.prodComm ..)

@[simp] theorem shear_apply (A A' : Arr a) (s : Reg a E × Reg a E') : shear A A' s = (plus s.2 (A' * whole (A * s.1.vec ())), s.1) := by
  simp [shear, plus]

def shears (ρ ρ' : ℂ) : Equiv.Perm (Reg a E × Reg a E') := (shear (monom ρ⁻¹) (monom ρ')).trans (shear (monom ρ'⁻¹) (-monom ρ))

theorem Wide.undo {E : ℝ} {x y l : Arr a} (h : Wide a E W ρ) (e : ‖x - y - monom ρ * l‖ ≤ 3 / E ^ 2) : ‖monom ρ⁻¹ * x - monom ρ⁻¹ * y - l‖ ≤ 1 / 2 := by
  have k := h.roomy (rounds_self (by linarith [h.big, h.one_le]) ρ)
  rw [show (monom ρ⁻¹ : Arr a) = (monom ρ)⁻¹ from eq_inv_of_mul_eq_one_left (monom_inv_mul h.ne)]
  exact k.undo (e.trans (by gcongr; norm_num))

variable [NeZero E] [NeZero E']

theorem given_shears {g : GaussianInt} {k : Reg a E → α} {k' : Reg a E' → β} (w : Wide a E W ρ) (w' : Wide a E' W ρ') (h : IsBox W (ρ * g) k)
    (h' : IsBox W (ρ' * g) k') : given (fun s => Prod.map id k' (shears ρ ρ' s)) (Prod.map k id) ≤ 8 * cr a 100 := by
  let y (s : Reg a E × Reg a E') := plus s.2 (monom ρ' * whole (monom ρ⁻¹ * s.1.vec ()))
  have t := ((Tell.refl (a := a) le_rfl (Prod.map k (id : Reg a E' → _))).lattice fun s => monom ρ⁻¹ * s.1.vec ()).impl
    (R' := fun s s' => s.2 = s'.2 ∧ ∃ l ∈ lattice a, ‖l‖ ≤ 6 * W ∧ ‖s.1.vec () - s'.1.vec () - monom (ρ * g) * l‖ ≤ 3 / E ^ 2 ∧
      monom ρ' * whole (monom ρ⁻¹ * s.1.vec ()) - monom ρ' * whole (monom ρ⁻¹ * s'.1.vec ()) = monom (ρ' * g) * l) fun s s' x =>
    ⟨congrArg Prod.snd x.1, (h.steps (congrArg Prod.fst x.1)).imp fun l m => ⟨m.1, m.2.1, m.2.2, by
      rw [← mul_sub, x.2 _ (mul_mem (monom_mem g) m.1) (w.undo (by rw [← mul_assoc, ← monom_mul]; exact m.2.2)), monom_mul, mul_assoc]⟩⟩
  have t := t.plus Prod.snd (fun s => monom ρ' * whole (monom ρ⁻¹ * s.1.vec ())) fun s s' ⟨_, l, _, le, _, e⟩ => by
    grw [e, norm_mul_le, le]; linarith [h'.le, E'.cast_nonneg (α := ℝ)]
  have t := (t.lattice fun s => monom ρ'⁻¹ * (y s).vec ()).impl
    (R' := fun s s' => ∃ l ∈ lattice a, ‖l‖ ≤ 6 * W ∧ ‖s.1.vec () - s'.1.vec () - monom (ρ * g) * l‖ ≤ 3 / E ^ 2 ∧
      ‖(y s).vec () - (y s').vec () - monom (ρ' * g) * l‖ ≤ 3 / E' ^ 2 ∧
      -monom ρ * whole (monom ρ'⁻¹ * (y s).vec ()) - -monom ρ * whole (monom ρ'⁻¹ * (y s').vec ()) = -(monom (ρ * g) * l)) (by
    rintro s s' ⟨⟨⟨e, l, m, le, near, v⟩, n⟩, x⟩
    have n : ‖(y s).vec () - (y s').vec () - monom (ρ' * g) * l‖ ≤ 3 / E' ^ 2 := by
      rw [v, sub_eq_zero_of_eq congr(DigitLevelRegister.vec $e ()), sub_zero] at n; exact n.trans (by gcongr; norm_num)
    refine ⟨l, m, le, near, n, ?_⟩
    rw [← mul_sub, x _ (mul_mem (monom_mem g) m) (w'.undo (by rwa [← mul_assoc, ← monom_mul])), monom_mul]; ring)
  have t := t.plus Prod.fst (fun s => -monom ρ * whole (monom ρ'⁻¹ * (y s).vec ())) fun s s' ⟨l, _, le, _, _, e⟩ => by
    grw [e, norm_neg, norm_mul_le, le]; linarith [h.le, E.cast_nonneg (α := ℝ)]
  have t := t.eq (fun s => plus s.1 (-monom ρ * whole (monom ρ'⁻¹ * (y s).vec ()))) fun s s' ⟨⟨l, _, _, near, _, e⟩, n⟩ => by
    rw [e, sub_sub, ← sub_eq_add_neg] at n
    exact (norm_le_insert' ..).trans ((add_le_add near n).trans (by rw [← add_div]; gcongr; norm_num))
  exact (h'.tell y t fun s s' x => x.1.1.imp fun l m => ⟨m.1, m.2.1, m.2.2.2.1⟩).given_le (m := 8) fun s s' x => by
    simpa only [shears, Equiv.trans_apply, shear_apply, Prod.map_apply, id, Prod.mk.injEq] using ⟨x.1.2, x.2⟩

theorem given_id_prod [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X] (k : Ω → α) (k' : X → β) :
    given id (fun s : Ω × X => (k s.1, k' s.2)) = given id k + given id k' := by
  have := info_fst_snd k k'
  rw [info_eq, uniform_fst.ent_eq, uniform_snd.ent_eq] at this
  rw [given_id, given_id, given_id, Fintype.card_prod, Nat.cast_mul, logb_mul (by simp) (by simp)]; linarith

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C}

theorem d2_neg_le [Fintype Ω] (M : Model G Ω) {k : Ω → α} {k' : Ω → β} (h : gap k k' ≤ η) : d2 (M.neg k) (M.neg k') ≤ √(2 * η) := by
  grw [M.d2_neg, M.d2_flag_le_gap, h]

variable (E') [Fact (G.sites ⊆ P.sitesᶜ)] [Fintype X] [Nonempty X] in
theorem exists_shear (M : Model G (Reg a E × X)) (hi : X → κ) : ∃ M' : Model G (Reg a E' × X), ∀ {W ρ ρ'}, Wide a E W ρ → Wide a E' W ρ' →
    ∃ τ ∈ P.Gate, ∀ {α β : Type} {g : GaussianInt} {k : Reg a E → α} {k' : Reg a E' → β}, IsBox W (ρ * g) k → IsBox W (ρ' * g) k' →
      d2 (τ • M'.neg fun s => (k' s.1, hi s.2)) (M.neg fun s => (k s.1, hi s.2)) ≤ √(2 * (20 * cr a 100)) := by
  obtain ⟨M, rfl⟩ := M.exists_extend (.fst (B := Reg a E'))
  let e : (Reg a E × X) × Reg a E' ≃ (Reg a E' × X) × Reg a E := ⟨fun s => ((s.2, s.1.2), s.1.1), fun s => ((s.2, s.1.2), s.1.1), fun _ => rfl, fun _ => rfl⟩
  let l : Lens ((Reg a E × X) × Reg a E') (Reg a E × Reg a E') := .prod .fst .id
  refine ⟨M.restrict (.trans (.ofEquiv e) .fst), fun {W ρ ρ'} w w' => ⟨_, M.model_gate_mem_gate (l.perm (shears ρ ρ'))⁻¹, fun {α β g k k'} h h' => ?_⟩⟩
  have x : (M.restrict .fst).neg (fun s => (k s.1, hi s.2)) = M.neg fun s => (Prod.map k id (l.get s), hi s.1.2) := by
    rw [M.neg_restrict]; exact M.neg_congr fun s s' => by simp [l]; tauto
  have y : M.gate (l.perm (shears ρ ρ'))⁻¹ • (M.restrict (.trans (.ofEquiv e) .fst)).neg (fun s => (k' s.1, hi s.2)) =
      M.neg fun s => (Prod.map id k' (shears ρ ρ' (l.get s)), hi s.1.2) := by
    rw [M.neg_restrict, M.gate_smul_neg]; exact M.neg_congr fun s s' => by simp [Equiv.Perm.inv_def, Lens.rest_eq_iff, l, e, Prod.map]; tauto
  rw [x, y]; refine d2_neg_le M ?_
  have b := (l.uniform.given_eq (fun s => Prod.map id k' (shears ρ ρ' s)) (Prod.map k id)).trans_le (given_shears w w' h h')
  have b := (given_pair_pair_le (fun s => Prod.map id k' (shears ρ ρ' (l.get s))) (hi ·.1.2) (fun s => Prod.map k id (l.get s)) (hi ·.1.2)).trans
    (add_le_add b (given_self _).le)
  have x := congrArg (‖·‖ ^ 2) x; have y := congrArg (‖·‖ ^ 2) y
  simp only [norm_aut, Model.norm_neg, sq_sqrt, given_nonneg] at x y
  have x := ((given_id_prod k hi).symm.trans x).trans (given_id _); have y := ((given_id_prod k' hi).symm.trans y).trans (given_id _)
  rw [gap, add_comm, given_swap]; linarith only [abs_le.1 h.forgets, abs_le.1 h'.forgets, b, x, y]

end FiniteCoverTheory.Generic.Tests
