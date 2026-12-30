import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.RecordingGates
import Gln.GaussianModel.FiniteCovers.CostFunction.FourthMoments

noncomputable section
namespace FiniteCoverTheory.Cost.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Function Plane.Band Entropy

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C} {Ω Ω' Ω'' S α β : Type}

theorem restrict_restrict (M : Model G Ω'') (l : Lens Ω'' Ω') (m : Lens Ω' Ω) : (M.restrict l).restrict m = M.restrict (l.trans m) := rfl

theorem restrict_prod_fst (M : Model G (Ω' × S)) (l : Lens Ω' Ω) (m : Lens S α) : (M.restrict (l.prod m)).restrict .fst = (M.restrict .fst).restrict l := by
  simp [Model.restrict, Lens.trans]

variable [Fact (G.sites ⊆ P.sitesᶜ)] {B : P.Band} {N : ℕ} {M : Model G Ω} {X Y Y' : B.BandFlag} {v : Z → Ω → α} {w : Z → Ω → β} {η η' c δ : ℝ}

def cellwiseNegFlag (B : P.Band) (M : Model G Ω) (c : ℝ) (k : Z → Ω → α) : B.BandFlag := B.cells fun z => c • M.neg (k z)

theorem cellIn_neg (M : Model G Ω) (c : ℝ) (h : Stepwise v) : CellIn P.IsSubspaceOfW fun z => c • M.neg (v z) :=
  ⟨h.comp (c • M.neg ·), fun _ t => (M.constW_neg _ c t).2⟩

theorem cellIn_flag (M : Model G Ω) (c : ℝ) (k : Ω → α) : CellIn P.IsSubspaceOfW fun _ : Z => c • M.flag k := .const fun t => (M.constW_flag _ c t).2

theorem gates_cellwiseNegFlag (g : Perms Z Ω) (h : Stepwise v) : M.gates g • cellwiseNegFlag B M c v = cellwiseNegFlag B M c fun z s => v z ((g.1 z).symm s) := by
  rw [cellwiseNegFlag, gate_smul_cells _ (cellIn_neg M c h)]; exact congrArg _ (funext fun z => (aut_smul ..).trans (congrArg _ (M.gate_smul_neg ..)))

theorem d2_cellwiseNegFlag_le [Finite Ω'] [Nonempty Ω'] [Fintype Ω] (M : Model G Ω') {l : Lens Ω' Ω} {g : Perms Z Ω'} (st : Stepwise w) (p : 0 ≤ c)
    (h : ∀ z, B.ψ z ≠ 0 → Controls l (v z) (g.1 z)) (e : ∀ z, B.ψ z ≠ 0 → given (v z) (w z) ≤ δ) :
    d2 (M.gates g • cellwiseNegFlag B (M.restrict l) c w) (cellwiseNegFlag B (M.restrict l) c w) ≤ c * (2 * √δ) := by
  have e' : cellwiseNegFlag B (M.restrict l) c w = cellwiseNegFlag B M c fun z s => (w z (l.get s), l.rest s) := by simp only [cellwiseNegFlag, M.neg_restrict]
  have st' := st.comp fun w s => (w (l.get s), l.rest s)
  rw [e', gates_cellwiseNegFlag _ st']
  refine B.fibred.d2_cellFlag_le (cellIn_neg M c (st'.map₂ g.2 fun k g s => k (g.symm s))) (cellIn_neg M c st') (by positivity) (.of_forall fun z n => ?_)
  have := (h z n).d2_le M (w z)
  rw [M.neg_restrict, M.gate_smul_neg] at this
  rw [d2_smul _ _ p]; gcongr; exact this.trans (by gcongr; exact e z n)

def Knows (N : ℕ) (M : Model G Ω) (Y : B.BandFlag) (v : Z → Ω → α) (η : ℝ) : Prop :=
  ∀ ⦃S : Type⦄ [Finite S] [AddCommGroup S] [Module (ZMod N) S] (M' : Model G (Ω × S)), M'.restrict .fst = M →
    ∀ ⦃φ : Z → Ω → S⦄ (h : Stepwise φ), (∀ z, B.ψ z ≠ 0 → (φ z).FactorsThrough (v z)) → moves (M'.gates (records h)) Y ≤ η

theorem gates_records [AddCommGroup S] (M : Model G (Ω' × S)) (l : Lens Ω' Ω) {φ : Z → Ω' → S} {ψ : Z → Ω → S} (a : Stepwise φ) (b : Stepwise ψ) {z}
    (e : ∀ s, φ z s = ψ z (l.get s)) : (M.gates (records a)).1 z = ((M.restrict (l.prod .id)).gates (records b)).1 z := by
  rw [M.gates_restrict]; exact congrArg M.gate (Equiv.ext fun s => by simp [e])

namespace Knows

theorem mono (h : Knows N M Y v η) (l : η ≤ η') : Knows N M Y v η' := fun _ _ _ _ M' e _ s f => (h M' e s f).trans l

theorem of_factors (h : Knows N M Y v η) (k : ∀ z, B.ψ z ≠ 0 → (w z).FactorsThrough (v z)) : Knows N M Y w η :=
  fun _ _ _ _ M' e _ s f => h M' e s fun z n _ _ x => f z n (k z n x)

theorem add (h : Knows N M Y v η) (k : Knows N M Y' v η') : Knows N M (Y + Y') v (η + η') :=
  fun _ _ _ _ M' e _ s f => (moves_add ..).trans (add_le_add (h M' e s f) (k M' e s f))

theorem smul (h : Knows N M Y v η) (p : 0 ≤ c) : Knows N M (c • Y) v (c * η) :=
  fun _ _ _ _ M' e _ s f => (moves_smul _ _ p).trans_le (mul_le_mul_of_nonneg_left (h M' e s f) p)

theorem mid (h : Knows N M Y v η) (k : Knows N M Y' v η) : Knows N M (mid Y Y') v η := ((h.add k).smul (by simp)).mono (by linarith)

theorem gate (h : Knows N M Y v η) {g : Perms Z Ω} (k : ∀ z s, v z (g.1 z s) = v z s) : Knows N M (M.gates g • Y) v η := by
  rintro S _ _ _ M' rfl φ s f
  rw [moves_gate_smul_eq_conj, conj_records]; exact h M' rfl _ fun z n _ _ e => f z n (by rwa [k, k])

theorem lift [Nonempty Ω'] {M : Model G Ω'} {l : Lens Ω' Ω} (h : Knows N (M.restrict l) Y v η) : Knows N M Y (fun z s => v z (l.get s)) η := by
  rintro S _ _ _ M' rfl φ s f
  obtain ⟨o⟩ := ‹Nonempty Ω'›
  have s' := s.comp fun φ a => φ (l.set a o)
  rw [moves, gate_smul_congr Y fun z n => gates_records M' l s s' fun _ => f z n (by simp)]
  exact h _ (restrict_prod_fst ..) s' fun z n _ _ e => f z n (by simpa)

theorem pair [NeZero N] [Finite Ω] [Nonempty Ω] (h : Knows N M Y v η) (k : Knows N M Y w η') (u : M.Uses Y) (a : Stepwise v) (b : Stepwise w) :
    Knows N M Y (fun z s => (v z s, w z s)) (4 * η + 2 * η') := by
  rintro S _ _ _ M' rfl φ s f
  obtain ⟨M₁, M₂, e₁, e₂, H⟩ := exists_word (α := α) (β := β) N M'
  obtain ⟨g, sp, e⟩ := H a b s
  rw [moves, gate_smul_congr Y fun z n => e z (f z n)]
  refine (word_le (ℓ := (moves · Y)) (moves_mul · · Y) (moves_inv · Y) ..).trans ?_
  have : moves g Y = 0 := by simp [moves, u g sp]
  linarith [h M₁ e₁ (a.comp (entry N)) fun _ _ => entry_factors _ _, k M₂ e₂ (b.comp (entry N)) fun _ _ => entry_factors _ _]

end Knows

theorem knows_rest {l : Lens Ω Ω'} (u : (M.restrict l).Uses Y) (h : ∀ z a s, v z (l.set a s) = v z s) : Knows N M Y v 0 := by
  rintro S _ _ _ M' rfl φ s f
  classical
  have s' := s.comp fun φ => if ∀ a s, φ (l.set a s) = φ s then φ else 0
  rw [moves, gate_smul_congr (h := M'.gates (records s')) Y fun z n => congrArg (M'.gate <| record ·) (ite_eq_left fun a s => f z n (h z a s)).symm,
    Model.Uses.fixed (l := Lens.fst.trans l) u, dist_self]
  intro z a s; simp; split <;> simp [*]

theorem knows_cellwiseNegFlag [Fintype Ω] [Nonempty Ω] (st : Stepwise w) (p : 0 ≤ c) (e : ∀ z, B.ψ z ≠ 0 → given (v z) (w z) ≤ δ) :
    Knows N M (cellwiseNegFlag B M c w) v (c * (2 * √δ)) := by
  rintro S _ _ _ M' rfl φ s f
  exact (moves_le_d2 ..).trans (d2_cellwiseNegFlag_le M' st p (fun z n a s x => by simpa using f z n x) e)

theorem knows_neg [Fintype Ω] [Nonempty Ω] {k : Ω → β} (p : 0 ≤ c) (e : ∀ z, (v z).FactorsThrough k) :
    Knows N M (B.cells fun _ => c • M.neg k) v 0 :=
  (knows_cellwiseNegFlag (.const k) p fun z _ => ((given_eq_zero ..).2 (e z)).le).mono (by simp)

theorem moves_const {y : L.SubspaceFlag} {g : P.Gates} (w : y.In P.ConstW) (h : ∀ z, g.1 z • y = y) : moves g (B.cells fun _ => y) = 0 := by
  rw [moves, gate_smul_cells _ (.const fun t => (w t).2)]; simp [h]

theorem knows_flag (k : Ω → β) (c : ℝ) : Knows N M (B.cells fun _ => c • M.flag k) v 0 := by
  rintro S _ _ _ M' rfl φ s _
  exact (moves_const ((M'.restrict .fst).constW_flag k c) fun z => by rw [aut_smul, M'.flag_restrict]; exact congrArg _ (M'.gate_smul_flag_eq_flag_comp_symm ..)).le

inductive Mixed (M : Model G Ω') (l : Lens Ω' Ω) (v : Z → Ω → α) (X : B.BandFlag) : B.BandFlag → Prop
  | refl : Mixed M l v X X
  | gate {Y : B.BandFlag} {g : Perms Z Ω'} : Mixed M l v X Y → (∀ z, Controls l (v z) (g.1 z)) → Mixed M l v X (M.gates g • Y)
  | mid {Y Y' : B.BandFlag} : Mixed M l v X Y → Mixed M l v X Y' → Mixed M l v X (mid Y Y')

theorem d2_mid_le_of {D : B.BandFlag} (h : d2 Y D ≤ η) (k : d2 Y' D ≤ η) : d2 (mid Y Y') D ≤ η := by
  have := d2_mid_mid_le Y Y' D D
  rw [mid_self] at this; linarith

namespace Mixed
variable {M : Model G Ω'} {l : Lens Ω' Ω} (h : Mixed M l v X Y)
include h

theorem mono (f : ∀ z, (v z).FactorsThrough (w z)) : Mixed M l w X Y :=
  h.rec .refl (fun _ c a => a.gate fun z => (c z).mono (f z)) fun _ _ => .mid

theorem trans (k : Mixed M l v Y Y') : Mixed M l v X Y' := k.rec h (fun _ c a => a.gate c) fun _ _ => .mid
theorem uses (u : M.Uses X) : M.Uses Y := h.rec u (fun _ _ a => a.gate _) fun _ _ => .mid
theorem size (u : Size c X) : Size c Y := h.rec u (fun _ _ a => a.gate _) fun _ _ => .mid

theorem knows (k : Knows N M X (fun z s => w z (l.get s)) η) : Knows N M Y (fun z s => w z (l.get s)) η :=
  h.rec k (fun _ c a => a.gate fun z s => by rw [(c z).get]) fun _ _ => .mid

theorem moves_le {g : Perms Z Ω} (e : ∀ z s, v z (g.1 z s) = v z s) : moves ((M.restrict l).gates g) Y ≤ moves ((M.restrict l).gates g) X := by
  induction h with
  | refl => rfl
  | @gate Y k _ c a =>
    have : Commute ((M.restrict l).gates g) (M.gates k) := by
      rw [M.gates_restrict]; exact Commute.map (x := l.perms g) (y := k) (Subtype.ext (funext fun z => (c z).commute (e z))) _
    rwa [moves_gate_smul_eq_conj, mul_assoc, this.eq, inv_mul_cancel_left]
  | mid _ _ a b => exact (moves_mid ..).trans (by linarith)

theorem d2_le {D : B.BandFlag} (e : ∀ g : Perms Z Ω', (∀ z, Controls l (v z) (g.1 z)) → d2 (M.gates g • D) D ≤ δ) : d2 Y D ≤ d2 X D + δ := by
  suffices ∀ g : Perms Z Ω', (∀ z, Controls l (v z) (g.1 z)) → d2 (M.gates g • Y) D ≤ d2 X D + δ by simpa using this 1 fun _ => .one
  induction h with
  | refl => exact fun g c => (d2_triangle _ (M.gates g • D) _).trans (add_le_add (d2_gate_smul ..).le (e g c))
  | gate _ k a => exact fun g c => by rw [← mul_smul, ← map_mul]; exact a _ fun z => (c z).mul (k z)
  | mid _ _ a b => exact fun g c => by rw [gate_smul_midpoint]; exact d2_mid_le_of (a g c) (b g c)

omit h in
theorem lift {M : Model G Ω''} {m : Lens Ω'' Ω'} (h : Mixed (M.restrict m) l v X Y) : Mixed M (m.trans l) v X Y := by
  induction h with
  | refl => exact .refl
  | gate _ c a => rw [M.gates_restrict]; exact a.gate fun z => (c z).lift m
  | mid _ _ a b => exact a.mid b

end Mixed
end FiniteCoverTheory.Cost.Tests
