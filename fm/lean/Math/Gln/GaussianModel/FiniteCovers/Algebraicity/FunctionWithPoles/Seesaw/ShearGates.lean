import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.Shear
import Gln.GaussianModel.FiniteCovers.Algebraicity.CoverLaws.GateIdentities
import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.Basic
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Seesaw
open Shtuka₂ FiniteCoverTheory.Flags Av

variable {G : Type} [Group G] [Finite G] {W : Marked G} {Ω Ω' A : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
  [AddCommGroup A] [Finite A] {C : ℕ × G → W.Flag A}

theorem sheared_whole_le {S : System} (h : S.Exact) (f : Ω → A) (b : ℝ) (y : S.Flag A) :
    S.sheared f (S.whole Ω b) y ≤ 2 * S.sheared (fun x => x) (S.whole A b) y := by
  have := S.sheared_comp_le f (S.whole Ω b) (S.whole A b) h (.id A) y
  rwa [S.sheared_whole _ le_rfl, zero_add] at this

theorem sheared_zero_zero (S : System) (f : Ω → A) : S.sheared f 0 0 = 0 := by simpa using S.sheared_whole f (le_refl 0)

theorem dist_move_gate_eq_sheared (S : System) (f g : Ω → A) (y z) :
    dist (S.move (gate f) (S.oplus y z)) (S.move (gate g) (S.oplus y z)) = S.sheared (fun x => g x - f x) y z := by
  rw [dist_comm, ← S.dist_move (gate fun x => -f x), Gate.move_gate_comp, Gate.move_gate_comp]
  simp only [← sub_eq_add_neg, sub_self]
  rw [← Pi.zero_def, Gate.gate_zero_eq_refl, S.move_refl, System.sheared]

theorem isChartFlag_gated (h : ∀ v, IsChartFlag W.toSystem (C v)) (f : ℕ × G → Ω → A) (v) :
    IsChartFlag W.toSystem (W.gated C f v) := ((isChartFlag_zero _).oplus (h v)).move _

theorem markedAt_move {Good S} {C : ℕ × G → W.Flag Ω} (h : MarkedAt W.Split Good S C) (e : ℕ → Ω ≃ Ω') :
    MarkedAt W.Split Good S fun v => W.move (e v.1) (C v) :=
  ⟨h.good, fun v k => by simp [h.zero v k], fun p γ γ' k => by rw [h.unsplit p γ γ' k]⟩

theorem isMarking_move {C : ℕ × G → W.Flag Ω} (h : IsMarking W.Split C) (e : ℕ → Ω ≃ Ω') :
    IsMarking W.Split fun v => W.move (e v.1) (C v) :=
  ⟨h.supp.imp fun _ z v k => by simp [z v k], fun p γ γ' k => by rw [h.unsplit p γ γ' k]⟩

theorem translateAverage_whole {C : ℕ × G → W.Flag Ω} {b : ℕ × G → ℝ} (h : IsMarking W.Split C) (hb : IsMarking W.Split b)
    (k : ∀ v, IsChartFlag W.toSystem (C v)) {s : ℝ} (pos : 0 < s) (σ : G) :
    translateAverage (fun v => (C v + W.whole Ω (b v))) s σ = (translateAverage C s σ + W.whole Ω (mass b)) := by
  have := W.average_add_whole (h.turn s σ) ((hb.colour (· * σ⁻¹)).map (s * ·)) fun v => (k _).dil s
  unfold translateAverage turn at *
  simp only [flag_smul_add, W.dil_whole _ pos.le, this, W.dil_whole _ (inv_pos.2 pos).le, mass_const_mul, mass_colour,
    inv_mul_cancel_left₀ pos.ne']

theorem pair_average_whole {C : ℕ × G → W.Flag Ω} (h : IsMarking W.Split C) (k : ∀ v, IsChartFlag W.toSystem (C v)) (b : ℝ) :
    GaussianFoundations.Flag.pair (av C) (W.whole Ω b) = mass fun v => GaussianFoundations.Flag.pair (C v) (W.whole Ω b) :=
  (pair_average_split h (W.neutral_whole b) (W.neutral_whole (-b)) (by simp [W.whole_add_whole]) fun v => (k v).pair_whole b).1

theorem pair_gated_whole (f : ℕ × G → Ω → A) (b v) : GaussianFoundations.Flag.pair (W.gated C f v) (W.whole _ b) = GaussianFoundations.Flag.pair (C v) (W.whole A b) := by
  rw [← W.move_whole b (gate (f v)), Marked.gated, W.pair_move, ← W.oplus_whole, W.pair_oplus _ _ _ _ W.exact]
  simp

theorem gated_add_whole (f : ℕ × G → Ω → A) (b : ℕ × G → ℝ) (v) : W.gated (fun v => (C v + W.whole A (b v))) f v =
    (W.move (gate (f v)) (W.oplus (W.whole Ω (-b v)) (C v)) + W.whole _ (b v)) := by
  rw [← W.move_whole _ (gate (f v)), ← W.move_add₂, ← W.oplus_whole, W.oplus_add_oplus₂ _ _ _ _ W.exact, W.whole_add_whole]
  simp [Marked.gated]

theorem seesaw (L : Rules W) {p : ℕ} (good : L.Good p) : ∃ K κ : ℕ, ∀ {Ω R A : Type} [Finite Ω] [Nonempty Ω] [AddCommGroup R]
    [Finite R] [AddCommGroup A] [Finite A] {S} {C C' : ℕ × G → W.Flag A} (f : ℕ → R →+ A) (γ : Ω → R × A) {z : W.Flag A}
    {ε D c η Δ : ℝ}, MarkedAt W.Split L.Good S C → MarkedAt W.Split L.Good S C' → (∀ q ∉ S, f q = 0) →
    (∀ v, IsChartFlag W.toSystem (C v)) → (∀ v, IsChartFlag W.toSystem (C' v)) → 0 < Δ →
    (∀ v, f v.1 = 0 ∨ W.sheared (fun x => x) (W.whole A Δ) (C v) ≤ 0) → p ∉ S → 0 < ε → ε ≤ 1 → 0 < η → c * η ≤ ε ^ κ * D →
    1 + ∑ q ∈ S, Real.log q + Real.log (2 + (mass fun v => ‖W.gated C' (f ·.1) v‖) / η) ≤ c →
    (∀ s ∈ Set.Icc (1 : ℝ) 2, (mass fun v => W.sheared (fun x => x) ((s : ℝ) • C' v) (C v)) ≤ η) →
    (∀ ξ σ, (L.fibre (p, 1)).sheared γ 0 ((L.red (p, 1)).flag (translateAverage (W.gated C' (f ·.1)) (Real.exp ξ) σ)) ≤ η) →
    height z ≠ ⊤ → GaussianFoundations.Flag.mean z = 0 → dist z (av C) ≤ D →
    GaussianFoundations.Flag.pair z (av C) - (loc (W.gated C (f ·.1)) (W.oplus 0 z) - (height z).toReal) ≤ ε * D ^ 2 →
    ‖av C‖ ^ 2 - K * ε * D ^ 2 ≤ ‖av (W.gated C fun v x => f v.1 (γ x).1)‖ ^ 2 := by
  obtain ⟨K, κ, main⟩ := L.seesaw good
  refine ⟨⌈K⌉₊, κ, ?_⟩
  intro Ω R A _ _ _ _ _ _ S C C' f γ z ε D c η Δ m m' zero ch ch' hΔ graded free hε one hη small big lift vec fin len near deg
  have fix {Γ : Type} [Finite Γ] [Nonempty Γ] {g : Γ → A} {y z} (h : W.sheared g y z ≤ 0) :
      Function.IsFixedPt (W.move (gate g)) (W.oplus y z) := dist_le_zero.1 h
  have plain (q v) : W.sheared (fun x : R × A => f q x.1) (W.gated C' (f ·.1) v) 0 = 0 :=
    (W.sheared_move ..).trans ((W.sheared_fst (f q) _ _ W.exact _).trans (sheared_zero_zero _ _))
  have gr (v : ℕ × G) : W.sheared (fun x : R × A => f v.1 x.1) (W.whole _ Δ) (C v) ≤ 0 := by
    rcases graded v with h | h
    · simp [h]
    · exact (sheared_whole_le W.exact _ _ _).trans (by linarith)
  let X : W.Gates L.Good S Ω (R × A) A :=
    { F := W.gated C' (f ·.1), L := C, f := fun v x => f v.1 x.1, m := fun v x => f v.1 (γ x).1, γ := fun x => .addRight (γ x)
      Δ := Δ, Δ_pos := hΔ, chart_F := isChartFlag_gated ch' _, chart_L := ch, graded := fun v => fix (gr v)
      marked := ⟨m.good, fun v k => by simp [Marked.gated, m.zero v k, m'.zero v k, zero _ k, funext_iff],
        fun q γ γ' k => by simp only [Marked.gated, m.unsplit q γ γ' k, m'.unsplit q γ γ' k]⟩
      plain := fun v v' => fix (plain _ _).le
      plain' := fun v v' => fix <| by
        simp only [Equiv.coe_addRight, Prod.fst_add, map_add]
        refine (W.sheared_add_le ..).trans ?_
        rw [W.sheared_snd (fun x : R × A => f v.1 x.1) _ _ W.exact, W.sheared_fst (fun x => f v.1 (γ x).1) _ _ W.exact, plain,
          sheared_zero_zero, add_zero]
      graded' := fun v => fix <| by
        simpa using (W.sheared_snd (fun x : R × A => f v.1 x.1) _ _ W.exact (0 : W.Flag Ω)).trans_le (gr v) }
  refine le_trans (by gcongr; exact Nat.le_ceil K) (main X free hε one hη small big (fun s k => ⟨Prod.snd, ?_⟩)
    (fun s pos σ => ?_) fin len near (le_of_eq_of_le ?_ deg))
  · refine le_of_eq_of_le (congrArg mass (funext fun v => ?_)) (lift s k)
    simp only [X]
    rw [dist_move_gate_eq_sheared, Marked.gated, ← W.move_dil, W.sheared_move, W.dil_oplus]
    simpa using W.sheared_snd (fun x : A => x) ((s : ℝ) • C' v) (C v) W.exact ((s : ℝ) • (0 : W.Flag R))
  · have := vec (Real.log s) σ
    rw [Real.exp_log pos] at this
    rwa [dist_comm, System.Hom.flag_move, System.Hom.flag_zero_oplus, show Equiv.prodCongrRight X.γ = gate γ from Equiv.ext fun _ => rfl]
  · refine congrArg (fun x => _ - (mass x - _)) (funext fun v => ?_)
    have e := Gate.move_gate_fst_oplus W.toSystem W.exact (0 : R → A) 0 (0 : W.Flag A) z
    have e' := Gate.move_gate_fst_oplus W.toSystem W.exact (f v.1) 0 (0 : W.Flag A) (C v)
    simp only [Pi.zero_apply, ← Pi.zero_def, Gate.gate_zero_eq_refl, System.move_refl, System.zero_oplus_zero] at e e'
    simp only [X, Marked.gated]
    rw [e, e', W.J_move, W.J_oplus]
    simp

end FiniteCoverTheory.DivisibilityMarkings.Seesaw
