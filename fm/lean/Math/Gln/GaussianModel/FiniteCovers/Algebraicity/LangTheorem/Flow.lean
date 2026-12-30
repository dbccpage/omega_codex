import Gln.GaussianModel.FiniteCovers.Algebraicity.LangTheorem.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PowerErrorCount
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Lang
open Shtuka₂ Shtuka₂.Count FiniteCoverTheory.Flags Packing Av

variable {N S S' : System} {α α' : Type}

structure IsStream (ℓ : (α → ℝ) →ₗ[ℝ] ℝ) (Λ : ℝ → Rule N S α) : Prop where
  nonneg {f} : (∀ a, 0 ≤ f a) → 0 ≤ ℓ f
  mono {Ω} [Finite Ω] [Nonempty Ω] (ξ) {C C' : α → N.Flag Ω} : (∀ a, C a ≤ C' a) → Λ ξ Ω C ≤ Λ ξ Ω C'
  move {Ω Ω'} [Finite Ω] [Nonempty Ω] (ξ) (e : Ω ≃ Ω') (C : α → N.Flag Ω) : Λ ξ Ω' (fun a => N.move e (C a)) = S.move e (Λ ξ Ω C)
  zero (Ω) [Finite Ω] [Nonempty Ω] (ξ) : Λ ξ Ω (fun _ => 0) = 0
  len_eq {Ω} [Finite Ω] [Nonempty Ω] (ξ) (C : α → N.Flag Ω) : GaussianFoundations.Flag.mean (Λ ξ Ω C) = ℓ fun a => GaussianFoundations.Flag.mean (C a)
  shift_eq {Ω} [Finite Ω] [Nonempty Ω] (ξ) (C : α → N.Flag Ω) (c : α → ℝ) :
    Λ ξ Ω (fun a => GaussianFoundations.Flag.shift (C a) (c a)) = GaussianFoundations.Flag.shift (Λ ξ Ω C) (ℓ c)
  oplus {Ω Ω'} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (ξ) (C : α → N.Flag Ω) (C' : α → N.Flag Ω') :
    Λ ξ (Ω × Ω') (fun a => N.oplus (C a) (C' a)) = S.oplus (Λ ξ Ω C) (Λ ξ Ω' C')
  le_pair {Ω ι} [Finite Ω] [Nonempty Ω] [Finite ι] {q : ι → Setoid Ω} (ξ) (C : α → N.Flag Ω) (c) : IsChart q →
    (ℓ fun a => GaussianFoundations.Flag.pair (C a) (N.chart q c)) ≤ GaussianFoundations.Flag.pair (Λ ξ Ω C) (S.chart q c)
  dil_eq {Ω} [Finite Ω] [Nonempty Ω] (ξ η) (C : α → N.Flag Ω) :
    Λ ξ Ω (fun a => ((Real.exp η : ℝ) • C a)) = ((Real.exp η : ℝ) • Λ (η + ξ) Ω C)

namespace IsStream
variable {ℓ ℓ' : (α → ℝ) →ₗ[ℝ] ℝ} {Λ Λ' : ℝ → Rule N S α}

theorem single (a : α) : IsStream (.proj a) (fun _ _ C => C a : ℝ → Rule N N α) :=
  ⟨(· a), fun _ _ _ l => l a, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => le_rfl, fun _ _ _ => rfl⟩

theorem comap (h : IsStream ℓ Λ) (f : α → α') (η : ℝ) :
    IsStream (ℓ ∘ₗ .funLeft ℝ ℝ f) (fun ξ Ω C => Λ (ξ + η) Ω fun a => C (f a) : ℝ → Rule N S α') :=
  ⟨fun k => h.nonneg fun _ => k _, fun _ _ _ l => h.mono _ fun _ => l _, fun _ _ _ => h.move .., fun _ _ _ _ => h.zero ..,
    fun _ _ => h.len_eq .., fun _ _ _ => h.shift_eq .., fun _ _ _ => h.oplus .., fun _ _ _ => h.le_pair _ _ _,
    fun _ _ _ => by rw [h.dil_eq, add_assoc]⟩

theorem red (h : IsStream ℓ Λ) (hS : S.Exact) (r : S.Hom S') : IsStream ℓ (fun ξ Ω C => r.flag (Λ ξ Ω C) : ℝ → Rule N S' α) where
  nonneg := h.nonneg
  mono ξ _ _ l := r.flag_mono (h.mono ξ l)
  move _ _ _ := by rw [h.move, r.flag_move]
  zero _ _ _ _ := by rw [h.zero, r.flag_zero]
  len_eq _ _ := by rw [r.len_flag, h.len_eq]
  shift_eq _ _ _ := by rw [h.shift_eq, r.flag_shift]
  oplus _ _ _ := by rw [h.oplus, r.flag_oplus _ _ hS]
  le_pair ξ C c hq := r.flag_chart hq c ▸ (h.le_pair ξ C c hq).trans (r.le_pair_flag ..)
  dil_eq _ _ _ := by rw [h.dil_eq, r.flag_dil]

theorem smul (h : IsStream ℓ Λ) {t : ℝ} (p : 0 ≤ t) : IsStream (t • ℓ) (fun ξ Ω C => ((t : ℝ) • Λ ξ Ω C) : ℝ → Rule N S α) where
  nonneg k := mul_nonneg p (h.nonneg k)
  mono ξ _ _ l := dil_mono t (h.mono ξ l)
  move _ _ _ := by rw [h.move, S.move_dil]
  zero _ _ _ _ := by rw [h.zero, GaussianFoundations.Flag.smul_zero]
  len_eq _ _ := by rw [GaussianFoundations.Flag.mean_smul _ p, h.len_eq]; rfl
  shift_eq _ _ _ := by rw [h.shift_eq, GaussianFoundations.Flag.smul_shift _ p]; rfl
  oplus _ _ _ := by rw [h.oplus, S.dil_oplus]
  le_pair ξ C c hq := by rw [GaussianFoundations.Flag.pair_smul_left _ _ p]; exact mul_le_mul_of_nonneg_left (h.le_pair ξ C c hq) p
  dil_eq _ _ _ := by rw [h.dil_eq, GaussianFoundations.Flag.smul_smul _ p (Real.exp_pos _).le, GaussianFoundations.Flag.smul_smul _ (Real.exp_pos _).le p, mul_comm]

theorem add (h : IsStream ℓ Λ) (hS : S.Exact) (k : IsStream ℓ' Λ') :
    IsStream (ℓ + ℓ') (fun ξ Ω C => (Λ ξ Ω C + Λ' ξ Ω C) : ℝ → Rule N S α) where
  nonneg l := add_nonneg (h.nonneg l) (k.nonneg l)
  mono ξ _ _ l := add_le_add (h.mono ξ l) (k.mono ξ l)
  move _ _ _ := by rw [h.move, k.move, S.move_add₂]
  zero _ _ _ _ := by simp [h.zero, k.zero]
  len_eq _ _ := by rw [GaussianFoundations.Flag.mean_add, h.len_eq, k.len_eq]; rfl
  shift_eq _ _ _ := by rw [h.shift_eq, k.shift_eq, shift_add_shift]; rfl
  oplus _ _ _ := by rw [h.oplus, k.oplus, S.oplus_add_oplus₂ _ _ _ _ hS]
  le_pair ξ C c hq := (add_le_add (h.le_pair ξ C c hq) (k.le_pair ξ C c hq)).trans (GaussianFoundations.Flag.le_pair_add_left ..)
  dil_eq _ _ _ := by rw [h.dil_eq, k.dil_eq, flag_smul_add]

theorem average {G : Type} [Group G] [Finite G] {W : Marked G} {ℓ : ℕ × G → (α → ℝ) →ₗ[ℝ] ℝ}
    {Ψ : ℕ × G → Rule N W.toSystem α} (h : ∀ v, IsStream (ℓ v) fun _ => Ψ v) (k : IsMarking W.Split ℓ) (l : IsMarking W.Split Ψ) :
    IsStream ⟨⟨fun f => mass fun v => ℓ v f, fun f g => by
      simpa only [map_add] using mass_add (k.map (· f)).toSupp (k.map (· g)).toSupp⟩, fun t f => by simp [mass_const_mul]⟩
      (fun ξ Ω C => open Classical in
        if h : Finite Ω ∧ Nonempty Ω then haveI := h.1; haveI := h.2; translateAverage (fun v => Ψ v Ω C) (Real.exp ξ) 1 else 0 :
        ℝ → Rule N W.toSystem α) := by
  have m {Ω} (C) : IsMarking W.Split fun v => Ψ v Ω C := l.map (· Ω C) rfl
  have f (Ω : Type) [a : Finite Ω] [b : Nonempty Ω] := And.intro a b
  exact {
    nonneg p := mass_nonneg fun v => (h v).nonneg p
    mono {Ω} _ _ ξ C C' le := by
      simp only [dite_eq_left (f Ω)]
      exact translateAverage_mono (m C) (m C') (fun v => (h v).mono 0 le) _ _
    move {Ω Ω'} _ _ ξ e C := by
      have := Finite.of_equiv _ e
      have := e.symm.nonempty
      simp only [dite_eq_left (f Ω), dite_eq_left (f Ω'), (h _).move 0]
      exact W.translateAverage_move e (m C) _ _
    zero Ω _ _ _ := by simp only [dite_eq_left (f Ω), (h _).zero Ω 0, translateAverage_zero]
    len_eq {Ω} _ _ _ C := by simp only [dite_eq_left (f Ω), len_translateAverage (m C) (Real.exp_pos _), (h _).len_eq 0]; rfl
    shift_eq {Ω} _ _ _ C c := by
      simp only [dite_eq_left (f Ω), (h _).shift_eq 0]
      exact translateAverage_shift (m C) (k.map (· c)) (Real.exp_pos _) _
    oplus {Ω Ω'} _ _ _ _ _ C C' := by
      simp only [dite_eq_left (f Ω), dite_eq_left (f Ω'), dite_eq_left (f (Ω × Ω')), (h _).oplus 0]
      exact W.translateAverage_oplus (m C) (m C') _ _
    le_pair {Ω _} _ _ _ _ _ C c hq := by
      simp only [dite_eq_left (f Ω)]
      exact (mass_le_mass (k.map (· _)).toSupp ((m C).map (GaussianFoundations.Flag.pair · _)).toSupp fun v => (h v).le_pair 0 C c hq).trans
        (mass_pair_le_pair_translateAverage (m C) (W.neutral_chart c hq) (Real.exp_pos _) _)
    dil_eq {Ω} _ _ ξ η C := by
      simp only [dite_eq_left (f Ω), (h _).dil_eq 0]
      rw [translateAverage_dil _ (Real.exp_pos _) (Real.exp_pos _), Real.exp_add, mul_comm] }

theorem isFlow [Fintype α] (h : IsStream ℓ Λ) (one : ℓ 1 = 1) : ∃ μ, IsFlow μ fun s => Λ (Real.log s) := by
  classical
  have e (f : α → ℝ) : ∑ a, ℓ (fun b => if a = b then 1 else 0) * f a = ℓ f := by
    simp only [ℓ.pi_apply_eq_sum_univ f, smul_eq_mul, mul_comm]
  refine ⟨fun a => ℓ fun b => if a = b then 1 else 0, fun _ => ⟨fun _ => h.nonneg fun _ => by positivity, by simpa [one] using e 1,
    h.mono _, h.move _, fun _ _ _ => h.zero .., fun _ => by rw [e, h.len_eq], fun _ _ => by rw [e, h.shift_eq], h.oplus _,
    fun _ _ => by rw [e]; exact h.le_pair _ _ _⟩, fun {_ _ _ s w} C s0 w0 => ?_⟩
  simpa only [Real.exp_log w0, Real.log_mul w0.ne' s0.ne'] using h.dil_eq (Real.log s) (Real.log w) C

end IsStream

variable {A B : Type} [AddCommGroup A] [Finite A] [AddCommGroup B] [Finite B] {r r' : ℕ} {a b : ℝ}

abbrev Cell (A : Type) [AddCommGroup A] (r : ℕ) := {q : Setoid A // IsCell q r}

instance : Fintype (Cell A r) :=
  have : Finite (Setoid A) := .of_injective (fun q : Setoid A => q.r) fun _ _ e => Setoid.eq_iff_rel_eq.2 e
  .ofFinite _

def Flows (N : System) (r : ℕ) (a : ℝ) (z : ℝ → S.Flag A) : Prop :=
  ∃ (ℓ : _) (Λ : ℝ → Rule N S (Cell A r)), IsStream ℓ Λ ∧ ℓ 1 = a ∧ ∀ ξ, z ξ = Λ ξ A fun q => cellFlag N q.1

namespace Flows
variable {y z : ℝ → S.Flag A}

theorem cell (hN : N.Exact) (f : N.Hom S) {q : Setoid A} (h : IsCell q r) (p : 0 ≤ a) : Flows N r a fun _ => ((a : ℝ) • cellFlag S q) := by
  have c := h.isReading_of_isCell.isChart
  refine ⟨_, _, ((IsStream.single ⟨q, h⟩).red hN f).smul p, mul_one a, fun _ => ?_⟩
  simp only [cellFlag, Spaces.read, System.whole_eq_chart _ c, System.chart_add_chart _ c, f.flag_chart c]

theorem mono (h : Flows N r a z) (le : r ≤ r') (η : ℝ) : Flows N r' a fun ξ => z (ξ + η) := by
  obtain ⟨_, _, h, e, k⟩ := h
  exact ⟨_, _, (h.comap (fun q => (⟨q.1, q.2.mono le⟩ : Cell A r')) η :), e, fun ξ => k (ξ + η)⟩

theorem red (h : Flows N r a z) (hS : S.Exact) (f : S.Hom S') : Flows N r a fun ξ => f.flag (z ξ) :=
  let ⟨_, _, h, e, k⟩ := h; ⟨_, _, h.red hS f, e, fun _ => congrArg _ (k _)⟩

theorem add (h : Flows N r a y) (hS : S.Exact) (k : Flows N r b z) : Flows N r (a + b) fun ξ => (y ξ + z ξ) :=
  let ⟨_, _, h, e, f⟩ := h; let ⟨_, _, k, e', f'⟩ := k; ⟨_, _, h.add hS k, congrArg₂ (· + ·) e e', fun _ => congrArg₂ _ (f _) (f' _)⟩

theorem move (h : Flows N r a z) (e : A ≃ B) (add : ∀ x y, e.symm (x + y) = e.symm x + e.symm y) :
    Flows N r a fun ξ => S.move e (z ξ) := by
  obtain ⟨_, Λ, h, one, k⟩ := h
  refine ⟨_, _, h.comap (fun q => (⟨q.1.comap e.symm, q.2.comap (.mk' e.symm add) e.symm.surjective⟩ : Cell B r)) 0, one, fun ξ => ?_⟩
  simp only [k, ← h.move, add_zero, cellFlag, N.move_add₂, N.move_whole, N.move_read e (Subtype.property (p := (IsCell · r)) _).isReading_of_isCell]

theorem oplus_zero (h : Flows N r a z) (hN : N.Exact) : Flows N r a fun ξ => S.oplus (z ξ) (0 : S.Flag B) := by
  obtain ⟨_, Λ, h, one, k⟩ := h
  refine ⟨_, _, h.comap (fun q => (⟨q.1.prod ⊥, q.2.prod isCell_bot⟩ : Cell (A × B) r)) 0, one, fun ξ => ?_⟩
  simp only [k, ← h.zero B ξ, ← h.oplus, add_zero]
  congr 1 with q : 1
  rw [cellFlag, cellFlag, ← N.oplus_read q.2.isReading_of_isCell isReading_bot, ← N.oplus_whole, N.oplus_add_oplus₂ _ _ _ _ hN]
  simp [N.whole_add_whole]

theorem oplus (h : Flows N r a y) (hN : N.Exact) (hS : S.Exact) {z : ℝ → S.Flag B} (k : Flows N r b z) :
    Flows N r (a + b) fun ξ => S.oplus (y ξ) (z ξ) := by
  simpa only [S.oplus_comm, ← S.oplus_eq_add] using (h.oplus_zero hN).add hS ((k.oplus_zero hN).move (.prodComm B A) fun _ _ => rfl)

theorem pi (hN : N.Exact) (hS : S.Exact) (f : N.Hom S) {z : ℕ → ℝ → S.Flag A} (h : ∀ j, Flows N r a (z j)) (n : ℕ) :
    Flows N r (n * a) fun ξ => S.pi (z · ξ) n := by
  induction n with
  | zero => simpa [System.pi, dil_nonpos le_rfl] using cell (A := Fin 0 → A) hN f (isCell_bot.mono r.zero_le) le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul, add_comm _ a]
    exact ((h n).oplus hN hS ih).move (Fin.snocEquiv fun _ => A) fun _ _ => rfl

theorem exists_isFlow (h : Flows N r a z) (p : 0 < a) : ∃ (μ : Cell A r → ℝ) (Λ : ℝ → Rule N S (Cell A r)), IsFlow μ Λ ∧
    ∀ s, (Λ s A fun q => cellFlag N q.1) = ((a⁻¹ : ℝ) • z (Real.log s)) := by
  obtain ⟨_, Λ, h, rfl, k⟩ := h
  obtain ⟨μ, f⟩ := (h.smul (inv_pos.2 p).le).isFlow (inv_mul_cancel₀ p.ne')
  exact ⟨μ, _, f, fun _ => by rw [k]⟩

end Flows

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.IsPositiveClassicalCombination.exists_rule {y : N.Flag A} (hN : N.Exact) (h : IsPositiveClassicalCombination N r a y) :
    ∃ (ℓ : _) (Ψ : Rule N N (Cell A r)), IsStream ℓ (fun _ => Ψ) ∧ ℓ 1 = a ∧ y = Ψ A fun q => cellFlag N q.1 := by
  induction h with
  | @cell a q p h => exact ⟨_, fun _ C => ((a : ℝ) • C ⟨q, h⟩ : GaussianFoundations.Flag _), ((IsStream.single (N := N) (⟨q, h⟩ : Cell A r)).smul p :), mul_one a, rfl⟩
  | add _ _ h k =>
    obtain ⟨_, Ψ, h, rfl, rfl⟩ := h
    obtain ⟨_, Ψ', k, rfl, rfl⟩ := k
    exact ⟨_, fun Ω C => (Ψ Ω C + Ψ' Ω C), (h.add hN k :), rfl, rfl⟩

theorem flows_translateAverage {G : Type} [Group G] [Finite G] {W : Marked G} {w : ℕ × G → ℝ} {C : ℕ × G → W.Flag A}
    (hw : IsMarking W.Split w) (hC : IsMarking W.Split C) (h : ∀ v, IsPositiveClassicalCombination W.toSystem r (w v) (C v)) :
    Flows W.toSystem r (mass w) fun ξ => (translateAverage C (Real.exp ξ) 1 : W.Flag A) := by
  have (a : ℝ) (y : W.Flag A) : ∃ (ℓ : _) (Ψ : Rule W.toSystem W.toSystem (Cell A r)), (a = 0 → y = 0 → ℓ = 0 ∧ Ψ = 0) ∧
      (IsPositiveClassicalCombination W.toSystem r a y → IsStream ℓ (fun _ => Ψ) ∧ ℓ 1 = a ∧ y = Ψ A fun q => cellFlag W.toSystem q.1) := by
    by_cases k : IsPositiveClassicalCombination W.toSystem r a y ∧ ¬(a = 0 ∧ y = 0)
    · obtain ⟨ℓ, Ψ, e⟩ := k.1.exists_rule W.exact
      exact ⟨ℓ, Ψ, fun a b => (k.2 ⟨a, b⟩).elim, fun _ => e⟩
    refine ⟨0, 0, fun _ _ => ⟨rfl, rfl⟩, fun p => ?_⟩
    obtain ⟨rfl, rfl⟩ := not_not.1 (not_and.1 k p)
    have s := (IsStream.single (N := W.toSystem) (⟨⊥, isCell_bot.mono r.zero_le⟩ : Cell A r)).smul le_rfl
    simp only [zero_smul, dil_nonpos le_rfl] at s
    exact ⟨s, rfl, rfl⟩
  choose ℓ Ψ zero spec using this
  replace spec (v) := spec _ _ (h v)
  refine ⟨_, _, IsStream.average (fun v => (spec v).1) (hw.map₂ hC ℓ (zero 0 0 rfl rfl).1) (hw.map₂ hC Ψ (zero 0 0 rfl rfl).2),
    congrArg mass (funext fun v => (spec v).2.1), fun ξ => ?_⟩
  simp only [dite_eq_left (And.intro ‹Finite A› (inferInstance : Nonempty A)), ← (spec _).2.2]

end FiniteCoverTheory.DivisibilityMarkings.Lang
