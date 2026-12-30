import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.Sums
import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.CellwiseApproximation
import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.InductionStep

noncomputable section
namespace FiniteCoverTheory.Generic.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Plane.Band Entropy Cost Cost.Tests
open Integers (placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C} [Fact (G.sites ⊆ P.sitesᶜ)] {T : Target P}
  {Ω Ω' X α β : Type} {a E E₀ Q W : ℕ} {R b δ : ℝ}

theorem dist_mid_le_of {B : P.Band} {X Y Y' : B.BandFlag} (h : dist Y X ≤ δ) (k : dist Y' X ≤ δ) : dist (mid Y Y') X ≤ δ := by
  have := dist_mid_mid_le (a := Y) (a' := Y') (b := X) (b' := X)
  rw [mid_self] at this; linarith

theorem dist_mixed_le {B : P.Band} {X Y : B.BandFlag} {M : Model G Ω'} {l : Lens Ω' Ω} {v : Z → Ω → α} (h : Cost.Tests.Mixed M l v X Y)
    (e : ∀ g : Perms Z Ω', (∀ z, Controls l (v z) (g.1 z)) → moves (M.gates g) X ≤ δ) : dist Y X ≤ δ := by
  suffices ∀ g : Perms Z Ω', (∀ z, Controls l (v z) (g.1 z)) → dist (M.gates g • Y) X ≤ δ by simpa only [map_one, one_smul] using this 1 fun _ => .one
  induction h with
  | refl => exact e
  | gate _ c ih => intro g k; rw [← mul_smul, ← map_mul]; exact ih _ fun z => (k z).mul (c z)
  | mid _ _ ih ih' => intro g k; rw [gate_smul_midpoint]; exact dist_mid_le_of (ih g k) (ih' g k)

theorem IsBox.harmless [NeZero E] {y z : Z} {k : Reg a E → β} (box : IsBox W (T.χ y)⁻¹ k) (g : Grid T a E Q R b) {v r}
    (e : IsError (E := E) Q (DigitLevelRegister.vec (I := Unit) (a := a) (E := E)) (T.χ z) v r) (h : z ∈ T.zone R) (m : y ∈ T.zone R) {p : Nat.Primes}
    (l : p ≤ Real.exp R) {π : GaussianInt} (c : p * T.χ z = T.χ y * π) : given (r (p.1 ^ (2 * a))) k ≤ Fintype.card (Coord a) * (100 * Q ^ 3 / √E) := by
  refine (e.given_le (g.pow_mem l) fun s s' x _ => ?_).trans_eq (by rw [Fintype.card_unit, Nat.cast_one, one_mul])
  have ne := chi_ne m.1
  obtain ⟨w, mem, -, near⟩ := box.steps x
  obtain ⟨w', mem', e⟩ := err_periodic (ρ := T.χ z / T.χ y) (ζ := T.χ y) (Δ := monom (T.χ y)⁻¹ * w) (q := p.1 ^ (2 * a)) (δ := 0)
    (by rw [Nat.cast_pow]; exact smul_monom_mem (π := π) (by rw [← mul_div_assoc, c, mul_div_cancel_left₀ _ ne])) ⟨w, mem, by simp [← mul_assoc, monom_mul_inv ne]⟩
  rw [mul_zero, mul_zero, norm_le_zero_iff, sub_eq_zero, div_mul_cancel₀ _ ne] at e
  refine ⟨w', mem', ?_⟩
  have o := one_le_pow₀ g.one_le (n := 2 * a)
  grw [← e, ← smul_sub, ← map_sub, _root_.norm_smul, Real.norm_natCast, Nat.cast_pow, l, norm_err_le, near, ← g.le_Q,
    norm_monom_le ((Cost.Tests.norm_chi_le h).1.trans (Real.exp_le_exp.2 (by linarith [g.two_le]))) g.one_le]
  simp only [← mul_div_assoc]; gcongr ?_ / _; nlinarith

structure TopRungConclusion [NeZero E] [Fintype X] (N : ℕ) (S : Finset Nat.Primes) (d₀ d : Z → Fin W → Unit → Coord a → ℤ) (hi : X → α) (M : Model G Ω)
    (l : Lens Ω (Core X a W E E₀)) (ν c ε η x K : ℝ) (Y : T.B.BandFlag) : Prop where
  isShiftPair_of_ne_zero (z) : T.B.ψ z ≠ 0 → IsShiftPair (T.χ z) K E E₀ (d₀ z) (d z)
  uses : M.Uses Y
  topFlagCondition : T.FunctionalBoundedBy c Y
  norm : ‖Y‖ ≤ c
  knows : KnowsErrors N M Y (l.get · |>.1.1.2) DigitLevelRegister.vec (3 / E) η
  follows : Follows S ε Y fun z ω => ν • (M.restrict l).neg (twinGoal (d₀ z) (d z) (ω.1.1 ^ a) hi)
  forgets : Forgets (M.restrict (l.trans (.trans .fst (.prod .snd .id)))) hi Y x

variable (T a) in
def Sized (S : Finset Nat.Primes) (R ρ K : ℝ) : Prop := ∀ q ∈ S, ∀ᵐ v ∂placesOver P.D q, ∃ g : GaussianInt, Mild a (g / ρ) K ∧ Complex.normSq g = q.1 ∧
  ∀ z, T.B.ψ z ≠ 0 → z * (P.θ (q, v))⁻¹ ∈ T.zone R ∧ (T.χ (z * (P.θ (q, v))⁻¹))⁻¹ = (T.χ z)⁻¹ * g

variable (T G) in
set_option maxHeartbeats 1000000 in
theorem step [Linear Z] [P.HasInfinity] : ∀ᶠ b : ℝ in atTop, ∀ x ≥ b ^ 18, T.Scale x → ∀ η > 0, ∀ {a N E E₀ Q W m : ℕ} [NeZero N] [NeZero E] [NeZero E₀]
    [NeZero W] {X α β Ω : Type} [Fintype X] [Nonempty X] [Fintype Ω] [Nonempty Ω] {R ν c s ε ρ K : ℝ} (_ : Grid T a E Q R b) {S : Finset Nat.Primes}
    {hi : X → α} {l₀ : Lens Ω (Fin W × Reg a E₀)} {d : Z → Fin W → _},
    (∀ M : Model G Ω, ∃ Y : T.B.BandFlag, Ladder N word M l₀ ν c s ε (x⁻¹ ^ 111) Y ∧ ‖Y‖ ≤ c) →
    (∀ M : Model G (Reg a E × X), ∃ (Y : T.B.BandFlag) (k : Z → _ → β), (∀ z ∈ T.zone R, IsBox W (T.χ z)⁻¹ (k z)) ∧ T.FunctionalBoundedBy c Y ∧ Size c Y ∧
      T.Imitates x R (fun z => ν • M.neg fun s => (k z s.1, hi s.2)) Y ∧ Follows S ε Y fun z ω => ν • M.neg fun s => (k (z * (P.θ ω)⁻¹) s.1, hi s.2)) →
    (∀ z, T.B.ψ z ≠ 0 → IsShift (a := a) (T.χ z) E word (d z) ∧ Mild a (T.χ z) K) → S.Nonempty → Sized T a S R ρ K → 1 ≤ ρ → (ρ ^ 2) ^ a = m →
    (∀ p ∈ T.primes x, p ≤ Real.exp R) → m ≤ W → W ≤ E₀ → E₀ ≤ E → 4 * Q * K ≤ E₀ → s + 2 * c + 6 ≤ b → ν ∈ Icc 0 1 → ν * √(9 * cr a (K ^ 2)) ≤ ε →
    ν * √(Fintype.card (Coord a) * Real.logb 2 W + Real.logb 2 m) ≤ 2 → 2 * √(Fintype.card (Coord a) * (100 * Q ^ 3 / √E)) ≤ x⁻¹ ^ 1000 →
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (l : Lens Ω (Core X a W E E₀)), ∀ M : Model G Ω, ∃ (Y : T.B.BandFlag) (d₀ : _),
      TopRungConclusion N S d₀ d hi M l ν (2 * c + 6) (515 * ε) η (x ^ 3) K Y := by
  filter_upwards [learn (G := G) T, eventually_ge_atTop 5] with b learn b5 x bx sc η ηp a N E E₀ Q W m _ _ _ _ X α β Ω _ _ _ _ R ν c s ε ρ K g S hi l₀ d
    lower boxes shift ne sized ρ1 ρm pr mW low up QE sb ⟨ν0, ν1⟩ small m1 rare
  have b1 : 1 ≤ b := by linarith
  have lx : b ≤ x := (le_self_pow₀ b1 (by simp)).trans bx
  have bi := inv_le_one_of_one_le₀ b1
  obtain ⟨v, r, fv, fr, er⟩ := g.exists_errors Unit
  obtain ⟨Ω', _, _, l, learn⟩ := learn x ((pow_le_pow_right₀ b1 (by simp)).trans bx) sc η ηp N (Ω × Reg a E × X)
  let core : Lens (Ω × Reg a E × X) (Core X a W E E₀) :=
    ⟨fun s => ((((l₀.get s.1).1, s.2.1), s.2.2), (l₀.get s.1).2), fun t s => (l₀.set (t.1.1.1, t.2) s.1, t.1.1.2, t.1.2), by simp, by simp, by simp⟩
  refine ⟨Ω', ‹_›, ‹_›, l.trans core, fun M => ?_⟩
  let M₁ := M.restrict l
  let C := M₁.restrict core
  have e₀ : (M₁.restrict .fst).restrict l₀ = C.restrict (.prod (.trans .fst .fst) .id) := by simp [C, core, Model.restrict, Lens.trans, funext_iff]
  have e₁ : M₁.restrict .snd = C.restrict (.trans .fst (.prod .snd .id)) := by simp [C, core, Model.restrict, Lens.trans, funext_iff]
  obtain ⟨Y₀, ⟨u₀, c₀, s₀, ⟨d₀, sd₀, shift₀, near⟩, w, sw, kw, hw⟩, n₀⟩ := lower (M₁.restrict .fst)
  obtain ⟨B, k, box, cB, sB, im, fB⟩ := boxes (M₁.restrict .snd)
  have lB : Leaks N (M₁.restrict .snd) B x (fun p z s => r z (p.1 ^ (2 * a)) s.1) x⁻¹ := leaks_box im ν0 fun p mem z n y h ⟨π, e⟩ => by
    have : given (fun s : Reg a E × X => r z (p.1 ^ (2 * a)) s.1) (fun s => (k y s.1, hi s.2)) ≤ _ :=
      le_trans (by exact given_mono (fun _ _ _ e => e) fun _ _ => congrArg Prod.fst) (((uniform_fst (Ω' := X)).given_eq _ _).trans_le
        ((box y h).harmless g (er z (g.mem n)) (g.mem n) h (pr p mem) e))
    exact le_trans (by grw [ν1, this, one_mul]) rare
  clear rare lower boxes
  have tw (z) (n : T.B.ψ z ≠ 0) : IsShiftPair (T.χ z) K E E₀ (d₀ z) (d z) :=
    ⟨(shift z n).2, NeZero.pos W, low, up, by grw [← up]; nlinarith [g.big.1, (shift z n).2.ge], shift₀ z n, (shift z n).1⟩
  let J := T.B.cells fun _ => ν • C.flag (linkWord ρ m)
  have cJ : T.FunctionalBoundedBy 0 J := .const (C.constW_flag _ ν)
  have mp : 0 < m := by exact_mod_cast (by rw [← ρm]; positivity : (0 : ℝ) < m)
  have sJ : Size (3 * 2) J := size_cells (C.constW_flag _ ν) (C.law_flag _) ν0 (by grw [ent_linkWord mp, m1])
  have kJ {β : Type} (v : Z → _ → β) : Knows N M₁ J v 0 := by simp only [J, C, M₁.flag_restrict]; exact knows_flag _ _
  have m0 := sB.nonneg; have s0 := s₀.nonneg; have uB := uses_box im
  have uX : M₁.Uses (Y₀ + B + J) := (u₀.of_restrict.add uB.of_restrict).add (Model.Uses.flag (M := C) _ _).of_restrict
  obtain ⟨Y, mix, ch, kv⟩ := learn M (fun s => linkVar (core.get s)) uX ((c₀.add cB).add cJ) (by linarith) (((s₀.add sB).add sJ).mono (by linarith))
    ((fv.comp fun v (s : Ω × Reg a E × X) => v s.2.1).mono g.two_le le_rfl) (sw.comp fun w (s : Ω × Reg a E × X) => w (l₀.get s.1))
    (fun p => (fr.comp fun r (s : Ω × Reg a E × X) => r (p.1 ^ (2 * a)) s.2.1).mono g.two_le lx)
    (((kw.lift.add (knows_rest uB fun _ _ _ => rfl)).add (kJ _)).mono (by simp)) (by
      have l₀ := Knows.leaks (N := N) (r := fun p z (s : Ω × Reg a E × X) => r z (p.1 ^ (2 * a)) s.2.1) sc (fun _ => knows_rest u₀ fun _ _ _ => rfl)
        (c₀.mono (by linarith)) (s₀.mono (by linarith))
      refine ((l₀.add lB.lift sc (c₀.mono ?_) (cB.mono ?_) (n₀.trans ?_) (sB.norm_le.trans ?_)).add
        (Knows.leaks sc (fun _ => kJ _) (cJ.mono ?_) (sJ.mono ?_)) sc ((c₀.add cB).mono ?_) (cJ.mono ?_) ((s₀.add sB).norm_le.trans ?_)
        (sJ.norm_le.trans ?_)).mono ?_
      any_goals linarith
      rw [show b⁻¹ ^ 17 = b * b⁻¹ ^ 18 by field_simp]
      linarith [(by rw [inv_pow]; gcongr : x⁻¹ ≤ b⁻¹ ^ 18), mul_le_mul_of_nonneg_right b5 (by positivity : 0 ≤ b⁻¹ ^ 18)])
    fun p h z n s s' x y k => (er z (g.mem n)).determined (g.pow_mem (pr p h)) k fun i => ((tw z n).err_le y (hw z n _ _ x ())).trans (by
      have : (0 : ℝ) < Q := by linarith [g.big]
      have : 0 < K := by linarith [(shift z n).2.ge]
      grw [← QE]; exact le_of_eq (by field_simp))
  refine ⟨Y, d₀, tw, mix.uses uX.of_restrict, ch.mono (by linarith), ?_, ⟨v, fv.1, kv, fun z n _ _ => (er z (g.mem n)).le⟩, ?_, fun h e θ p k => ?_⟩
  · have := mix.d2_le (D := 0) (δ := 0) fun _ _ => by simp
    simp only [d2_zero] at this
    linarith [GaussianFoundations.Flag.norm_add_le (Y₀ + B) J, GaussianFoundations.Flag.norm_add_le Y₀ B, sB.norm_le, sJ.norm_le]
  · have ε0 := fB.nonneg
    have f := (((Follows.const ne (constIn_neg _ ν (sd₀.comp goal)) near).add fB).add
      (.const (Y := J) ne (.const (C.constW_flag (linkWord ρ m) ν)) (d2_self _).le)).congr (η := 7 * ε) (by positivity)
      (fun z ω => C.constW_neg (twinGoal (d₀ z) (d z) (ω.1.1 ^ a) hi) ν) fun z n q mem => (sized q mem).mono fun _ ⟨π, size, norm, h⟩ => by
        rw [← GaussianFoundations.Flag.smul_add (h := ν0), ← GaussianFoundations.Flag.smul_add (h := ν0), d2_smul _ _ ν0, e₀, e₁]
        grw [(tw z n).d2_le ((h z n).2 ▸ box _ (h z n).1) size norm ρ1 ρm mW hi C]; linarith
    refine (f.of_dist (dist_mixed_le mix fun γ con => f.moves_le (η := 2 * ε) fun z n ω => ?_)).mono (by linarith)
    rw [aut_smul, d2_smul _ _ ν0, M₁.neg_restrict]
    refine (mul_le_mul_of_nonneg_left ((con z).d2_le M _) ν0).trans ?_
    grw [mul_left_comm, ← small]; gcongr
    refine le_trans ?_ ((core.uniform.given_eq _ _).trans_le (((tw z n).given_forced (er z (g.mem n)) (ω.1.1 ^ a) hi).trans
      (by linarith [cr_nonneg_of_nonneg (a := a) (sq_nonneg K)])))
    exact given_mono (fun _ _ _ e => e) fun _ _ e => congr($e.1)
  · change moves ((C.restrict (.trans .fst (.prod .snd .id))).gates h) _ ≤ _
    have a₀ : moves ((M₁.restrict .snd).gates h) Y₀ = 0 := dist_eq_zero.2 (by rw [M₁.gates_restrict]; exact u₀.fixed fun _ _ _ => rfl)
    have a₁ := forgets_box im ⟨ν0, ν1⟩ h e θ p k
    have a₂ := mix.moves_le (g := Lens.snd.perms h) fun z s => by simp [core, linkVar, diff, e]
    have a₃ : moves ((M₁.restrict .snd).gates h) J = 0 := by
      rw [e₁, C.gates_restrict]; exact (moves_flag ν fun z s s' => by simp [linkWord, diff, e]).1
    rw [← M₁.gates_restrict] at a₂
    grw [← e₁, a₂, moves_add, moves_add, a₀, a₁, a₃]; simp

end FiniteCoverTheory.Generic.Tests
