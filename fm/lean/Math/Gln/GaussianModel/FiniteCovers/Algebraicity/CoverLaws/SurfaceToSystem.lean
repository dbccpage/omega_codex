import Gln.GaussianModel.FiniteCovers.Algebraicity.CoverLaws.TensorPowerTails
import Gln.GaussianModel.FiniteCovers.Algebraicity.CoverLaws.Subsystem
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Average.FlagsTransports
import Gln.GaussianModel.FiniteCovers.Algebraicity.Surface.Defs
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Inside
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Shtuka₂ Host FiniteCoverTheory.Flags Av Real Gate Function
variable {G : Type} [Group G] [Fintype G] {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {K : Cells 𝒟 G} [Terms W K] {M : Marked G}
  (I : Link K M) {Ω Ω' Ξ : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ]
  {C C' : ℕ × G → M.Flag Ω} {Good : ℕ → Prop} {A : Finset ℕ}

def level (G : Type) (b : ℝ) : ℝ := 1 + 2 * Nat.card G * b ^ 2

theorem log_level {a b c : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (h : 1 + a + log (2 + b) ≤ c) :
    1 + a + log (2 + level G b) ≤ (2 + 2 * Nat.card G) * c := by
  have n : (1 : ℝ) ≤ Nat.card G := mod_cast Nat.card_pos
  have l : 0 ≤ log (2 + b) := log_nonneg (by linarith)
  have : log (2 + level G b) ≤ log (2 * Nat.card G * (2 + b) ^ 2) :=
    log_le_log (by unfold level; positivity) (by unfold level; nlinarith)
  rw [log_mul (by positivity) (by positivity), log_pow] at this
  push_cast at this
  nlinarith [log_le_self (x := 2 * Nat.card G) (by positivity)]

theorem sum_log_nonneg (A : Finset ℕ) : 0 ≤ ∑ q ∈ A, log q := Finset.sum_nonneg fun _ _ => log_natCast_nonneg _

namespace Link

@[simp] theorem up_zero : up I.toIn (0 : M.Flag Ω) = 0 := GaussianFoundations.Flag.map_zero _

theorem marked (h : MarkedAt M.Split Good A C) : MarkedAt K.Split Good A fun v => up I.toIn (C v) :=
  I.split ▸ h.map (up I.toIn)

theorem translateAverage_up (h : IsMarking M.Split C) (s σ) : translateAverage (fun v => up I.toIn (C v)) s σ = up I.toIn (translateAverage C s σ) := by
  rw [translateAverage, translateAverage, up, emb_dil (I.embed Ω), ← up, ← I.average_lift (h.turn s σ)]
  simp only [turn, up, emb_dil (I.embed Ω)]; rfl

theorem dist_red (ω) (y z : M.Flag Ω) : dist (GaussianFoundations.Flag.map (up I.toIn y) (fibreAt ω).red) (GaussianFoundations.Flag.map (up I.toIn z) (fibreAt ω).red) =
    dist ((I.hom ω).flag y) ((I.hom ω).flag z) := by
  obtain ⟨f, a, q⟩ := I.exists_embed ω Ω
  rw [← a.dist_map, (I.hom ω).flag_eq_map y, (I.hom ω).flag_eq_map z]
  exact congrArg₂ dist (GaussianFoundations.Flag.ext fun t => (q (y t)).symm) (GaussianFoundations.Flag.ext fun t => (q (z t)).symm)

theorem J_le {v : ℕ × G} (y : M.Flag Ω) {m : M.Flag Ω} {ε : ℝ} (prime : v.1.Prime) (n : Neutral m) (p : 0 < ε) :
    ∃ ω, J v y m ≤ GaussianFoundations.Flag.pair ((I.hom ω).flag y) ((I.hom ω).flag m) + ε := by
  refine (Av.Terms.J_le (up I.toIn y) prime (I.neutral_up n) p).imp fun ω h => ?_
  rw [I.J_up, Average.pair_map_map (fibreAt ω).grade_red, dist_red, (I.embed _).norm, (I.embed _).norm] at h
  simpa only [pair_eq, System.Hom.size_flag] using h

theorem tails (h : IsMarking M.Split C) (k : ∀ v, IsChartFlag M.toSystem (C v)) {b η : ℝ} (p : 0 < η)
    (le : (mass fun v => ‖C v‖) ≤ b * η) : Tails (fun v => up I.toIn (C v)) (level G b * η) η := by
  have r : 0 < level G b * η := by unfold level; positivity
  have s := (h.map (@norm (GaussianFoundations.Flag _) _)).toSupp
  have q := (mass_nonneg fun v => GaussianFoundations.Flag.norm_nonneg (C v)).trans le
  refine ⟨r.le, le_of_mul_le_mul_left ?_ r⟩
  simp only [up, ← map_clip_embedding (I.embed Ω), (I.embed Ω).dist_map, ← mass_const_mul]
  refine (le_abs_self _).trans ((abs_mass_le (s.map fun _ x => 2 * Nat.card G * (b * η) * x) fun v => ?_).trans ?_)
  · have := (le_card_mul_mass s (fun _ => GaussianFoundations.Flag.norm_nonneg _) v).trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))
    rw [abs_of_nonneg (by positivity)]
    nlinarith [(k v).mul_dist_clip_le_norm_sq r.le, GaussianFoundations.Flag.norm_nonneg (C v)]
  · grw [mass_const_mul, le, level]; linarith [sq_nonneg η]

theorem exists_prod (e : Ω × Ω' ≃ Ξ) : ∃ φ ψ, IsProd φ ψ ∧
    (∀ y, GaussianFoundations.Flag.map (up I.toIn y) φ = up I.toIn (M.move e (M.oplus y 0))) ∧
    ∀ z, GaussianFoundations.Flag.map (up I.toIn z) ψ = up I.toIn (M.move e (M.oplus 0 z)) := by
  obtain ⟨φ, ψ, p, a⟩ := exists_oplus I.toIn Ω Ω'
  obtain ⟨f, i, b⟩ := exists_move I.toIn e
  refine ⟨f.comp φ, f.comp ψ, i.isProd p, fun y => ?_, fun y => ?_⟩
  · rw [← b, ← a, up_zero, GaussianFoundations.Flag.map_zero _, FiniteCoverTheory.Flags.coneAdd_zero₂, GaussianFoundations.Flag.map_map _ φ f]
  · rw [← b, ← a, up_zero, GaussianFoundations.Flag.map_zero _, FiniteCoverTheory.Flags.flag_zero_add, GaussianFoundations.Flag.map_map _ ψ f]

theorem gated (e : Ω × Ω' ≃ Ξ) (k : ℕ × G → Equiv.Perm (Ω × Ω')) {c : M.Flag Ω} {L : ℕ × G → M.Flag Ω'} {E : ℕ × G → M.Flag Ξ}
    {s : Set (GaussianFoundations.Flag (W.Sub Unit))} (hc : IsChartFlag M.toSystem c) (hL : ∀ v, IsChartFlag M.toSystem (L v))
    (hE : ∀ v, M.move e (M.move (k v) (M.oplus 0 (L v))) = E v) (a : ∀ v, IsFixedPt (M.move (k v)) (M.oplus c 0))
    (b : ∀ v, IsFixedPt (M.move (k v)) (M.oplus c (L v)))
    (f : ∀ x ∈ s, ∃ y, up I.toIn y = x ∧ ∀ v, IsFixedPt (M.move (k v)) (M.oplus y 0)) :
    ∃ φ ψ, Gated φ ψ s (up I.toIn c) (fun v => up I.toIn (L v)) (fun v => up I.toIn (E v)) ∧
      (∀ y, GaussianFoundations.Flag.map (up I.toIn y) φ = up I.toIn (M.move e (M.oplus y 0))) ∧
      ∀ z, GaussianFoundations.Flag.map (up I.toIn z) ψ = up I.toIn (M.move e (M.oplus 0 z)) := by
  obtain ⟨φ, ψ, p, l, r⟩ := I.exists_prod e
  refine ⟨φ, ψ, ⟨p, fun v => I.neutral_up (hL v).neutral, fun v => ((I.embed _).mean _).trans (hL v).len_eq,
    I.neutral_up hc.neutral, ((I.embed _).mean _).trans hc.len_eq, fun v => ?_, fun v => ?_⟩, l, r⟩
  · simp only [l, r, ← hE, ← (I.embed Ξ).map_add, ← M.move_add₂]
    conv_lhs => rw [← (a v).eq, ← M.move_add₂]
    rw [← M.oplus_eq_add, (b v).eq]
  · obtain ⟨g, i, h⟩ := exists_move I.toIn (e.symm.trans ((k v).trans e))
    simp only [← M.move_move] at h
    refine ⟨g, i, by rw [r, h, M.move_symm_move, hE], fun x m => ?_⟩
    obtain ⟨y, rfl, q⟩ := m.elim (fun m => ⟨c, m.symm, a⟩) (f x)
    rw [l, h, M.move_symm_move, (q v).eq]

section
variable {Ω₀ Ω₁ A' : Type} [Finite Ω₀] [Nonempty Ω₀] [Finite Ω₁] [Nonempty Ω₁] [Finite A'] [AddCommGroup A']
  (X : M.Gates Good A Ω₀ Ω₁ A')

def big (v : ℕ × G) : M.Flag ((Ω₀ × Ω₁) × A') := M.move (gate fun x : Ω₀ × Ω₁ => X.f v x.2) (M.oplus 0 (X.L v))

theorem big_eq : big X = fun v => M.move (Equiv.prodAssoc ..).symm (M.oplus 0 (M.gated X.L X.f v)) :=
  funext fun v => by rw [Marked.gated, ← move_gate_snd_oplus _ M.exact, M.zero_oplus_zero, big]

theorem fixed_snd {f : Ω₁ → A'} {y l} (a : IsFixedPt (M.move (gate f)) (M.oplus y l)) (x : M.Flag Ω₀) :
    IsFixedPt (M.move (gate fun x : Ω₀ × Ω₁ => f x.2)) (M.oplus (M.oplus x y) l) := by
  rw [IsFixedPt, move_gate_snd_oplus _ M.exact, a.eq, M.oplus_assoc_symm _ _ M.exact]

theorem fixed_whole (f : Ω₀ × Ω₁ → A') : IsFixedPt (M.move (gate f)) (M.oplus (M.whole _ X.Δ) 0) := by
  simpa only [M.oplus_whole] using move_gate_fixes_oplus_whole M.toSystem f X.Δ_pos.le X.Δ_pos.le

theorem first : ∃ φ ψ, Gated φ ψ (.range (fun v => up I.toIn (M.oplus (0 : M.Flag Ω₀) (X.F v))) ∪
      .range fun v => up I.toIn (M.move (.prodCongrRight X.γ) (M.oplus 0 (X.F v))))
      (up I.toIn (M.whole (Ω₀ × Ω₁) X.Δ)) (fun v => up I.toIn (X.L v)) (fun v => up I.toIn (big X v)) ∧
    (∀ y : M.Flag (Ω₀ × Ω₁), GaussianFoundations.Flag.map (up I.toIn y) φ = up I.toIn (M.oplus y (0 : M.Flag A'))) ∧
      ∀ z : M.Flag A', GaussianFoundations.Flag.map (up I.toIn z) ψ = up I.toIn (M.oplus (0 : M.Flag (Ω₀ × Ω₁)) z) := by
  refine (I.gated (.refl _) (fun v => gate fun x : Ω₀ × Ω₁ => X.f v x.2) (E := big X) (isChartFlag_whole _ X.Δ) X.chart_L
    (fun v => M.move_refl _) (fun v => fixed_whole X _) (fun v => ?_) ?_).imp fun φ => .imp fun ψ h =>
      ⟨h.1, by simpa only [M.move_refl] using h.2⟩
  · simpa only [M.oplus_whole] using fixed_snd (X.graded v) (M.whole Ω₀ X.Δ)
  · rintro _ (⟨v', rfl⟩ | ⟨v', rfl⟩)
    · exact ⟨_, rfl, fun v => fixed_snd (X.plain v v') _⟩
    · refine ⟨_, rfl, fun v => ?_⟩
      rw [IsFixedPt, move_gate_oplus_move]
      exact (congrArg _ (X.plain' v v')).trans (by rw [M.move_oplus, M.move_refl])

theorem move_middle (y : M.Flag Ω₁) : M.move (middle Ω₁ Ω₀ A') (M.oplus y 0) = M.oplus (M.oplus 0 y) 0 := by
  have w := move_gate_fst_oplus M.toSystem M.exact (0 : Ω₀ → A') 0 y 0
  rw [show gate (fun x : Ω₀ × Ω₁ => (0 : Ω₀ → A') x.1) = _ from gate_zero_eq_refl] at w
  simpa only [M.zero_oplus_zero, M.move_zero, M.move_refl] using w.symm

def rest (v : ℕ × G) : Equiv.Perm (Ω₁ × Ω₀ × A') :=
  ((middle Ω₁ Ω₀ A').trans (gate fun x => X.f v (X.γ x.1 x.2) - X.m v x.1)).trans (middle ..).symm

theorem move_rest (v y) : M.move (middle ..) (M.move (rest X v) y) =
    M.move (gate fun x => X.f v (X.γ x.1 x.2) - X.m v x.1) (M.move (middle ..) y) := by
  rw [M.move_move, rest, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl, ← M.move_move]

theorem fixed_rest {v y} (a : IsFixedPt (M.move (gate fun x : Ω₀ × Ω₁ => X.f v (X.γ x.1 x.2))) (M.oplus (M.oplus 0 y) 0)) :
    IsFixedPt (M.move (rest X v)) (M.oplus y 0) := by
  have w := move_gate_fst_oplus M.toSystem M.exact (X.m v) 0 y 0
  simp only [M.zero_oplus_zero, M.move_zero] at w
  refine LeftInverse.injective (M.move_symm_move (middle Ω₁ Ω₀ A')) ?_
  conv_lhs => rw [move_rest, ← w, move_gate_comp]
  simp only [add_sub_cancel, a.eq, move_middle]

theorem second : ∃ φ ψ, Gated φ ψ (.range fun v => up I.toIn (X.F v)) (up I.toIn (M.whole Ω₁ X.Δ))
      (fun v => up I.toIn (M.gated X.L X.m v)) (fun v => up I.toIn (big X v)) ∧
    ∀ y, GaussianFoundations.Flag.map (up I.toIn y) φ = up I.toIn (M.oplus (M.move (.prodCongrRight X.γ) (M.oplus 0 y)) (0 : M.Flag A')) := by
  refine (I.gated ((middle Ω₁ Ω₀ A').trans ((Equiv.prodCongrRight X.γ).prodCongr (.refl _))) (rest X) (E := big X)
    (L := M.gated X.L X.m) (isChartFlag_whole _ X.Δ) (fun v => ((isChartFlag_zero _).oplus (X.chart_L v)).move _)
    (fun v => ?_) (fun v => fixed_rest X ?_) (fun v => ?_) ?_).imp fun φ => .imp fun ψ h =>
      ⟨h.1, fun y => by rw [h.2.1, ← M.move_move, move_middle, M.move_oplus, M.move_refl]⟩
  · conv_rhs => rw [big, ← M.move_zero (Equiv.prodCongrRight X.γ), move_gate_oplus_move]
    rw [← M.move_move, move_rest, Marked.gated, ← move_gate_fst_oplus _ M.exact, move_gate_comp]
    simp only [add_sub_cancel, M.zero_oplus_zero]; rfl
  · simpa only [M.whole_zero] using move_gate_fixes_oplus_whole M.toSystem (fun x => X.f v (X.γ x.1 x.2)) le_rfl X.Δ_pos.le
  · refine LeftInverse.injective (M.move_symm_move (middle Ω₁ Ω₀ A')) ?_
    rw [move_rest, Marked.gated, ← move_gate_fst_oplus _ M.exact, move_gate_comm, (X.graded' v).eq]
  · rintro _ ⟨v', rfl⟩
    exact ⟨_, rfl, fun v => fixed_rest X (X.plain' v v')⟩

theorem dist_lift (u : Ω₁ → A') (s : ℝ) (v) : dist (M.oplus ((s : ℝ) • M.oplus 0 (X.F v)) 0 + big X v)
      (M.move (gate fun x : Ω₀ × Ω₁ => u x.2) (M.oplus ((s : ℝ) • M.oplus 0 (X.F v)) 0 + M.oplus 0 (X.L v))) =
    dist (M.move (gate (X.f v)) (M.oplus ((s : ℝ) • X.F v) (X.L v))) (M.move (gate u) (M.oplus ((s : ℝ) • X.F v) (X.L v))) := by
  have a := congrArg (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul s) (fixed_snd (X.plain v v) (0 : M.Flag Ω₀)).eq
  simp only [← M.move_dil, M.dil_oplus, GaussianFoundations.Flag.smul_zero] at a
  rw [← M.oplus_eq_add, M.dil_oplus, GaussianFoundations.Flag.smul_zero, ← a, big, ← M.move_add₂, ← M.oplus_eq_add, move_gate_snd_oplus _ M.exact,
    move_gate_snd_oplus _ M.exact, M.dist_move, M.dist_oplus_right _ _ _ M.exact]

theorem loc_big (z : M.Flag A') : loc (big X) (M.oplus 0 z) = loc (M.gated X.L X.f) (M.oplus 0 z) := by
  rw [big_eq, ← M.zero_oplus_zero (Ω := Ω₀), ← M.oplus_assoc_symm _ _ M.exact, M.loc_move,
    M.loc_oplus .zero (marked_f X).isMarking]
  simp

end

theorem loc_up (C : ℕ × G → M.Flag Ω) (y) : loc (fun v => up I.toIn (C v)) (up I.toIn y) = loc C y := by simp only [loc, I.J_up]

theorem centre (h : ∀ v, IsChartFlag M.toSystem (C v)) (b : ℝ) : Centre (up I.toIn (M.whole Ω b)) fun v => up I.toIn (C v) :=
  ⟨up I.toIn (M.whole Ω (-b)), I.neutral_up (M.neutral_whole _),
    by rw [← (I.embed _).map_add, M.whole_add_whole, add_neg_cancel, M.whole_zero, ← up, up_zero],
    fun v => by simpa only [(I.embed _).pair] using (h v).pair_whole b⟩

variable (Q : Surface K)

theorem withTail (h : Q.Seesaw) {p : ℕ} (good : Q.Good p) : ∃ k κ, WithTail Q.Good (I.hom (Q.place (p, 1))) p k κ := by
  obtain ⟨k, κ, h⟩ := h p good
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 2 + 2 * Nat.card G := ⟨_, rfl⟩
  have n1 : 1 ≤ n := by linarith [(Nat.card G).cast_nonneg (α := ℝ)]
  refine ⟨k * n ^ 2, κ, @fun Ω₀ Ω₁ A' _ _ _ _ _ _ A X z z' ε D c η b out e0 e1 η0 le hc H d d' lo hi => ?_⟩
  have D0 := dist_nonneg.trans d
  have Dn : D ≤ n * D := le_mul_of_one_le_left D0 n1
  have b0 : 0 ≤ b := nonneg_of_mul_nonneg_left ((mass_nonneg fun _ => GaussianFoundations.Flag.norm_nonneg _).trans H.size_le) η0
  have mF := marked_F X
  have mL := marked_L X
  have mC := mF.map (M.oplus (0 : M.Flag Ω₀))
  have mC' := mC.map (M.move (.prodCongrRight X.γ))
  have cC (v) := (isChartFlag_zero (Ω := Ω₀) _).oplus (X.chart_F v)
  have sC (y : M.Flag Ω₁) : ‖M.oplus (0 : M.Flag Ω₀) y‖ = ‖y‖ := by rw [M.zero_oplus, (M.embed_inr _ _).norm]
  have mE := ((marked_f X).map (M.oplus (0 : M.Flag Ω₀))).map (M.move (Equiv.prodAssoc ..).symm)
  rw [← big_eq] at mE
  obtain ⟨φ, ψ, g, l, r⟩ := I.first X
  obtain ⟨φ₁, ψ₂, g₁, l₁⟩ := I.second X
  have all := (I.marked mC).map₂ ((I.marked mC').map₂ ((I.marked mL).map₂ ((I.marked (marked_m X)).map₂ (I.marked mE)
    Prod.mk rfl) Prod.mk rfl) Prod.mk rfl) Prod.mk rfl
  have := h (z := up I.toIn z) (z' := up I.toIn z') (D := n * D) (c := n * c) (R := level G b * η) (φ := φ) (φ₁ := φ₁)
    (C₁ := fun v => up I.toIn (X.F v)) all out (fun v => I.neutral_up (cC v).neutral)
    (fun v => I.neutral_up ((cC v).move _).neutral) (fun v => by rw [l₁, l]) g g₁ (I.centre cC _) e0 e1 η0
    (by linarith [mul_le_mul_of_nonneg_left le (zero_le_one.trans n1)])
    (I.tails mC.isMarking cC η0 (by simpa only [sC] using H.size_le))
    (I.tails mC'.isMarking (fun v => (cC v).move _) η0 (by simpa only [M.size_move, sC] using H.size_le))
    (by rw [mul_div_cancel_right₀ _ η0.ne', hn]; exact log_level (sum_log_nonneg A) b0 hc) (fun s m => ?_) (fun σ s m => ?_)
    (by rw [I.height_up]; exact H.height_z) (((I.embed _).mean _).trans H.len_z) ?_ ?_ ?_ ?_ ?_
  · rw [I.average_lift mL.isMarking, I.average_lift (marked_m X).isMarking, (I.embed _).norm, (I.embed _).norm] at this
    unfold Gate.defect; linarith only [this]
  · obtain ⟨u, q⟩ := H.lifts s m
    obtain ⟨f, i, w⟩ := exists_move I.toIn (gate fun x : Ω₀ × Ω₁ => u x.2)
    refine ⟨f, i, by rw [l, w, (fixed_whole X _).eq], le_of_eq_of_le (congrArg mass (funext fun v => ?_)) q⟩
    rw [← emb_dil (I.embed _), l, r, ← (I.embed _).map_add, ← (I.embed _).map_add, w, (I.embed _).dist_map, dist_lift]
  · rw [I.translateAverage_up mC.isMarking, I.translateAverage_up mC'.isMarking, dist_red, M.translateAverage_move _ mC.isMarking,
      M.translateAverage_oplus .zero mF.isMarking, translateAverage_zero]
    exact H.agree s m σ
  · rw [I.average_lift mL.isMarking, (I.embed _).dist_map]; exact d.trans Dn
  · grw [I.average_lift mL.isMarking, (I.embed _).dist_map, d', ← Dn]
  · rw [← GaussianFoundations.Flag.map_shift, (I.embed _).map_le]; exact (shift_le_shift le_rfl (by gcongr)).trans lo
  · rw [← GaussianFoundations.Flag.map_shift, (I.embed _).map_le]; exact hi.trans (shift_le_shift le_rfl (by gcongr))
  · rw [r, loc_up, loc_big, I.average_lift mL.isMarking, (I.embed _).pair, I.height_up]
    exact H.price.trans (by gcongr)

def rules (sc : Q.Scaling) (see : Q.Seesaw) (fans : Fan.HasFans M) : Rules M where
  fans := fans
  Good := Q.Good
  prime := Q.prime
  eventually_good := Q.eventually_good
  good_of_split h := Q.good_of_split (I.split ▸ h)
  share := I.split ▸ Q.share
  fibre v := I.system (Q.place v)
  exact _ := I.exact _
  red v := I.hom (Q.place v)
  J_le y _ _ good n p := let ⟨ω, h⟩ := I.J_le y (Q.prime good) n p; ⟨_, I.exact ω, I.hom ω, h⟩
  norm_translateAverage σ h n p := by
    simpa only [I.translateAverage_up h.isMarking, I.average_lift h.isMarking, (I.embed _).norm] using
      sc.norm_translateAverage σ (I.marked h) (fun v => I.neutral_up (n v)) p
  pair_translateAverage σ z h n p k := by
    simpa only [I.translateAverage_up h.isMarking, I.average_lift h.isMarking, (I.embed _).pair] using
      sc.pair_translateAverage σ (I.marked h) (fun v => I.neutral_up (n v)) p (I.neutral_up k)
  cross good := by
    obtain ⟨φ, a, b⟩ := Q.isPlace good
    refine ⟨φ, I.split ▸ b, fun σ h n o p => dist_eq_zero.1 ?_⟩
    rw [← dist_red, ← I.translateAverage_up h.isMarking, ← I.translateAverage_up h.isMarking, dist_eq_zero]
    exact sc.cross σ good a (I.marked h) (fun v => I.neutral_up (n v)) o p
  depth := by
    obtain ⟨k, dp⟩ := sc.depth
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 2 + 2 * Nat.card G := ⟨_, rfl⟩
    have n1 : 1 ≤ n := by linarith [(Nat.card G).cast_nonneg (α := ℝ)]
    refine ⟨max 2 (max k (k * n)), @fun Ω _ _ A C y v γ c η T s σ h ch cy good out T1 s0 hc near => ?_⟩
    rcases eq_or_ne y 0 with rfl | y0
    · simp
    replace y0 := size_pos.2 y0
    have T0 := one_pos.trans_le T1
    have a0 := mul_pos T0 y0
    have h' := h.map (M.move γ)
    have b0 := div_nonneg (mass_nonneg fun v => GaussianFoundations.Flag.norm_nonneg (C v)) y0.le
    have le : (mass fun v => ‖(C v : GaussianFoundations.Flag _)‖) ≤ (mass fun v => ‖(C v : GaussianFoundations.Flag _)‖) / ‖(y : GaussianFoundations.Flag _)‖ * (T * ‖(y : GaussianFoundations.Flag _)‖) := by
      grw [← T1, one_mul, div_mul_cancel₀ _ y0.ne']
    have l0 := add_nonneg (log_natCast_nonneg v.1) (sum_log_nonneg A)
    have c0 : 0 ≤ c := by linarith [log_nonneg (x := 2 + (mass fun v => ‖(C v : GaussianFoundations.Flag _)‖) / ‖(y : GaussianFoundations.Flag _)‖) (by linarith)]
    have η0 := dist_nonneg.trans (near 1 one_pos 1 fun _ => rfl)
    have main := dp (c := n * c) (η := η) σ (I.marked h) (I.marked h') (fun v => I.neutral_up (ch v).neutral)
      (fun v => I.neutral_up ((ch v).move γ).neutral) (I.neutral_up (neutral_clip_of_neutral cy.neutral _ _)) a0
      (inCap_map _ (clip_mem_Icc_const y (neg_le_self a0.le))) (I.tails h.isMarking ch a0 le)
      (I.tails h'.isMarking (fun v => (ch v).move γ) a0 (by simpa only [M.size_move] using le)) good out s0
      (by rw [mul_div_cancel_right₀ _ a0.ne', hn, add_assoc 1]; exact log_level l0 b0 (by linarith)) fun σ f s p => by
        rw [I.translateAverage_up h.isMarking, I.translateAverage_up h'.isMarking, dist_red, M.translateAverage_move γ h.isMarking]
        exact near s p σ (I.split ▸ f)
    rw [I.translateAverage_up h.isMarking, I.translateAverage_up h'.isMarking, ← emb_dil (I.embed _), I.J_up, I.J_up, M.translateAverage_move γ h.isMarking] at main
    have q := J_quad (v.1, v.2 * σ) (translateAverage C s σ) (M.move γ (translateAverage C s σ)) ((s : ℝ) • y : GaussianFoundations.Flag _) ((s : ℝ) • clip y (-(T * ‖(y : GaussianFoundations.Flag _)‖)) (T * ‖(y : GaussianFoundations.Flag _)‖) : GaussianFoundations.Flag _)
    have t := (le_mul_of_one_le_left dist_nonneg T1).trans (cy.mul_dist_clip_le_exp T0.le)
    grw [dist_dil_all, max_eq_left s0.le, t, show -T ^ 2 / 4 ≤ -T ^ 2 / 8 by linarith [sq_nonneg T]] at q
    have p0 := log_natCast_nonneg v.1
    calc _ ≤ k * (s * ‖(y : GaussianFoundations.Flag _)‖ * (T * η)) + k * n * (s * ‖(y : GaussianFoundations.Flag _)‖ * (T ^ 2 * ‖(y : GaussianFoundations.Flag _)‖ * c / log v.1)) +
          2 * (s * ‖(y : GaussianFoundations.Flag _)‖ * (dist (translateAverage C s σ) (M.move γ (translateAverage C s σ)) * exp (-T ^ 2 / 8))) := by
          refine le_trans (le_trans (le_of_eq (congrArg _ (by ring))) (abs_add_le ..)) ((add_le_add main q).trans_eq (by ring))
      _ ≤ _ := by
          simp only [mul_add, mul_assoc (max ..)]
          gcongr <;> simp
  seesaw {p} good := by
    obtain ⟨k, κ, w⟩ := I.withTail Q see good
    refine ⟨4 * k, κ, @fun Ω₀ Ω₁ A' _ _ _ _ _ _ A X z ε D c η out e0 e1 η0 le hc lifts agree ht l d price => ?_⟩
    have b0 := div_nonneg (mass_nonneg fun v => GaussianFoundations.Flag.norm_nonneg (X.F v)) η0.le
    have c0 : 0 < c := by linarith [log_nonneg (x := 2 + (mass fun v => ‖(X.F v : GaussianFoundations.Flag _)‖) / η) (by linarith), sum_log_nonneg A]
    have D0 : 0 < D := pos_of_mul_pos_right ((mul_pos c0 η0).trans_le le) (by positivity)
    have := WithTail.seesaw X w (D := 2 * D) (I.exact _) out e0 e1 hc (by positivity) η0
      (le.trans (by gcongr; linarith)) ⟨(div_mul_cancel₀ _ η0.ne').ge, lifts, agree, ht, l, price.trans (by gcongr; linarith)⟩
      (by linarith)
    unfold Gate.defect at this; linarith

end Link
end FiniteCoverTheory.DivisibilityMarkings.Inside
