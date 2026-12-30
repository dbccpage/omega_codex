import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.Properties
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.Build
open FiniteCoverTheory.Flags Filter Topology Shtuka₂
open scoped ENNReal
variable {G : Type} [Fintype G] [Nonempty G] {Split : ℕ → Prop} {L L' M : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice L'] [GaussianFoundations.RankLattice L'] [CompleteSpace L'] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M]
  {α : Type*} [Zero α]

def put (C : ℕ × G → α) (n : ℕ) (m : α) (v : ℕ × G) : α := if v.1 = n then m else C v

theorem isMarking_put_of_isMarking {C : ℕ × G → α} (h : IsMarking Split C) (n : ℕ) (m : α) : IsMarking Split (put C n m) :=
  let ⟨S, z⟩ := h.supp
  ⟨⟨insert n S, fun v k => by grind [put]⟩, fun p a b k => by simp only [put, h.unsplit p a b k]⟩

theorem mass_put_eq_add_sum {C : ℕ × G → α} (f : ℕ × G → α → ℝ) (h : Supp fun v => f v (C v)) (n : ℕ) (m : α) :
    (mass fun v => f v (put C n m v)) = (mass fun v => f v (C v)) + (∑ γ, (f (n, γ) m - f (n, γ) (C (n, γ)))) / Nat.card G := by
  have z (v : ℕ × G) (k : v.1 ∉ ({n} : Finset ℕ)) : f v (put C n m v) - f v (C v) = 0 := by simp_all [put]
  simpa [mass_eq_sum z, show ∀ γ, put C n m (n, γ) = m by simp [put]] using mass_add h ⟨_, z⟩

variable [inst : Averages G Split L] {C : ℕ × G → GaussianFoundations.Flag L} {y : GaussianFoundations.Flag L}
include inst

theorem loc_put_eq_add_sum (h : IsMarking Split C) (n : ℕ) (m y : GaussianFoundations.Flag L) :
    loc (put C n m) y = loc C y + (∑ γ, (J (n, γ) y m - J (n, γ) y (C (n, γ)))) / Nat.card G :=
  mass_put_eq_add_sum (fun v => J v y) (h.supp_J y) n m

theorem loc_anchor (h : IsMarking Split C) {n : ℕ} (k : ¬n.Prime) {a : GaussianFoundations.Flag L} (e : ∀ γ, C (n, γ) = a) (m y : GaussianFoundations.Flag L) :
    loc (put C n m) y = loc C y + (GaussianFoundations.Flag.pair y m - GaussianFoundations.Flag.pair y a) := by
  simp only [loc_put_eq_add_sum h, e, J_generic (v := (n, _)) _ _ k, Finset.sum_const]
  simp

theorem tendsto_J (d : Dense {y : GaussianFoundations.Flag L | height y ≠ ∞}) (γ : G) (y m : GaussianFoundations.Flag L) : Tendsto (fun p : ℕ => J (p, γ) y m) atTop (𝓝 (GaussianFoundations.Flag.pair y m)) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (pair_le_J ..), fun r l => ?_⟩
  obtain ⟨⟨y', m'⟩, ⟨hy, hm⟩, near⟩ := (d.prod d).exists_mem_open
    (U := {x | GaussianFoundations.Flag.pair x.1 x.2 + (dist y x.1 * ‖m‖ + ‖(x.1 : GaussianFoundations.Flag _)‖ * dist m x.2) < r}) (isOpen_lt (by fun_prop) (by fun_prop))
    ⟨(y, m), by simpa⟩
  obtain ⟨ε, q, e⟩ := exists_pos_add_of_lt' (α := ℝ) (b := r) near.out
  dsimp only at hy hm e
  suffices ∀ᶠ p : ℕ in atTop, J (p, γ) y' m' < GaussianFoundations.Flag.pair y' m' + ε from this.mono fun p k => by
    linarith [(abs_le.1 (abs_J_sub_left (p, γ) y y' m)).2, (abs_le.1 (abs_J_sub_right (p, γ) y' m m')).2]
  rw [← Nat.cofinite_eq_atTop]
  by_contra inf
  have g : (0 : ℝ) < Nat.card G := Nat.cast_pos.2 Nat.card_pos
  obtain ⟨δ, δ0, rfl⟩ : ∃ δ > 0, ε = 2 * δ * Nat.card G := ⟨ε / 2 / Nat.card G, by positivity, by field_simp⟩
  obtain ⟨N, a, b⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop ((height y').toReal / δ)).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * ‖y'‖ ^ 2 * (height m').toReal / δ ^ 2))).exists
  have N0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) b
  obtain ⟨S, sub, card⟩ := Set.Infinite.exists_subset_card_eq inf N
  let C (v : ℕ × G) := if v.1 ∈ S then m' else 0
  have h : IsMarking Split C := ⟨⟨S, fun _ k => ite_eq_right k⟩, fun _ _ _ _ => rfl⟩
  have low (x : GaussianFoundations.Flag L) (c : ℝ) (k : ∀ p ∈ S, GaussianFoundations.Flag.pair x m' + c * Nat.card G ≤ J (p, γ) x m') : N * (GaussianFoundations.Flag.pair x m' + c) ≤ loc C x := by
    rw [loc, mass_eq_sum (A := S) fun v k => by simp [C, k], ← card, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun p i => (le_div_iff₀ g).2 ?_
    have := Finset.single_le_sum (fun γ _ => sub_nonneg.2 (pair_le_J (p, γ) x m')) (Finset.mem_univ γ)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul] at this
    simp only [C, i, ite_true]
    linarith [k p i]
  have s := pow_le_pow_left₀ (GaussianFoundations.Flag.norm_nonneg _) ((norm_av_le h).trans (mass_le_card (A := S) (b := ‖m'‖)
    (fun v k => by simp [C, k]) fun v => by simp only [C]; split_ifs <;> simp [GaussianFoundations.Flag.norm_nonneg])) 2
  have u := dist_average_sq_le h (height_dil_ne_top hm N0.le)
  rw [deg_dil _ _ N0.le, GaussianFoundations.Flag.norm_smul _ N0.le, deg] at u
  have v := (abs_le.1 (abs_pair_sub_left ((N : ℝ) • m') (av C) y')).1
  simp only [GaussianFoundations.Flag.pair_comm _ y'] at v
  have w := deg_le h hy
  rw [GaussianFoundations.Flag.pair_smul_right _ _ N0.le] at v
  rw [deg] at w
  rw [card] at s
  rw [div_le_iff₀ δ0] at a
  rw [div_lt_iff₀ (by positivity)] at b
  have x := pow_le_pow_left₀ (by positivity) (show N * δ ≤ ‖y'‖ * dist ((N : ℝ) • m') (av C) by
    linarith [low y' (2 * δ) fun p i => not_lt.1 (sub i)]) 2
  have := mul_le_mul_of_nonneg_left (show dist ((N : ℝ) • m') (av C) ^ 2 ≤ 2 * N * (height m').toReal by
    linarith [mul_le_mul_of_nonneg_left (low m' 0 fun p _ => by simpa using pair_le_J (p, γ) m' m') N0.le,
      congrArg ((N : ℝ) ^ 2 * ·) (GaussianFoundations.Flag.pair_self m')]) (sq_nonneg (‖y'‖))
  linarith [mul_lt_mul_of_pos_left b N0]

theorem trade (h : IsMarking Split C) {n p : ℕ} (k : ¬n.Prime) (ne : p ≠ n) {a : GaussianFoundations.Flag L} {t δ : ℝ} (t0 : 0 ≤ t) (δ0 : 0 ≤ δ)
    (e : ∀ γ, C (n, γ) = ((t + δ : ℝ) • a)) (z : ∀ γ, C (p, γ) = 0) {D} (d : D = put (put C n ((t : ℝ) • a)) p ((δ : ℝ) • a)) :
    GaussianFoundations.Flag.mean (av D) = GaussianFoundations.Flag.mean (av C) ∧ ‖av C‖ ^ 2 ≤ ‖av D‖ ^ 2 ∧
      ((∀ γ, J (p, γ) (av C) ((δ : ℝ) • a) ≤ GaussianFoundations.Flag.pair (av C) ((δ : ℝ) • a) + δ ^ 2) →
        ‖av D‖ ^ 2 ≤ ‖av C‖ ^ 2 + (2 + 4 * ‖a‖ ^ 2) * δ ^ 2) := by
  have h' := isMarking_put_of_isMarking h n ((t : ℝ) • a)
  have m : IsMarking Split D := d ▸ isMarking_put_of_isMarking h' p _
  have z' (γ) : put C n ((t : ℝ) • a) (p, γ) = 0 := (ite_eq_right ne).trans (z γ)
  have g : (0 : ℝ) < Nat.card G := Nat.cast_pos.2 Nat.card_pos
  have l (y) : loc D y - loc C y = (∑ γ, J (p, γ) y ((δ : ℝ) • a)) / Nat.card G - GaussianFoundations.Flag.pair y ((δ : ℝ) • a) := by
    simp only [d, loc_put_eq_add_sum h', loc_anchor h k e, z', J_zero, sub_zero, GaussianFoundations.Flag.pair_smul_right _ _ t0, GaussianFoundations.Flag.pair_smul_right _ _ δ0,
      GaussianFoundations.Flag.pair_smul_right _ _ (add_nonneg t0 δ0)]
    ring
  have s : (mass fun v => dist (C v) (D v)) = 2 * δ * ‖a‖ := by
    rw [d, mass_put_eq_add_sum (fun v => dist (C v)) (h.supp_dist h'), mass_put_eq_add_sum (fun v => dist (C v)) (h.supp_dist h)]
    simp [z, z', e, dist_origin_left, GaussianFoundations.Flag.norm_smul _ δ0, dist_dil_self_all, t0, add_nonneg t0 δ0, abs_of_nonneg δ0]
    ring
  obtain ⟨lo, hi⟩ := norm_av_sq_sub_mem_Icc h m
  rw [l] at lo hi
  rw [s] at hi
  refine ⟨?_, ?_, fun le => ?_⟩
  · simpa [mean_av m, mean_av h, loc, sub_eq_zero, GaussianFoundations.Flag.pair_const_left] using l (GaussianFoundations.Flag.const 1)
  · linarith [(le_div_iff₀' g).2 (show Nat.card G * GaussianFoundations.Flag.pair (av C) ((δ : ℝ) • a) ≤ ∑ γ, J (p, γ) (av C) ((δ : ℝ) • a) by
      simpa using Finset.sum_le_sum (s := .univ) fun γ _ => pair_le_J (p, γ) (av C) ((δ : ℝ) • a))]
  · linarith [(div_le_iff₀' g).2 (show ∑ γ, J (p, γ) (av C) ((δ : ℝ) • a) ≤ Nat.card G * (GaussianFoundations.Flag.pair (av C) ((δ : ℝ) • a) + δ ^ 2) by
      simpa [mul_add] using Finset.sum_le_sum (s := .univ) fun γ _ => le γ)]

variable [Averages G Split L'] [Averages G Split M] {b : GaussianFoundations.Flag L → GaussianFoundations.Flag L' → GaussianFoundations.Flag M} {C' : ℕ × G → GaussianFoundations.Flag L'} {y' : GaussianFoundations.Flag L'}

variable (Split b) in
structure IsSum : Prop where
  prime {p} : Split p → p.Prime
  dense : Dense {y : GaussianFoundations.Flag L | height y ≠ ∞}
  dense' : Dense {y : GaussianFoundations.Flag L' | height y ≠ ∞}
  zero : b 0 0 = 0
  map_dil (t : ℝ) (x : GaussianFoundations.Flag L) (x' : GaussianFoundations.Flag L') : b ((t : ℝ) • x) ((t : ℝ) • x') = ((t : ℝ) • b x x' : GaussianFoundations.Flag _)
  addLeftRightEq (x : GaussianFoundations.Flag L) (x' : GaussianFoundations.Flag L') : (b x 0 + b 0 x' : GaussianFoundations.Flag _) = b x x'
  pair_eq (x z : GaussianFoundations.Flag L) (x' z' : GaussianFoundations.Flag L') : GaussianFoundations.Flag.pair (b x x') (b z z') = GaussianFoundations.Flag.pair x z + GaussianFoundations.Flag.pair x' z' + GaussianFoundations.Flag.mean x * GaussianFoundations.Flag.mean z' + GaussianFoundations.Flag.mean x' * GaussianFoundations.Flag.mean z
  height_left (x : GaussianFoundations.Flag L) : height (b x 0) = height x
  height_right (x : GaussianFoundations.Flag L') : height (b 0 x) = height x
  left (v : ℕ × G) (x m : GaussianFoundations.Flag L) (m' : GaussianFoundations.Flag L') : J v (b x 0) (b m m') = J v x m + GaussianFoundations.Flag.mean x * GaussianFoundations.Flag.mean m'
  right (v : ℕ × G) (x m' : GaussianFoundations.Flag L') (m : GaussianFoundations.Flag L) : J v (b 0 x) (b m m') = J v x m' + GaussianFoundations.Flag.mean x * GaussianFoundations.Flag.mean m
  base {S} {C : ℕ × G → GaussianFoundations.Flag L} {C' : ℕ × G → GaussianFoundations.Flag L'} : MarkedAt Split Nat.Prime S C → MarkedAt Split Nat.Prime S C' →
    av (fun v => b (C v) (C' v)) = b (av C) (av C')

namespace IsSum
variable (s : IsSum Split b)
include s

theorem size_le (h : IsMarking Split C) (h' : IsMarking Split C') :
    ‖av fun v => b (C v) (C' v)‖ ^ 2 ≤ ‖b (av C) (av C')‖ ^ 2 := by
  obtain ⟨T, z⟩ := (h.map₂ h' Prod.mk).supp
  replace z (v : ℕ × G) (_ : ¬v.1.Prime) (k : v.1 ∉ T) := Prod.mk_eq_zero.1 (z v k)
  induction T using Finset.induction_on generalizing C C' with
  | empty =>
    obtain ⟨S, k⟩ := (h.map₂ h' Prod.mk).supp
    simp only [Prod.mk_eq_zero] at k
    rw [s.base (S := S.filter Nat.Prime) ⟨by simp, by grind, h.unsplit⟩ ⟨by simp, by grind, h'.unsplit⟩]
  | insert n T _ ih =>
    by_cases k : n.Prime
    · exact ih h h' (by grind)
    inhabit G
    obtain ⟨a, e⟩ : ∃ a, ∀ γ, C (n, γ) = a := ⟨_, fun γ => h.unsplit n γ default (mt s.prime k)⟩
    obtain ⟨a', e'⟩ : ∃ a, ∀ γ, C' (n, γ) = a := ⟨_, fun γ => h'.unsplit n γ default (mt s.prime k)⟩
    let c := 4 + 4 * ‖(a : GaussianFoundations.Flag _)‖ ^ 2 + 4 * ‖a'‖ ^ 2
    suffices ∀ δ > 0, ∀ j : ℕ, (∀ γ, C (n, γ) = ((j * δ : ℝ) • a : GaussianFoundations.Flag _)) → (∀ γ, C' (n, γ) = ((j * δ : ℝ) • a')) →
        ‖av fun v => b (C v) (C' v)‖ ^ 2 - ‖b (av C) (av C')‖ ^ 2 ≤ j * δ * (c * δ) from
      sub_nonpos.1 <| ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat c) <| (eventually_gt_atTop 0).mono fun j p => by
        simpa [p, p.ne', e, e', div_eq_mul_inv] using this (j : ℝ)⁻¹ (by positivity) j
    clear e e'
    intro δ δ0 j
    induction j generalizing C C' with
    | zero => exact fun e e' => by simpa using ih h h' fun ⟨p, γ⟩ u w => by by_cases x : p = n <;> [simp [x, e, e']; grind]
    | succ j jh =>
      simp only [Nat.cast_succ, add_mul, one_mul]
      intro e e'
      obtain ⟨S, zS⟩ := (h.map₂ h' Prod.mk).supp
      obtain ⟨p, pp, out, le, le'⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually <|
        (Nat.cofinite_eq_atTop ▸ S.eventually_cofinite_notMem).and <|
        (eventually_all.2 fun γ => (tendsto_J s.dense γ (av C) ((δ : ℝ) • a : GaussianFoundations.Flag _)).eventually_le_const (lt_add_of_pos_right _ (pow_pos δ0 2))).and
        (eventually_all.2 fun γ => (tendsto_J s.dense' γ (av C') ((δ : ℝ) • a')).eventually_le_const (lt_add_of_pos_right _ (pow_pos δ0 2)))).exists
      have zp (γ) := Prod.mk_eq_zero.1 (zS (p, γ) out)
      have ne : p ≠ n := by grind
      have t0 : 0 ≤ j * δ := by positivity
      obtain ⟨u, -, w⟩ := trade h k ne t0 δ0.le e (fun γ => (zp γ).1) rfl
      obtain ⟨u', -, w'⟩ := trade h' k ne t0 δ0.le e' (fun γ => (zp γ).2) rfl
      have x := jh (isMarking_put_of_isMarking (isMarking_put_of_isMarking h n ((j * δ : ℝ) • a : GaussianFoundations.Flag _)) p ((δ : ℝ) • a : GaussianFoundations.Flag _))
        (isMarking_put_of_isMarking (isMarking_put_of_isMarking h' n ((j * δ : ℝ) • a')) p ((δ : ℝ) • a')) (by grind [put]) (by simp [put, ne.symm])
        (by simp [put, ne.symm])
      have x := (sub_le_sub_right (trade (a := b a a') (h.map₂ h' b s.zero) k ne t0 δ0.le (by simp only [e, e', s.map_dil, implies_true])
        (by simp only [zp, s.zero, implies_true]) (funext fun v => by simp only [put, apply_ite₂ b, s.map_dil])).2.1 _).trans x
      simp only [← GaussianFoundations.Flag.pair_self (b _ _), s.pair_eq, u, u'] at x ⊢
      simp only [GaussianFoundations.Flag.pair_self, c] at x ⊢
      linarith [w le, w' le']

theorem height_ne (f : height y ≠ ∞) (f' : height y' ≠ ∞) : height (b y y') ≠ ∞ :=
  s.addLeftRightEq y y' ▸ height_add_le₂_ne_top (s.height_left y ▸ f) (s.height_right y' ▸ f')

theorem le_deg (h : IsMarking Split C) (h' : IsMarking Split C') (f : height y ≠ ∞) (f' : height y' ≠ ∞) :
    deg C y + deg C' y' + GaussianFoundations.Flag.mean y * GaussianFoundations.Flag.mean (av C') + GaussianFoundations.Flag.mean y' * GaussianFoundations.Flag.mean (av C) ≤ deg (fun v => b (C v) (C' v)) (b y y') := by
  refine le_of_eq_of_le ?_ (s.addLeftRightEq y y' ▸ deg_flag_add (h.map₂ h' b s.zero) (s.height_left y ▸ f) (s.height_right y' ▸ f'))
  simp only [deg, loc, s.left, s.right, s.height_left, s.height_right, mean_av h, mean_av h',
    mass_add (h.supp_J y) (h'.map fun m => GaussianFoundations.Flag.mean y * GaussianFoundations.Flag.mean m).toSupp, mass_add (h'.supp_J y') (h.map fun m => GaussianFoundations.Flag.mean y' * GaussianFoundations.Flag.mean m).toSupp,
    mass_const_mul]
  ring

theorem av_apply_apply (h : IsMarking Split C) (h' : IsMarking Split C') : av (fun v => b (C v) (C' v)) = b (av C) (av C') := by
  have a := s.le_deg h h' (heightAverageNeTop h) (heightAverageNeTop h')
  have e := s.pair_eq (av C) (av C) (av C') (av C')
  simp only [deg_average h, deg_average h', GaussianFoundations.Flag.pair_self] at a e
  refine (dist_eq_zero.1 ((sq_nonpos_iff _).1 ((dist_average_sq_le (h.map₂ h' b s.zero) (s.height_ne (heightAverageNeTop h) (heightAverageNeTop h'))).trans ?_))).symm
  linarith [s.size_le h h']

end IsSum
end FiniteCoverTheory.DivisibilityMarkings.Av.Build
