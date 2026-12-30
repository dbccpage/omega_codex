import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.CycleMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.CycleRow
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.NearlyConstantRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.Level

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology GenericFibreTheory.Rational Tests.Filtration Robustness.Ranks
open Grand.Limit (Divisors IsConvex)
open scoped Grand.GradedComplexes
open Product (piece partDeg partDeg_eq coe_partDeg back piece_deg piece_set)

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d d' n : ℕ} {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (convex P).Convex} {H' : (convex P').Convex} {Y : X'.Over} {W : WideMod Y H' R} {m η ε : ℝ}
  {J : Finset ι} {θ : ι → ℚ} {i : ι} {L : Scale f H H' n} {z : Windows (Fintype.card ι * (d' + 1))}

local notation "𝐟" => Tests.Cox.form (X'.self.all.cox H')

theorem form_le {a b : Deg H'} (pos : 0 ≤ a.1) (le : a.1 ≤ b) : 𝐟 (b - a) * 𝐟 a = 𝐟 b :=
  ((X'.self.all.cox H').form_add (g := b - a) (g' := a) (sub_nonneg.2 le) pos).symm.trans (congrArg _ (sub_add_cancel ..))

theorem value_form {a : Deg H'} (pos : 0 ≤ a.1) : X'.self.all.value (𝐟 a).x = 1 := (congrArg _ (form_x pos)).trans (value_of (X'.self.all.one pos))

@[reassoc] theorem Piece.act_one {Z : Shifts Y.C (ι → ℚ)} (p : Piece H' Z) {y : Form (X'.self.all.deg H')} {a b} (one : X'.self.all.value y.x = 1) (e : b - a = y.g) :
    (p.mod W).act a b y.x ≫ p.incl W b = p.incl W a ≫ by' W _ _ 1 := by
  have mem : y.x ∈ X'.self.all.deg H' (b - a) := e ▸ y.mem
  rw [← p.ring.map_one, ← one, ← p.act_incl W (value_mem mem), of_value mem]

theorem slope_tip_eq_ite (k : f.lines.Fits H H') (e e') : f.slope (k.tip e) e' = if e' = e then 1 else 0 := (congrFun (f.lines.slope_pole e) e').trans (Pi.single_apply ..)

theorem slope_endsOn (k : f.lines.Fits H H') (J e) : f.slope (k.endsOn J) e = if e.1 ∈ J then 1 else 0 := by
  rw [Lines.Fits.endsOn, ← sum_product', Submodule.coe_sum, map_sum, Finset.sum_apply]; simp [slope_tip_eq_ite, -Fintype.univ_bool]

theorem partDeg_tip_eq_ite (k : f.lines.Fits H H') (J e) : partDeg k J (k.tip e) = if e.1 ∈ J then k.tip e else 0 := by
  rw [partDeg_eq, ← sum_product']; simp [slope_tip_eq_ite, -Fintype.univ_bool]

theorem partDeg_endsOn (k : f.lines.Fits H H') (J) : partDeg k J (k.endsOn J) = k.endsOn J := by simp +contextual only [Lines.Fits.endsOn, map_sum, partDeg_tip_eq_ite, ite_true]

namespace Scale
variable {τ : (L.stage R).Cx → ℝ} {σ : (L.stage R).Mod → ℝ} {A ℓ : ℝ} {x x' : ℚ}

variable (L J x) in
abbrev endEquationSquare : Form (X'.self.all.deg H') := 𝐟 ((x : ℝ) • L.fits.endsOn J) * 𝐟 ((x : ℝ) • L.fits.endsOn J)

theorem dom_part (s : Finset (ι × Bool)) {p : ℝ} (l : |p| ≤ 4 ^ n / 3) : Dom (X'.self.all.rich H') ((3⁻¹ : ℝ) • L.pol) (p • ∑ e ∈ s, L.fits.tip e) := by
  have nef (s : Finset _) : ∑ e ∈ s, L.fits.tip e ∈ (X'.self.all.rich H').nef := sum_mem fun e _ => f.lines.convex_pole e
  refine (Dom.of_abs (nef s) l).mono ?_
  convert (X'.self.all.rich H').nef.smul_mem (inv_pos.2 (three_pos (α := ℝ))).le (add_mem L.nef (PointedCone.smul_mem _ (pow_pos (four_pos (α := ℝ)) n).le (nef sᶜ))) using 1
  rw [Lines.Fits.ends, ← sum_compl_add_sum s]; module

theorem level_piece {T s c} (pos : 0 ≤ x) (ε0 : 0 ≤ ε) (l : IsLevel W ((x : ℝ) • L.fits.endsOn J) (partDeg L.fits J c + back L.fits θ) ε) :
    letI C := (piece Y L.fits T J θ s).mod W; letI e := 𝐟 ((x : ℝ) • L.fits.endsOn J); letI y := e * e
    rank (C.act c (c + y.g) y.x) + rank (C.act (c - y.g) (c - e.g) e.x) ≤ 2 * rank (C.act (c - y.g - e.g) (c + y.g) (y * y * e).x) + ε := by
  have g0 : 0 ≤ ((x : ℝ) • L.fits.endsOn J).1 := smul_nonneg (Rat.cast_nonneg.2 pos) (endsOn_nonneg L.fits J)
  have part : partDeg L.fits J ((x : ℝ) • L.fits.endsOn J) = (x : ℝ) • L.fits.endsOn J := by rw [map_smul, partDeg_endsOn]
  have cell (j : ℕ) : (piece Y L.fits T J θ s).set (c - j • (x : ℝ) • L.fits.endsOn J) = (piece Y L.fits T J θ s).set c :=
    Set.iInter₂_congr fun i m => by simp [slope_endsOn, mem_compl.1 m, -nsmul_eq_mul]
  generalize (x : ℝ) • L.fits.endsOn J = g at l g0 part cell ⊢
  have key (j : ℕ) {a b} {y : Form (X'.self.all.deg H')} (w) (one : X'.self.all.value y.x = 1) (u : a = c - j • g) (v : b = a + w) (deg : w = y.g) (fix : partDeg L.fits J w = w) :
      rank (((piece Y L.fits T J θ s).mod W).act a b y.x) =
        ‖weights (f.steps Y) (((piece Y L.fits T J θ s).set c).indicator 1)‖ * onward W w (partDeg L.fits J c + back L.fits θ - j • g) := by
    rw [← rank_comp_mono _ (Piece.incl ..), Piece.act_one _ one (by rw [v, add_sub_cancel_left, deg]), ← rank_epi_comp (Piece.proj ..), Piece.proj_incl_assoc, rank_indicator, v, u, cell]
    exact congrArg₂ (fun a b => _ * rank (by' W a b 1)) (by rw [piece_deg, map_sub, map_nsmul, part]; abel) (by rw [piece_deg, map_add, map_sub, map_nsmul, part, fix]; abel)
  have one := value_form (X' := X') g0; have deg : (𝐟 g).g = g := rfl
  rw [key 0 (g + g), key 2 g, key 3 (5 • g)]
  · have less : onward W (g + g) (partDeg L.fits J c + back L.fits θ) ≤ onward W g _ := rank_by_le W le_rfl (le_add_of_nonneg_right g0) (add_le_add le_rfl (le_add_of_nonneg_right g0))
    grw [zero_smul, sub_zero, less, ← mul_add, show _ + _ ≤ _ from l, mul_add, mul_left_comm, mul_le_of_le_one_left ε0 (GaussianFoundations.Laurent.rank_le_one _)]
  all_goals first | rfl | module | (simp only [Grand.GradedComplexes.mul_g, Grand.GradedComplexes.mul_x, map_mul, one, mul_one, deg, map_add, map_nsmul, part] <;> module)

set_option maxHeartbeats 2000000 in
theorem IsPlain.turn (h : L.IsPlain z W m η) (w : IsTestValue (L.stage R) z.N 1 τ σ) {K c : ℕ} {t r : ℚ} {a b δ : ℝ} (blind : BlindSmallOnKilledModules z.N (L.stage R) A ℓ σ (L.endEquationSquare (insert i J) r))
    (leak : 0 ≤ ℓ ∧ ℓ * m ≤ η) (A0 : 0 ≤ A) (le : z.N ≤ K) (top : K + d' + 1 < z.M) (new : i ∉ J) (small : ∀ i, (θ i : ℝ) ∈ Set.Icc 0 (4 ^ n / 2)) (zero : θ i = 0) (pos : 0 < t)
    (short : (0 : ℝ) ≤ x' ∧ (x' : ℝ) ≤ r ∧ (3 * t : ℝ) ≤ r ∧ (9 * r : ℝ) ≤ 4 ^ n) (even : Even c) (period : c * t = (z.period n : ℕ)) (error : c * η + c ^ 2 * η + 2 ^ c * η ≤ ε)
    (little : c * δ ≤ ε) (level : ∀ j ∈ Icc 1 (z.M : ℕ), IsLevel W ((r : ℝ) • L.fits.endsOn (insert i J)) (partDeg L.fits (insert i J) (j • L.pol) + back L.fits θ) ε)
    (left : ∀ x, Has K (L.stage R) σ (lasting (L.endEquationSquare J x') ((piece Y L.fits (z.period n) J θ x).mod W)) a δ)
    (right : ∀ x, Has K (L.stage R) σ (lasting (L.endEquationSquare J x') ((piece Y L.fits (z.period n) J (Function.update θ i t) x).mod W)) b δ) (x) :
    Has K (L.stage R) σ (lasting (L.endEquationSquare (insert i J) r) ((piece Y L.fits (z.period n) (insert i J) θ x).mod W)) (c * (a - b)) (plateauCostConstant d' z.N A * ε) := by
  have : NeZero c := ⟨by rintro rfl; simpa using period.symm⟩
  obtain ⟨y, y0, turn⟩ := exists_turns c t
  rw [period] at turn
  let F j := piece Y L.fits (z.period n) J θ (Function.update x i (y j))
  let G j := piece Y L.fits (z.period n) J (Function.update θ i t) (Function.update x i (y j))
  let C := piece Y L.fits (z.period n) (insert i J) θ x
  have sets (t y : ℚ) (D : Deg H') : (piece Y L.fits (z.period n) J (Function.update θ i t) (Function.update x i y)).set D =
      periodicSlab (z.period n) i (-f.slope D (i, false) + y + t) (f.slope D (i, true) + y) ∩ C.set D := by
    rw [piece_set, cellOn, ← insert_compl_insert new, set_biInter_insert]
    exact congrArg₂ _ (congrArg₂ _ (by simp; ring) (by simp; ring)) (Set.iInter₂_congr fun j m => by simp [show j ≠ i by rintro rfl; simp at m])
  have first D j : (F j).deg D = partDeg L.fits J D + back L.fits θ ∧ (F j).set D = periodicSlab (z.period n) i (-f.slope D (i, false) + y j) (f.slope D (i, true) + y j) ∩ C.set D :=
    ⟨rfl, by have := sets (θ i) (y j) D; rwa [Function.update_eq_self, zero, Rat.cast_zero, add_zero] at this⟩
  have second D j : (G j).deg D = partDeg L.fits J D + back L.fits θ - (t : ℝ) • L.fits.tip (i, true) ∧ _ := ⟨by
    simp only [G, piece_deg, back, Fintype.sum_eq_add_sum_compl i, Function.update_self, zero]
    rw [sum_congr rfl fun j m => by rw [Function.update_of_ne (by simpa using m)]]; module, sets t (y j) D⟩
  have third D : C.deg D = partDeg L.fits J D + back L.fits θ + (f.slope D (i, true) • L.fits.tip (i, true) - (-f.slope D (i, false)) • L.fits.tip (i, false)) := by
    rw [piece_deg, partDeg_eq, partDeg_eq, sum_insert new, Fintype.sum_bool]; module
  obtain ⟨α, β, incl, comm⟩ := exists_maps (Product.isCoord Y L.fits i) pos (by simpa using (turn · 1)) first second third (fun j a b le s m => by
    obtain rfl | l := f.breadth_le m i
    · simp only [map_zero, mul_zero, zero_mul]
    simp only [Lines.breadth_eq] at l
    refine (f.moving Y J).turn (f.moving Y (insert i J)) (PNat.pos _) m (fun w => .trans (congrArg (f.power Y) (funext fun j => ?_)) ((f.power Y).map_add_eq_mul ..))
      (by linarith only [l, le]) (by linarith only [le]) (by simp; linarith only) (by simp; linarith only)
    obtain rfl | n := eq_or_ne j i
    exacts [by simp [new], by simp [n]]) (fun _ _ => rfl) W
  have t0 : (0 : ℝ) < t := mod_cast pos
  have r0 : (0 : ℝ) < r := by linarith only [t0, short]
  have η0 := h.nonneg.2
  have bound : 0 ≤ c * η ∧ 0 ≤ c ^ 2 * η ∧ 0 ≤ 2 ^ c * η := by and_intros <;> positivity
  have tips e : 0 ≤ (L.fits.tip e).1 := le_sup_right
  have g0 : 0 ≤ ((r : ℝ) • L.fits.endsOn (insert i J)).1 := smul_nonneg r0.le (endsOn_nonneg L.fits _)
  have dvd := Dvd.intro_left _ (form_le (X' := X') (a := (x' : ℝ) • L.fits.endsOn J) (b := (r : ℝ) • L.fits.endsOn (insert i J)) (smul_nonneg short.1 (endsOn_nonneg L.fits J))
    (smul_le_smul' short.2.1 (endsOn_mono L.fits (subset_insert i J)) r0.le (endsOn_nonneg L.fits J)))
  have fair {θ} (s : ∀ i, ((θ : ι → ℚ) i : ℝ) ∈ Set.Icc 0 (4 ^ n / 2)) x : ∃ η, IsNearlyRegularModule (L.stage R) z.N ((piece Y L.fits (z.period n) J θ x).mod W) η :=
    ⟨_, h.mixedModule_nearlyRegular J x s _ fun j m => single_le_sum (f := fun j : ℕ => koszulHomologyLength₃ L.ample.axes ((piece Y L.fits (z.period n) J θ x).mod W) (j • L.pol)) (fun _ _ => koszulHomologyLength_nonneg₂) m⟩
  refine ZMod.card c ▸ w.turns blind A0 le (mul_dvd_mul dvd dvd) (.addRight (1 : ZMod c)) α β _ (Δ := {D : Deg H' | f.slope D (i, true) ≤ -f.slope D (i, false) + (z.period n : ℕ)})
    (fun {a b : Deg H'} _ m u v => ?_) comm (fun j o => ?_) (fun _ => ⟨fair small _, fair (small_update small ⟨t0.le, by linarith only [short, t0]⟩) _⟩)
    ⟨leak.1, fun j o => (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ m fun _ _ => (rank_of_mono (Piece.incl ..)).ge.trans ((rank_le_tgt _).trans (h.len_le (mem_rows' J small
      (dom_window (le_self_add.trans z.le) (mem_window o)))))) leak.1).trans (by grw [card_univ, ZMod.card, nsmul_eq_mul, mul_left_comm, leak.2]; linarith only [error, bound])⟩
    (by rwa [ZMod.card]) (fun _ => left _) fun _ => right _
  · obtain ⟨s, o, rfl⟩ := exists_of m
    obtain rfl | l := f.breadth_le o i
    · simpa using of_add (F := X'.self.all) (g := b - a) (zero_mem _) (zero_mem _)
    · simp only [Lines.breadth_eq, Set.mem_ofPred_eq] at l u v; exact (v (by linarith only [l, u])).elim
  replace level := level_piece (L := L) (T := z.period n) (s := x) (Rat.cast_nonneg.1 r0.le) (by linarith only [error, bound]) (level j (Icc_subset_Icc_right top.le o))
  obtain ⟨one, most⟩ : (1 : ℝ) ≤ j ∧ (j + 1 : ℝ) ≤ (z.M : ℕ) := mod_cast (mem_Icc.1 o).imp_right top.trans_le'
  have wide : 2 * 4 ^ n ≤ f.lines.breadth i (j • L.pol) ∧ f.lines.breadth i (j • L.pol) ≤ ((z.M : ℕ) - 1) * (3 * 4 ^ n) := by
    rw [map_nsmul, nsmul_eq_mul]; constructor <;> nlinarith only [one, most, L.breadth i]
  have dom : Dom (X'.self.all.rich H') (((z.M : ℕ) - 1 : ℝ) • L.pol) (j • L.pol) := Nat.cast_smul_eq_nsmul ℝ j L.pol ▸ .of_abs L.ample.nef (by rw [Nat.abs_cast]; linarith only [most])
  rw [Lines.breadth_eq] at wide
  dsimp only [stage]
  generalize j • L.pol = B at level wide dom ⊢
  have place (p u v : ℝ) (D : Deg H') (l : |p| ≤ 3 * r ∧ |u| ≤ 3 * r ∧ |v| ≤ 3 * r) (eq : D = B + p • L.fits.endsOn J + u • L.fits.tip (i, true) + v • L.fits.tip (i, false)) :
      IsTurn (z.period n) W (L.fits.tip (i, true)) (L.fits.tip (i, false)) (partDeg L.fits J B + back L.fits θ + p • L.fits.endsOn J) D (f.coord Y i) i t
        (-f.slope D (i, false)) (f.slope D (i, true)) η (L.rows z) y F G C ∧ f.slope D (i, true) = f.slope B (i, true) + u ∧ f.slope D (i, false) = f.slope B (i, false) + v := by
    have slopes : f.slope D (i, true) = f.slope B (i, true) + u ∧ f.slope D (i, false) = f.slope B (i, false) + v := by rw [eq]; simp [slope_endsOn, slope_tip_eq_ite, new]
    have part : (3 * r : ℝ) ≤ 4 ^ n / 3 := by linarith only [short]
    rw [show partDeg L.fits J B + back L.fits θ + p • L.fits.endsOn J = partDeg L.fits J D + back L.fits θ by
      simp only [eq, map_add, map_smul, partDeg_endsOn, partDeg_tip_eq_ite, new, ite_false]; module]
    refine ⟨⟨Product.isCoord Y L.fits i, h.line i, fun u v x y e => e ▸ mem_rows J small
      ((((dom.add (L.dom_part (J ×ˢ univ) (l.1.trans part))).add (L.dom_part {(i, true)} (l.2.1.trans part))).add (L.dom_part {(i, false)} (l.2.2.trans part))).congr (by module)
        (by rw [eq, sum_product, sum_singleton, sum_singleton]; rfl)) ?_, pos, even, period, ?_, y0, turn, first _, second _, third _,
      fun v w e => Set.mem_iInter₂.trans ((forall₂_congr fun j m => by simp only [periodicSlab, Set.mem_ofPred_eq, e j (by rintro rfl; simp at m)]).trans Set.mem_iInter₂.symm)⟩, slopes⟩
    · rw [z.cast_period] at x y
      exact (L.dom_tips {i} (fun _ b => bif b then v else -u) (by positivity) fun _ => Bool.forall_bool.2 ⟨(abs_neg _).trans_le x, y⟩).congr rfl
        (by rw [sum_singleton, Fintype.sum_bool]; simp only [cond]; module)
    simp only [abs_le] at l; rw [z.cast_period]; constructor <;> linarith! only [wide, slopes, l, short, t0]
  obtain ⟨e, eq, deg, value⟩ : ∃ e, 𝐟 ((r : ℝ) • L.fits.endsOn (insert i J)) = e ∧ e.g = (r : ℝ) • (L.fits.tip (i, true) + L.fits.tip (i, false) + L.fits.endsOn J) ∧
    X'.self.all.value e.x = 1 := ⟨_, rfl, congrArg ((r : ℝ) • ·) (endsOn_insert _ new), value_form g0⟩
  have same : 𝐟 e.g = e := eq ▸ rfl
  have e0 : 0 ≤ e.g.1 := eq ▸ g0
  rw [eq] at level ⊢
  have along (p : ℝ) D (l : |p| ≤ 3) (eq : D = B + p • e.g) := have l : |p * r| ≤ 3 * r := by grw [abs_mul, l, abs_of_pos r0]
    place _ _ _ D ⟨l, l, l⟩ (by rw [eq, deg]; module)
  obtain ⟨k, hi, lo⟩ := along (-1) (B - e.g) (by norm_num) (by module)
  refine ⟨⟨show f.slope (B - e.g).1 _ ≤ -f.slope (B - e.g).1 _ + _ by linarith only [k.ends, t0], show f.slope (B + (e.g + e.g)).1 _ ≤ -f.slope (B + (e.g + e.g)).1 _ + _ by
    linarith only [(along 2 (B + (e.g + e.g)) (by norm_num) (by module)).1.ends, t0]⟩, fun g rel => ?_, fun q rel => ?_, fun g q rel comm => ?_, level⟩
  · have k := (place (2 * x') 0 0 (B + ((x' : ℝ) • L.fits.endsOn J + (x' : ℝ) • L.fits.endsOn J)) (by simp only [abs_le]; and_intros <;> linarith only [short]) (by module)).1
    refine (sum_le_card_nsmul _ _ η fun j _ => k.ker g (fun j => ?_) j).trans ?_
    · rw [← (incl ..).1, ← (incl ..).2]; exact (reassoc_of% rel j) _
    rw [card_univ, ZMod.card, nsmul_eq_mul]; linarith only [error, bound]
  · rw [← C.incl_proj_assoc W q, C.act_one_assoc value (sub_sub_cancel ..)]
    refine (rank_comp_le_right ..).trans (((along (-2) (B - (e.g + e.g)) (by norm_num) (by module)).1.coker ?_ ⟨tips _, tips _⟩ q rel).trans (by linarith only [error, bound]))
    have fix : partDeg L.fits (insert i J) e.g = e.g := by rw [deg, ← endsOn_insert _ new, map_smul, partDeg_endsOn]
    rw [show C.deg (B - (e.g + e.g)) = C.deg (B - (e * e).g - e.g) + (3 * t : ℝ) • (L.fits.tip (i, true) + L.fits.tip (i, false)) +
      ((r - 3 * t : ℝ) • (L.fits.tip (i, true) + L.fits.tip (i, false)) + (r : ℝ) • L.fits.endsOn J) by
        simp only [C, piece_deg, Grand.GradedComplexes.mul_g, map_sub, map_add, fix]; rw [deg]; module]
    exact le_add_of_nonneg_right (add_nonneg (smul_nonneg (sub_nonneg.2 short.2.2.1) (add_nonneg (tips _) (tips _))) (smul_nonneg r0.le (endsOn_nonneg L.fits J)))
  obtain ⟨s, -, low, high⟩ := k.exists_steps
  obtain ⟨u, whole⟩ : ∃ u : ℝ, u = (s + 3) * t - (f.slope (B - e.g).1 (i, true) + f.slope (B - e.g).1 (i, false)) := ⟨_, rfl⟩
  obtain ⟨v, step⟩ : ∃ v, v = u • L.fits.tip (i, true) + (t : ℝ) • L.fits.tip (i, false) := ⟨_, rfl⟩
  obtain ⟨k', hi', lo'⟩ := place (-1 * r) (u - r) (t - r) (B - e.g + v) (by simp only [abs_le]; and_intros <;> linarith only [short, t0, whole, low, high]) (by rw [step, deg]; module)
  have v0 : 0 ≤ v.1 := step ▸ add_nonneg (smul_nonneg (by linarith only [whole, high, t0]) (tips _)) (smul_nonneg t0.le (tips _))
  have fac := congrArg Form.x ((form_le (X' := X') (b := e.g) v0 (by
    rw [step, deg, smul_add, smul_add]
    exact le_add_of_le_of_nonneg (add_le_add (smul_le_smul_of_nonneg_right (by linarith only [whole, low, short, t0]) (tips _))
      (smul_le_smul_of_nonneg_right (by linarith only [short, t0]) (tips _))) (smul_nonneg r0.le (endsOn_nonneg L.fits J)))).trans same)
  refine le_of_eq_of_le (congrArg rank (sum_congr rfl fun j _ => _ ≫= ?_)) ((k'.middle (k := s + 3) (by rw [Nat.cast_add, Nat.cast_ofNat]; linarith only [hi, lo, hi', lo', whole])
    (by constructor <;> linarith only [hi, lo, hi', lo', whole, high]) k.third (fun j => ⟨(k.first j).1, (k.first j).2.le.trans Set.inter_subset_left⟩) (incl · _)
    (fun j => (F j).act_one (value_form v0) (add_sub_cancel_left ..)) g (fun j => ((F j).mod W).act _ B (𝐟 (e.g - v)).x ≫ q j) ?_
    fun j => by rw [← GrMod.Hom.comm_assoc, ← GrMod.Hom.comm_assoc]; exact _ ≫= comm j).trans error)
  · rw [GrMod.act_comp_assoc _ (by rw [add_sub_cancel_left]; exact (𝐟 v).mem), ← fac]; rfl
  refine .trans ?_ ((rel =≫ C.incl W _).trans zero_comp)
  rw [Preadditive.sum_comp]
  exact sum_congr rfl fun j _ => ((Category.assoc ..).trans (_ ≫= (Piece.sends (k.coord.markAt _ (by rw [k.third, (k.first j).1]; module))
    ((k.first j).2.le.trans Set.inter_subset_right)).incl W)).symm

theorem exists_scale (z : Windows (Fintype.card ι * (d' + 1))) {β : ℝ} (p : 0 < ε) (β0 : 0 < β) : ∃ δ > 0, ∀ {P P' R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Ring R]
    [Algebra ℚ R] [BigLength R] {d n} {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H H'} {Y : X'.Over} {L : Scale f H H' n} {W : WideMod Y H' R} {m η},
    L.IsPlain z W m η → η ≤ δ * m → ∀ J (θ : Bool → ι → ℚ), (∀ b i, (θ b i : ℝ) ∈ Set.Icc 0 (4 ^ n / 2)) → ∃ x : ℚ, (x : ℝ) ∈ Set.Icc (δ * 4 ^ n) (β * 4 ^ n) ∧
      ∀ b, ∀ j ∈ Icc 1 (z.M : ℕ), IsLevel W ((x : ℝ) • L.fits.endsOn J) (partDeg L.fits J (j • L.pol) + back L.fits (θ b)) (ε * m) := by
  obtain ⟨γ, γ0, small⟩ := exists_pos_mul_lt p (2 * (2 * #((univ : Finset Bool) ×ˢ Icc 1 (z.M : ℕ)) + 3 * Fintype.card ι))
  obtain ⟨q, q0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const γ0)).exists
  obtain ⟨y, y0, lt⟩ := exists_pos_rat_lt (show 0 < min β (6 * (q + 1))⁻¹ / 5 ^ q by positivity)
  refine ⟨min y (γ / (2 * q)), by positivity, fun {P P' R} _ _ _ _ _ _ {d n X X' f H H' Y L W m η} h little J θ box => ?_⟩
  have m0 := h.nonneg.1
  obtain ⟨x, mem, level⟩ := h.exists_level (univ ×ˢ Icc 1 (z.M : ℕ)) (a := fun j => partDeg L.fits J (j.2 • L.pol) + back L.fits (θ j.1)) (x₀ := y * 4 ^ n)
    (fun j o g k => mem_rows J (box _) (Nat.cast_smul_eq_nsmul ℝ j.2 L.pol ▸ .of_abs L.ample.nef (by simpa using (mem_Icc.1 (mem_product.1 o).2).2))
      (k.of_le L.nef_wide (by linarith only [show (1 : ℝ) ≤ (z.M : ℕ) from mod_cast z.M.pos]))) J q0 (by positivity) (by push_cast; grw [lt, min_le_right]; exact le_of_eq (by field_simp))
  refine ⟨x, ⟨by grw [min_le_left, ← mem.1]; simp, by grw [mem.2]; push_cast; grw [lt, min_le_left]; exact le_of_eq (by field_simp)⟩,
    fun b j o => (level (b, j) (mem_product.2 ⟨mem_univ _, o⟩)).trans (add_le_add le_rfl ?_)⟩
  grw [div_eq_mul_inv m, big, little, min_le_right, ← small]; exact le_of_eq (by field_simp; ring)

theorem blind_endEquationSquare {β : ℝ} (blind : BlindSmallOnKilledModules z.N (L.stage R) A ℓ σ (𝐟 ((β * 4 ^ n) • L.fits.ends))) (pos : (0 : ℝ) ≤ x) (le : x ≤ β / 9 * 4 ^ n) (J) :
    BlindSmallOnKilledModules z.N (L.stage R) A ℓ σ (L.endEquationSquare J x) := by
  have g0 := smul_nonneg pos (endsOn_nonneg L.fits J)
  rw [endEquationSquare, ← (X'.self.all.cox H').form_add (g := (x : ℝ) • L.fits.endsOn J) (g' := (x : ℝ) • L.fits.endsOn J) g0 g0, ← add_smul]
  exact blind.of_dvd (Dvd.intro_left _ (form_le (smul_nonneg (add_nonneg pos pos) (endsOn_nonneg L.fits J))
    (smul_le_smul' (by linarith only [le, pos]) (endsOn_univ L.fits ▸ endsOn_mono L.fits J.subset_univ) (by linarith only [le, pos]) (endsOn_nonneg L.fits J))))

theorem exists_lines (z : Windows (Fintype.card ι * (d' + 1))) (room : z.N + Fintype.card ι * (d' + 1) < z.M) {α β : ℝ} (A0 : 0 ≤ A) (β0 : β ∈ Set.Ioc 0 1) (J : Finset ι) (p : 0 < ε)
    (α0 : 0 < α) : ∃ δ > 0, ∀ {P P' R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Ring R] [Algebra ℚ R] [BigLength R] {d n} {X : Summit.Model P d} {X' : Summit.Model P' d'}
    {f : Product ι X X'} {H H'} {Y : X'.Over} {L : Scale f H H' n} {W : WideMod Y H' R} {m η ℓ τ σ ν}, L.IsPlain z W m η → IsTestValue (L.stage R) z.N 1 τ σ →
    BlindSmallOnKilledModules z.N (L.stage R) A ℓ σ ((X'.self.all.cox H').form ((β * 4 ^ n) • L.fits.ends)) → 0 ≤ ℓ ∧ ℓ * m ≤ η → AreSlopes (z.period n : ℕ) ν →
    ∀ η' ∈ Set.Icc η (δ * m), (∀ θ : ι → ℚ, (∀ i, (θ i : ℝ) ∈ Set.Icc 0 (4 ^ n / 2)) → ∀ s,
      Has (z.N + Fintype.card ι * (d' + 1)) (L.stage R) σ ((piece Y L.fits (z.period n) ∅ θ s).mod W) (ν ∅ θ) η') →
    ∀ θ : ι → ℚ, (∀ i, (θ i : ℝ) ∈ Set.Icc 0 (4 ^ n / 2)) → (∀ i ∈ J, θ i = 0) → ∀ x : ℚ, (x : ℝ) ∈ Set.Icc (α * 4 ^ n) (β / 9 * 4 ^ n) →
      (∀ j ∈ Icc 1 (z.M : ℕ), IsLevel W ((x : ℝ) • L.fits.endsOn J) (partDeg L.fits J (j • L.pol) + back L.fits θ) (ε * m)) → ∀ s,
      Has (z.N + #Jᶜ * (d' + 1)) (L.stage R) σ (lasting (L.endEquationSquare J x) ((piece Y L.fits (z.period n) J θ s).mod W)) (ν J θ) (plateauCostConstant d' z.N A * (ε * m)) := by
  have cost : 0 < plateauCostConstant d' z.N A := by have := weight_pos d'; rw [plateauCostConstant_def]; positivity
  induction J using Finset.induction generalizing ε α with
  | empty =>
    refine ⟨_, mul_pos cost p, fun {P P' R} _ _ _ _ _ _ {d n X X' f H H' Y L W m η ℓ τ σ ν} _ w _ _ _ _ l h θ box _ x _ _ s => ?_⟩
    rw [compl_empty, ← mul_assoc, show L.endEquationSquare ∅ x = 1 by
      rw [endEquationSquare, show L.fits.endsOn ∅ = 0 from rfl, smul_zero, show (X'.self.all.cox H').form 0 = 1 by simpa using (X'.self.all.cox H').form_smul (g := 0) le_rfl 0, one_mul]]
    replace h := h θ box s
    generalize (piece Y L.fits (z.period n) ∅ θ s).mod W = M at h
    have zero c : isoError ((toScalarImage 1 M).app c) ≤ 0 := by
      have := isoError_one M (add_zero c).symm
      rw [isoError_eq_sub] at this ⊢; rw [rank_of_epi, len_lasting]; linarith! only [this, rank_le_tgt (M.act c (c + 0) 1)]
    exact ⟨fun j o => by grw [(defect_le_add_of_isoError_le (η := 0) (toScalarImage 1 M) fun _ _ => zero _).2, mul_zero, add_zero]; exact (h.flaw j o).trans l.2,
      by grw [abs_sub_le _ (σ M), abs_sub_comm, w.near (toScalarImage 1 M) fun _ _ => zero _, h.value, l.2]; simp⟩
  | insert i J new ih =>
  obtain ⟨q, q0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).eventually_le_const α0)).exists
  obtain ⟨c, c0, eq⟩ : ∃ c > 0, c = 16 * z.M * q := ⟨_, by have := z.M.pos; positivity, rfl⟩
  have fine : 0 < ε / c / plateauCostConstant d' z.N A := by positivity
  obtain ⟨γ, γ0, scale⟩ := exists_scale z fine α0
  obtain ⟨δ, δ0, ih⟩ := ih fine γ0
  refine ⟨min (min δ γ) (ε / (c + c ^ 2 + 2 ^ c)), by positivity,
    fun {P P' R} _ _ _ _ _ _ {d n X X' f H H' Y L W m η ℓ τ σ ν} h w blind leak slopes η' l base θ small zero x mem level s => ?_⟩
  have m0 := h.nonneg.1
  specialize ih h w blind leak slopes η' ⟨l.1, l.2.trans (by grw [min_le_left, min_le_left])⟩ base
  have count : z.N + #Jᶜ * (d' + 1) = z.N + #(insert i J)ᶜ * (d' + 1) + d' + 1 := by rw [← insert_compl_insert new, card_insert_of_notMem (by simp)]; ring
  rw [forall_mem_insert] at zero
  obtain ⟨t, e⟩ : ∃ t : ℚ, (t : ℝ) = 4 ^ n / q := ⟨4 ^ n / q, by simp⟩
  have t0 : (0 : ℝ) < t := e ▸ by positivity
  have short : (3 * t : ℝ) ≤ x ∧ (9 * x : ℝ) ≤ 4 ^ n := ⟨by grw [← mem.1, ← big, e]; exact le_of_eq (by ring), by grw [mem.2, β0.2]; exact le_of_eq (by ring)⟩
  have period : (c * t : ℝ) = (z.period n : ℕ) := by rw [z.cast_period, e, eq]; push_cast; field_simp
  have next := small_update (i := i) small ⟨t0.le, by linarith only [short, t0]⟩
  obtain ⟨x', ⟨low, high⟩, good⟩ := scale h (by grw [l.1, l.2, min_le_left, min_le_right]) J (cond · (Function.update θ i t) θ) (Bool.forall_bool.2 ⟨small, next⟩)
  have less {M v δ} (k : Has (z.N + #Jᶜ * (d' + 1)) (L.stage R) σ M v δ) : Has (z.N + #(insert i J)ᶜ * (d' + 1)) (L.stage R) σ M v δ :=
    ⟨fun j m => k.flaw j (Icc_subset_Icc_right (by omega) m), k.value⟩
  replace high := high.trans mem.1
  rw [show ν (insert i J) θ = c * (ν J θ - ν J (Function.update θ i t)) from mul_left_cancel₀ t0.ne' (by rw [← slopes J θ i t new zero.1, ← period]; ring)]
  exact h.turn w (blind_endEquationSquare blind (by linarith only [short, t0]) mem.2 _) leak A0 le_self_add (count ▸ room.trans_le' (by grw [card_le_univ Jᶜ])) new small zero.1 (Rat.cast_pos.1 t0)
    ⟨le_trans (by positivity) low, high, short⟩ (eq ▸ (Even.mul_right (by decide) _).mul_right _) (mod_cast period)
    (by grw [← add_mul, ← add_mul, l.1, l.2, min_le_right]; exact le_of_eq (by field_simp))
    (le_of_eq (a := c * (plateauCostConstant d' z.N A * (ε / c / plateauCostConstant d' z.N A * m))) (by field_simp)) level (less <| ih θ small zero.2 x' ⟨low, high.trans mem.2⟩ (good false) ·)
    (fun s => less (ih _ next (fun j m => (Function.update_of_ne (ne_of_mem_of_not_mem m new) ..).trans (zero.2 j m)) x' ⟨low, high.trans mem.2⟩ (good true) s)) s

end Scale
end FormsAsCovers.Summit.Far.Line
