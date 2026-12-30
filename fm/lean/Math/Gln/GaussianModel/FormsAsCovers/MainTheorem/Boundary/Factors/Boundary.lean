import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.UnitBands
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.ApproximatingUnits

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Joint
open Filter Main Fibres Layers
open _root_.FormsAsCovers.Summit.Boundary
open Real (exp exp_pos)
open Grand (Chain Exponent)
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {Z U R z : P → ℝ} {w : FactorWithLines C.pr C.total X}

namespace Five

theorem scales_walls (a : X.IsLow Z U) (b : X.IsLow Z R) (e : X.IsLow Z z) :
    ∀ᶠ S in scales X Z, ∃ x > (0 : ℝ), ∀ j : ℕ, (convex P).Dominates ((x * (j + 1) ^ 3) • S.B.1) (U ⊓ (R - j • z)⁺) := by
  obtain ⟨⟨_, p, a⟩, ⟨_, q, b⟩, _, r, e⟩ := And.intro a (And.intro b e)
  have m := add_mem (add_mem p q) r
  obtain ⟨B, cB, ⟨c, B0, le⟩, dom⟩ := Boundary.exists_walls m.1 m.2.1 (a.mono (le_add_of_le_of_nonneg (le_add_of_nonneg_right q.2.1) r.2.1))
    (b.mono (le_add_of_le_of_nonneg (le_add_of_nonneg_left p.2.1) r.2.1)) (e.mono (le_add_of_nonneg_left (add_nonneg p.2.1 q.2.1)))
  have low : X.IsLow Z B := .of_le ((X.lows Z).smul_mem (abs_nonneg c) m) cB ((abs_of_nonneg B0).trans_le (le.trans (smul_le_smul_of_nonneg_right (le_abs_self c) m.2.1)))
  filter_upwards [scales_base low] with S mem
  obtain ⟨x, x0, more⟩ := S.sub mem
  refine ⟨13 * x, by positivity, fun j => (dom j).mono ?_⟩
  convert (convex P).Convex.smul_mem (show (0 : ℝ) ≤ 13 * (j + 1) ^ 3 by positivity) more.2 using 1; module

theorem isLow_leg {c : P → Chain n} (h : ∀ φ, X.IsLow Z fun p => (c p).G φ) : (X.IsLow Z fun p => (c p).z) ∧ ∀ m, X.IsLow Z fun p => (c p).zp m :=
  have a (k) : X.IsLow Z fun p => (c p).anomaly k := h _
  ⟨Eq.subst (motive := X.IsLow Z) (funext fun _ => inv_mul_eq_div ..) ((a 2).neg.posPart.smul (Real.log 2)⁻¹), fun m => (a m).posPart⟩

theorem isLow_fibres [NeZero d] (h : IsSound w) (M) : X.IsLow (pencils w) (fibres w M) := by
  have a := isLow_leg h.unit
  have b := isLow_leg (X := X) (Z := pencils w) (c := fun p => (C.pr (w.σ p)).det.mirror) fun φ => by simpa only [Chain.mirror_G] using h.unit (Grand.Test.mirror φ)
  convert (a.1.add b.1).add (M.sum_induction _ (X.IsLow (pencils w)) (fun _ _ => .add) (.of_mem (zero_mem _)) fun m _ => (a.2 m).add (b.2 m)) using 1
  ext; simp only [fibres, Pi.add_apply, Finset.sum_apply]

variable (w) in
theorem le_fibres (M p) : letI c := (C.pr (w.σ p)).det; letI x := fibres w M p; c.z ≤ x ∧ c.mirror.z ≤ x ∧ ∀ m ∈ M, c.zp m ≤ x ∧ c.mirror.zp m ≤ x := by
  unfold fibres; generalize (C.pr (w.σ p)).det = c
  have pos (c : Chain (Graph.base G.n)) (m) : 0 ≤ c.zp m := le_max_right ..
  have each (m) (_ : m ∈ M) := add_nonneg (pos c m) (pos c.mirror m)
  have := Finset.sum_nonneg each; have := c.z_nonneg; have := c.mirror.z_nonneg
  refine ⟨by linarith, by linarith, fun m k => ?_⟩
  have := Finset.single_le_sum each k
  constructor <;> linarith [pos c m, pos c.mirror m]

variable (G) in
theorem exists_tilt : ∃ v, ∀ c : Chain (Graph.base G.n), |c.val v| = c.mirror.zp 2 + Real.log 2 * c.mirror.z := by
  have k (c : Chain (Graph.base G.n)) : c.zp 2 + Real.log 2 * c.z = |c.anomaly 2| := by
    rw [Chain.z, Chain.zp, mul_div_cancel₀ _ (by positivity), Nat.cast_ofNat, max_zero_add_max_neg_zero_eq_abs_self]
  simp only [k, Chain.anomaly, Chain.mirror_G]
  exact (FormsAsCovers.Blur.Periods.exists_val _).imp fun _ h c => congrArg abs (h c)

variable (C) in
def unit (φ : Exponent (Graph.base G.n)) (p : C.T.P) : ℝ := (C.pr p).det.val φ

variable (C) in
abbrev tilt : C.T.P → ℝ := unit C (exists_tilt G).choose

variable (w) in
def coords : List (P → ℝ) := w.l.map (fun x q => (x.1 q).2) ++ w.spare

variable (w) in
structure IsAxial : Prop where
  spare : w.spare ≠ []
  charted : ∀ υ ∈ coords w, X.InChart υ
  le : pencils w ≤ (C.fast + C.slow) ∘ w.σ + ((coords w).map abs).sum
  axis ⦃φ⦄ : C.total.InChart (unit C φ) →
    ∃ j : ℕ, X.IsAxis (C.fast ∘ w.σ) (unit C φ ∘ w.σ - (j : ℝ)⁻¹ • tilt C ∘ w.σ) ((coords w).map abs).sum ((C.fast + C.slow) ∘ w.σ)

variable (w) in
def HasPencils : Prop := ∃ M, ∀ s : ℚ, letI l := units w s (spare w s); ∃ E, X.IsLow (pencils w) E ∧ 0 ≤ E ∧ ∀ᶠ S in scales X (pencils w), S.B.1 ∈ X.lows (pencils w) →
  Approach {y ∈ S.base | ∃ A, S.IsSlow A (C.fast ∘ w.σ) ∧ ∃ x > (0 : ℝ), (convex P).Dominates (x • A) (y - ends l)⁺ ∧ ∀ υ ∈ l, (convex P).Dominates (x • A) υ⁺}
    (placeClassProfile w s) (fibres w M) E

set_option maxHeartbeats 800000 in
theorem isAxial [C.HasGrids] (chart : C.total.InChart (tilt C)) : (∀ a, IsAxial (C.oneFactorWithLines a)) ∧ ∀ a, IsAxial (C.wings a) := by
  have base (φ) : C.total.Negligible (C.fast + C.slow) |unit C φ| := by
    have := Total.negligible_unit (u := unit C φ) C.atlases.one ⟨(φ, 0), funext fun p => by simp [unit, Period.Over.val, Graph.Pair.val]⟩
    rwa [C.T.poles_eq_add] at this
  have slow := base (exists_tilt G).choose
  have le : C.slow ≤ (Real.log 2)⁻¹ • |tilt C| := fun p =>
    (le_inv_mul_iff₀ (by positivity)).2 ((le_add_of_nonneg_left (le_max_right ..)).trans_eq ((exists_tilt G).choose_spec (C.pr p).det).symm)
  have hom := C.atlases.above.over.hom 0
  have part (x : ℝ) : max x 0 ≤ |x| := max_le (le_abs_self x) (abs_nonneg x)
  have up {P : Type} [Divisors P] {d} {X : Summit.Model P d} {u} (h : X.InChart u) : X.line.InChart (u ∘ Prod.fst) := h.pull X.toLine
  refine ⟨fun a => ⟨List.cons_ne_nil _ _, ?_, fun q => ?_, fun φ h => ?_⟩, fun a => ⟨List.cons_ne_nil _ _, ?_, fun q => ?_, fun φ h => ?_⟩⟩
  · exact List.forall_mem_cons.2 ⟨up C.total.inChart_snd, List.forall_mem_singleton.2 Model.inChart_snd⟩
  · simp [pencils, coords, Fin.sum_univ_succ]; linarith only [part q.2, part q.1.2]
  · obtain ⟨j, k⟩ := ((Choices.HasGrids.one (C := C)).eventually_isAxis h.mem chart.mem (base φ) slow le).exists
    rw [show ((coords (C.oneFactorWithLines a)).map abs).sum = ((0 : C.T.P → ℝ) ∘ Prod.fst + |Prod.snd|) ∘ Prod.fst + |Prod.snd| by ext; simp [coords]]
    exact ⟨j, k.line.line⟩
  · exact List.forall_mem_cons.2 ⟨up (up (up C.square.inChart_snd)), List.forall_mem_cons.2 ⟨up C.square.line.line.inChart_snd,
      List.forall_mem_cons.2 ⟨up (up C.square.line.inChart_snd), List.forall_mem_singleton.2 Model.inChart_snd⟩⟩⟩
  · simp [pencils, coords, Fin.sum_univ_succ]; linarith only [part q.2, part q.1.2, part q.1.1.2, part q.1.1.1.2]
  obtain ⟨j, k⟩ := ((Choices.HasGrids.two (C := C)).eventually_isAxis (c := (Real.log 2)⁻¹) (h.pull hom).mem (chart.pull hom).mem ((base φ).pull hom) (slow.pull hom)
    fun _ => le _).exists
  rw [show ((coords (C.wings a)).map abs).sum =
    ((((0 : Twin C.T.under → ℝ) ∘ Prod.fst + |Prod.snd|) ∘ Prod.fst + |Prod.snd|) ∘ Prod.fst + |Prod.snd|) ∘ Prod.fst + |Prod.snd| by ext; simp [coords]; ring]
  exact ⟨j, k.line.line.line.line⟩

theorem exists_moved (s φ) : ∃ ψ, ∀ x : Graph.Pair G.n, (Exact.scale s x).det.val φ = x.det.val ψ :=
  have k (γ : GL (Fin (Graph.base G.n)) Grand.𝔸) : ∃ ψ, ∀ c : Chain _, (γ • c).val φ = c.val ψ := ⟨γ⁻¹ • φ, fun c => by rw [Chain.smul_val]⟩
  (k _).imp fun _ h x => h x.det

theorem scale_le {x : Graph.Pair G.n} {F K s : ℝ} {N m : ℕ} (large : 3 + exp s ≤ K)
    (h : x.det.z ≤ F ∧ x.det.mirror.z ≤ F ∧ ∀ j ∈ ({2, N, m} : Finset ℕ), x.det.zp j ≤ F ∧ x.det.mirror.zp j ≤ F) :
    letI c := (Exact.scale (-s) x).det; |x.det.val (exists_tilt G).choose| ≤ K * F ∧ c.z + c.mirror.z + (c.zp N + c.zp m) ≤ 2 * (K * F) := by
  have F0 := x.det.z_nonneg.trans h.1
  have first : (Exact.scale (-s) x).det.z = x.det.z := Chain.smul_z ..
  have prime (j) : (Exact.scale (-s) x).det.zp j = x.det.zp j := Chain.smul_fibreWeight ..
  have a := mul_le_mul_of_nonneg_right large F0; have b := mul_nonneg (exp_pos s).le F0
  rw [(exists_tilt G).choose_spec, first, prime, prime, Near.scale_mirror, neg_neg]
  exact ⟨by linarith only [a, b, h.2.1, F0, (h.2.2 2 (by simp)).2, mul_le_mul_of_nonneg_right (Real.log_le_self zero_le_two) x.det.mirror.z_nonneg],
    by linarith only [a, b, h.1, F0, (h.2.2 N (by simp)).1, (h.2.2 m (by simp)).1, mul_le_mul_of_nonneg_left h.2.1 (exp_pos s).le]⟩

variable {Y : Main.Scene G} {k N o : ℕ} [NeZero N] {ε η : ℝ} {A : Exact.TubeFamily N (Y.T.moved k) ε} {κ : Exact.TheoryConstantsCost} {S : Finset (GaussianFoundations.Ideles.Place (Grand.Fld G.n))}
  (K : Main.Classes Y A o η κ S)

theorem legs (p) (pos : 0 < K.V p) : Graph.IsFinite (Y.T.moved k p).det ∨ Infinity.Pole.IsQuaternion (Y.T.moved k p).det := by
  have same := K.outer.legs p pos
  generalize Y.T.moved k p = x at same ⊢
  obtain z | z := x.chain.z_nonneg.eq_or_lt'
  · exact .inl ⟨(Infinity.Pole.legs_det x).1.trans z, (Infinity.Pole.legs_det x).2.trans (same.1 z)⟩
  exact .inr (Infinity.Pole.isQuaternion_det G.bases.hi G.bases.two z (x.chain.mirror.z_nonneg.lt_of_ne' (mt same.2 z.ne'))).1

set_option quotPrecheck false in
local notation "𝐩" K:max => exists_pencils (n := Graph.base G.n) G.bases.two (Main.Classes.family K).dets (Main.Classes.bell K).smooth (Main.Classes.bell K).compact
  (Main.Classes.bell K).nonneg (Main.Classes.outer K).strict (legs K)

def exponents : Set (Exponent (Graph.base G.n)) := ((𝐩 K) o).choose_spec.2.2.choose

theorem countable_exponents : (exponents K).Countable := ((𝐩 K) o).choose_spec.2.2.choose_spec.1

set_option maxHeartbeats 800000 in
theorem hasPencils [NeZero d] (sound : IsSound w) (axial : IsAxial w)
    (charts : ∀ s : ℚ, ∀ φ ∈ exponents C.classes, C.total.InChart fun p => (Exact.scale (-s) (C.pr p)).det.val φ) : HasPencils w := by
  obtain ⟨base, pos, rest⟩ := ((𝐩 C.classes) C.o).choose_spec
  refine ⟨{2, C.N, C.tube_family.d}, fun s => ⟨_, sound.base s base (base.basic.convex C.classes.family.dets (zero_mem _)), fun p => pos _, ?_⟩⟩
  choose ψ move using exists_moved (G := G) (-s)
  have tilted : X.IsLow (pencils w) (tilt C ∘ w.σ) := sound.unit (exists_tilt G).choose.val
  have low (φ) (j : ℕ) : X.IsLow (pencils w) (unit C (ψ φ) ∘ w.σ - (j : ℝ)⁻¹ • tilt C ∘ w.σ) := (sound.unit (ψ φ).val).sub (tilted.smul _)
  obtain ⟨K, one, large, small⟩ := ((eventually_ge_atTop 1).and
    (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (3 + exp s)).and (eventually_ge_atTop (exp s)⁻¹)))).exists
  have eq : units w s (spare w s) = (coords w).map (exp s • ·) := by simp only [units, spare, coords, List.map_append, List.map_map, Function.comp_def]
  have sum : ((units w s (spare w s)).map abs).sum = exp s • ((coords w).map abs).sum := by
    rw [eq, List.smul_sum, List.map_map, List.map_map]; congr 2; ext; simp
  have T0 : 0 ≤ ((coords w).map abs).sum := List.sum_nonneg (List.forall_mem_map.2 fun _ _ => abs_nonneg _)
  have Z0 : 0 ≤ (C.fast + C.slow) ∘ w.σ := fun _ => add_nonneg (Chain.z_nonneg _) (Chain.z_nonneg _)
  have F0 (M) : 0 ≤ fibres w M := fun p => (Chain.z_nonneg _).trans (le_fibres w M p).1
  filter_upwards [(eventually_countable_ball (countable_exponents C.classes)).2 fun φ _ => eventually_countable_forall.2 fun j => scales_base (low φ j),
    scales_base (isLow_leg sound.unit).1, (List.finite_toSet _).eventually_all.2 fun υ m => scales_base (sound.line s υ m)] with S my mf ml ⟨_, _, c, c0, cover⟩
  rw [← one_smul ℝ (placeClassProfile w s)]
  refine Approach.near (j := K) (rest.choose_spec.2 S (Exact.place C.k (-s) ∘ w.σ) (f := C.fast ∘ w.σ) (v := tilt C ∘ w.σ) (W := (K : ℝ) • fibres w {2, C.N, C.tube_family.d})
    (l := units w s (spare w s)) (fun φ m => ?_) (cover.covers.trans (.of_le (c := c) (add_nonneg Z0 T0) (zero_mem _) ?_)) mf (fun υ m => ⟨?_, ml υ m⟩) T0 one ?_ ?_
    fun q => scale_le large (le_fibres w _ q)) one_pos (F0 _) (one_smul ..).le fun y m => ⟨y, m, fun p => ?_⟩
  · obtain ⟨j, axis⟩ := axial.axis (φ := ψ φ) (Eq.subst (motive := C.total.InChart) (funext fun p => move φ (C.pr p)) (charts s φ m))
    have e : (fun q => (C.T.moved C.k ((Exact.place C.k (-s) ∘ w.σ) q)).det.val φ) = unit C (ψ φ) ∘ w.σ := funext fun q => move φ (C.pr (w.σ q))
    exact ⟨j, by rw [e]; exact ⟨axis, my φ m j⟩⟩
  · rw [zero_add]; exact smul_le_smul_of_nonneg_left axial.le c0
  · obtain ⟨u, old, rfl⟩ := List.mem_map.1 (eq ▸ m)
    exact X.charted.smul_mem _ (axial.charted u old).mem
  · rw [sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; exact le_smul_of_one_le_left T0 ((inv_le_iff_one_le_mul₀ (exp_pos _)).1 small)
  · rw [sum, ← Nat.cast_smul_eq_nsmul ℝ]; exact smul_le_smul_of_nonneg_right (by linarith only [large]) T0
  rw [one_mul, sub_self, abs_zero]; exact mul_nonneg K.cast_nonneg (F0 _ p)

variable [NeZero d]

theorem exact_eq_test {m s B b} {S : Scale X} (k : S.Fits b) (f : List (Layers.Factor d m z (placeClassProfile w s) B)) (l) :
    k.family.exact f l 1 = test w s (f.map fun x => (x.ζ, x.υ)) l S := funext fun i => by
  rw [Family.exact_eq]; simp only [test, Far.Prime.exact, pow_add, one_mul, inv_one, one_smul, List.length_map]

set_option maxHeartbeats 800000 in
theorem hasBoundary (sound : IsSound w) (ne : w.spare ≠ []) (near : HasPencils w) (torsion : HasTorsionBound w) : HasBoundary w := by
  obtain ⟨c, c0, δ, δ0, main⟩ := exists_boundary d
  obtain ⟨B, main, factor⟩ := (main.and sound.eventually_factor).exists
  obtain ⟨M, near⟩ := near
  have few : {k : List (_ × Bool) | k.map Prod.fst = w.l}.Countable :=
    .mono (s₂ := .range fun b : List Bool => w.l.zip b) (fun _ e => ⟨_, (List.zip_of_prod e rfl).symm⟩) (Set.countable_range _)
  have maj : (majorant : P → ℝ) ∈ (convex P).Convex := Divisors.majorant_mem
  have lz : X.IsLow (pencils w) (C.fast ∘ w.σ) := (isLow_leg sound.unit).1
  have z0 : 0 ≤ C.fast ∘ w.σ := w.grid.first.1
  have each (s : ℚ) (k) (e : k ∈ {k : List (_ × Bool) | k.map Prod.fst = w.l}) : ∀ᶠ S in scales X (pencils w), IsConvex (S.U.1 - δ⁻¹ • majorant) → IsSaturatedBaseScale w s S →
      letI l := spare w s; S.fits.family.HasDeepNormOnLayer (test w s (raw s k) l S) (fun _ => {majorant}) (core w s l (depth s) ⊓ fibres w M) (exp (-s)) →
      (∀ ⦃b⦄ (f : S.Fits b), ∀ ε > 0, ∃ᶠ j : ℕ in atTop,
        f.family.HasDeepNormOnLayer (test w s (raw s k) l.tail S) (fun _ => {majorant}) (core w s l.tail j ⊓ fibres w M) (ε / (j + 1) ^ 3)) →
      S.fits.family.HasDeepNormOnLayer (test w s (raw s k) l S) (fun _ => {majorant}) (core w s l (depth s)) (c * exp (-s)) := by
    obtain ⟨E, lE, E0, near⟩ := near s
    obtain ⟨f, ef, each⟩ := factor s k e
    have line := sound.line s
    have unit : ∀ υ ∈ spare w s, υ ∈ Grand.Limit.units P := List.forall_mem_map.2 fun υ m => Submodule.smul_mem _ _ (w.factors.unit υ m)
    obtain ⟨υ, l, el⟩ := List.exists_cons_of_ne_nil (l := spare w s) (by simpa [spare])
    have same (l) : units w s l = lines f l := congrArg (· ++ l) (by simpa [raw, ← e.out, Function.comp_def] using (congrArg (List.map Prod.snd) ef).symm)
    simp only [el, List.tail_cons, core, same, ← ef] at near line unit ⊢
    have lV : X.IsLow (pencils w) (placeClassProfile w s) := neg_neg (placeClassProfile w s) ▸ (sound.base s C.classes.outer.base C.classes.outer.concave).neg
    have sum {l'} (sub : l' ⊆ υ :: l) : X.IsLow (pencils w) (ends (lines f l')) := List.sum_induction _ (fun _ _ => .add) (.of_mem (zero_mem _))
      (List.forall_mem_map.2 fun u m => (line u (List.mem_append.2 ((List.mem_append.1 m).imp_right (sub ·)))).posPart)
    obtain ⟨H, main, long⟩ := ((main f unit).and (eventually_isLong (each · · |>.1) unit (w.factors.pulls (Exact.pulls_place _ C.classes.outer.concave))
      w.grid.first.convex z0)).exists
    have wall (y) (m : y ∈ f) (δ : ℝ) : ∀ᶠ S in scales X (pencils w), y.Z ∘ y.map δ ∈ Deg S.B := by
      obtain ⟨x, m, e⟩ := (each y m).2
      rw [(e δ).2]; exact (scales_base (.of_mem ((sound.wall s x m).2 δ))).mono fun S => S.mem_deg
    filter_upwards [near, scales_deg (Tests.Space.mem_div (Y := convex P) H.2), scales_deg (Tests.Space.mem_div (Y := convex P) maj), scales_base lz, scales_base lV,
      scales_base (isLow_fibres sound M), scales_base lE, scales_base (sum (.refl _)), (lines f (υ :: l)).finite_toSet.eventually_all.2 fun u m => scales_base (line u m),
      scales_walls (line υ (by simp)).posPart (lV.sub (sum (List.subset_cons_self ..))) lz,
      f.finite_toSet.eventually_all.2 fun y m => (scales_deg (Tests.Space.mem_div (Y := convex P) (y.pulls 1 y.convex.1))).and (wall y m 1),
      f.finite_toSet.eventually_all.2 fun y m => eventually_countable_forall.2 fun j : ℕ => wall y m (j : ℝ)⁻¹]
      with S near mH mm mz mV mW mE mL ml ⟨x, x0, walls⟩ holds thin fixed heavy first second
    have zW : C.fast ∘ w.σ ∈ Set.Icc 0 (fibres w M) := ⟨z0, fun p => (le_fibres w M p).1⟩
    have small : (convex P).Dominates (δ • S.U.1) majorant := Tests.Space.Dominates.mono (H := majorant) ⟨add_mem maj maj, sub_self (majorant (P := P)) ▸ zero_mem _⟩ (by
      simpa only [smul_sub, smul_inv_smul₀ δ0.ne'] using (convex P).Convex.smul_mem δ0.le fixed)
    rw [← exact_eq_test S.fits] at first ⊢
    refine main (x := fun j => x * (j + 1) ^ 3) mH w.isSpare ⟨holds, ml⟩ (long mH ⟨holds, ml⟩ (fun y m j _ => thin y m j) mz mV) ?_
      (Set.insert_subset mz (Set.insert_subset mV (Set.pair_subset mW mE))) E0 zW zW (near heavy.low) (fun j => ⟨by positivity, walls j⟩) (fun b g ε ε0 => ?_) _
      (sub_mem (sub_mem mV mL) (nsmul_mem mz _)) (fun p _ => sub_le_self _ (nsmul_nonneg (z0 p) _)) _ (exp_pos _).le first
    · rintro i _ rfl
      exact ⟨fun p => (Grand.Limit.majorant_pos p).le, ⟨_, mm⟩, rfl, small.1, small.2⟩
    rw [exact_eq_test g]
    simpa only [div_div] using second g _ (div_pos ε0 x0)
  refine ⟨c, c0, Eventually.mp torsion ((eventually_scaleFilter_iff w).2 ⟨_, Divisors.smul_mem (inv_pos.2 δ0).le maj, .of_forall fun s => ?_⟩)⟩
  exact ((eventually_countable_ball few).2 (each s)).mono fun S all fixed heavy given k e => all k e fixed heavy (given k e M).1 (given k e M).2

theorem eventually_charts : ∀ᶠ C : Choices G in choices G,
    C.total.InChart (tilt C) ∧ ∀ s : ℚ, ∀ φ ∈ exponents C.classes, C.total.InChart fun p => (Exact.scale (-s) (C.pr p)).det.val φ :=
  eventually_choices.2 fun Y => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ => .of_forall fun _ => .of_forall fun _ =>
    .of_forall fun _ K _ => by
      have first (φ) : ∀ᶠ A in Y.T.counted.models, A.model.InChart fun p => (Y.pr p).det.val φ := Y.T.eventually_inChart (Y.T.places.dets.unit φ.val)
      have each (s : ℚ) (φ) (_ : φ ∈ exponents K) : ∀ᶠ A in Y.T.counted.models, A.model.InChart fun p => (Exact.scale (-s) (Y.pr p)).det.val φ := by
        obtain ⟨ψ, e⟩ := exists_moved (G := G) (-s) φ
        simpa only [e] using first ψ
      exact (((first _).and (eventually_countable_forall.2 fun s => (eventually_countable_ball (countable_exponents K)).2 (each s))).filter_mono Counted.aligned_le).mono
        fun _ h => .of_forall fun _ _ _ => h

end Five

theorem eventuallyOnAllWings_hasBoundary : EventuallyOnAllWings G fun _ _ _ _ _ _ w => HasTorsionBound w → HasBoundary w := by
  filter_upwards [eventuallyOnAllWings_isSound (G := G), Five.eventually_charts] with C sound ⟨first, second⟩ _
  obtain ⟨one, two⟩ := Five.isAxial first
  exact ⟨fun a => Five.hasBoundary (sound.1 a) (one a).spare (Five.hasPencils (sound.1 a) (one a) second),
    fun a => Five.hasBoundary (sound.2 a) (two a).spare (Five.hasPencils (sound.2 a) (two a) second)⟩

end FormsAsCovers.Summit.Joint
