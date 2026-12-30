import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.WallBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Joint
open Filter Topology Set Main Fibres Layers Transport
open Real (exp exp_pos)
open _root_.FormsAsCovers.Summit.Boundary (Scale scales)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {U B Z : P → ℝ} {b : ℝ → P → ℝ} {a c κ : ℝ}

theorem deep_beyond {base : AddSubgroup (P → ℝ)} {D} (τ : ℝ → ∀ H : (convex P).Convex, Test H) (big : X.IsBig H) (c0 : 0 < c) (κ0 : 0 < κ) (a0 : 0 ≤ a)
    (maj : majorant ∈ Deg H) (hU : IsConvex U ∧ 0 ≤ U ∧ U ∈ Deg H) (hB : IsConvex B ∧ 0 ≤ B ∧ B ∈ Deg H) (more : ∀ N > 0, IsConvex (b N - (U + (κ * N) • B)))
    (pos : ∀ u ∈ base, u⁺ ∈ base) (sub : ∀ u ∈ base, ∃ t > (0 : ℝ), (convex P).Dominates (t • B) u)
    (k : ∀ S : Scale X, S.H = H → S.base = base → S.l.IsCountablyGenerated → S.U.1 = U + c • H.1 → S.B.1 = B → S.fits.family.Deep (fun i => τ (S.N i) S.H) (fun _ => D) a) :
    Deep X (beyond H b c) (H := fun _ => H) (fun x => τ (κ * x.1) H) (fun _ => D) (·.2) (cost d 1 * a) := by
  have small := big.smul c0
  have cU : IsConvex (U + c • H.1) := hU.1.add small.convex
  have le : c • H.1 ≤ U + c • H.1 := le_add_of_nonneg_left hU.2.1
  have scale : Tendsto Prod.fst (beyond H b c) atTop := tendsto_comap.mono_left inf_le_left
  let I := {x : ℝ × Deg H | 0 < x.1 ∧ IsConvex (x.2.1 - b x.1 - c • H.1)}
  let S : Scale X :=
    { I := I, l := comap (·.1.1) atTop, N i := κ * i.1.1, pos i := mul_pos κ0 i.2.1, lim := tendsto_comap.const_mul_atTop κ0, H, U := ⟨_, cU⟩, B := ⟨B, hB.1⟩, large := big
      big := ⟨cU, small.nonneg.trans le, small.pos.trans_le ((Model.Effective.of_nonneg (X := X) (sub_nonneg.2 le)).vol_le small.convex cU)⟩
      maj := deg_le (H := H) ⟨c⁻¹, ((cU.const_mul (inv_pos.2 c0).le).add big.convex).congr fun _ => rfl,
        (hU.1.const_mul (inv_pos.2 c0).le).congr fun _ => by dsimp; field_simp; ring⟩ maj
      deg := add_mem hU.2.2 ((Deg H).smul_mem c (Tests.Space.polar H).2)
      ample := ⟨c, c0, hU.1.congr (by simp)⟩
      mem := hB.2.2, nonneg := hB.2.1, base, posPart := pos _, sub := sub _ }
  exact deep_of_subtype (s := I) ((scale.eventually_gt_atTop 0).and (mem_inf_of_right (mem_principal_self _))) <| Far.Prime.deep_mono
    (Summit.Boundary.deep_more (H := fun _ : I => H) (h := S.fits.family.h) (h' := (·.1.2)) (k S rfl rfl (comap.isCountablyGenerated ..) rfl rfl) a0 <| .of_forall fun i =>
      ⟨(S.fits.family.ample i).nef, show IsConvex (i.1.2.1 - (U + c • H.1 + (κ * i.1.1) • B)) from (i.2.2.add (more _ i.2.1)).congr fun _ => by dsimp; ring⟩)
    (scale.comp tendsto_comap).le_comap

variable [NeZero d]

theorem deep_small {I : Type} {l : Filter I} {h : I → Deg H} {t} (big : X.IsBig H) (a0 : 0 ≤ a) (Z0 : 0 ≤ Z) (dom : (convex P).Dominates (Extras.room d • U) Z) (c0 : 0 < c)
    (cU : IsConvex U) (more : ∀ᶠ i in l, IsConvex ((h i).1 - U - c • H.1)) (k : Deep X l (H := fun _ => H) t (fun _ => {majorant}) h a) :
    Deep X l (H := fun _ => H) t (fun _ => {Z}) h (2 * price d ^ 3 * a) := by
  have s0 := half_pos (slight_pos d)
  rw [show Extras.room d = slight d / 2 by obtain _ | d := d; exacts [absurd rfl (NeZero.ne 0), rfl]] at dom
  obtain ⟨⟨x, first⟩, y, second⟩ := And.intro (IsConvex.exists_size dom.1) (IsConvex.exists_size dom.2)
  let I := {i | IsConvex ((h i).1 - U - c • H.1)}
  have large (i : I) : (convex P).Dominates ((slight d / 2) • (h i).1) Z :=
    dom.mono (((IsConvex.add i.2 (big.smul c0).convex).const_mul s0.le).congr fun _ => by dsimp; ring)
  let F : Family X :=
    { I := I, l := l.comap (↑), N _ := 1, pos _ := one_pos, H _ := H, h i := h i, big _ := big
      ample i := ⟨c, c0, show IsConvex ((h i).1 - c • H.1) from (IsConvex.add i.2 cU).congr fun _ => by dsimp; ring⟩
      base := ((smulAddHom ℝ (P → ℝ)).flip Z).range
      posPart := by rintro _ ⟨c, rfl⟩; exact ⟨max c 0, funext fun q => by simp [PosPart.posPart, max_mul_of_nonneg _ _ (Z0 q)]⟩
      scaled := by
        rintro _ ⟨c, rfl⟩
        refine ⟨(|c| + 1) * (slight d / 2), by positivity, fun i => ?_⟩
        rw [one_smul, mul_smul]
        exact (large i).smul (by linarith) }
  have maj : (majorant : P → ℝ)⁺ = majorant := posPart_of_nonneg (majorant_pos · |>.le)
  have e (u : P → ℝ) : F.add u (fun _ => ∅) = fun _ => {u} := funext fun _ => show insert ((1 : ℝ) • u) ∅ = _ by simp
  have := Family.Small.deep (F := F) (t := (t ·.1)) (D := fun _ => ∅) (fun _ _ m => m.elim) (U := majorant) (u := Z) (c := (x + y) / 2)
    ⟨1, one_pos, by rw [maj, e, one_smul]; exact fun _ lim ε p => let ⟨_, _, b, θ, w, sum, k⟩ := k lim ε p; ⟨_, _, b, θ, w, sum, tendsto_comap.eventually k⟩⟩
    a0 ⟨1, one_smul ℝ Z⟩ Z0 (fun p => by have a := le_of_abs_le (first p); have b := neg_le_of_abs_le (second p); rw [maj]; dsimp at a b ⊢; linarith only [a, b])
    fun i => show (convex P).Dominates _ ((1 : ℝ) • Z) by rw [one_smul]; exact large i
  rw [e] at this
  exact deep_of_subtype (s := I) more this

variable {G : Given} {C : Choices G}

theorem exists_fixed {l : List ((P → C.T.P × ℝ) × ℂ)} (h : ∀ x ∈ l, Exact.Pulls x.1 ∧ (x.1 · |>.2) ∈ Grand.Limit.units P) : ∃ M ≥ (0 : ℝ), ∀ s, ∃ E, IsConvex E ∧
    E ∈ Icc 0 ((M * exp |s| ^ (C.k + 1)) • majorant) ∧ ∀ x ∈ l, IsConvex (E - C.classes.far.H ∘ place s x.1) := by
  induction l with
  | nil => exact ⟨0, le_rfl, fun _ => ⟨0, .zero, by simp, nofun⟩⟩
  | cons x l old =>
    obtain ⟨⟨pulls, unit⟩, h⟩ := List.forall_mem_cons.1 h
    obtain ⟨⟨M, M0, old⟩, ⟨A, size⟩, K, K0, maj⟩ := And.intro (old h) (And.intro C.classes.far.convex.exists_size pulls.size)
    have A0 := size.nonneg
    refine ⟨M + 2 * A * K, by positivity, fun s => ?_⟩
    obtain ⟨E, cE, mem, rest⟩ := old s
    have cH : IsConvex (C.classes.far.H ∘ place s x.1) :=
      (((Exact.pulls_place (k := C.k) (-s)).comp .fst).comp pulls).line (Submodule.smul_mem _ (exp s) unit) C.classes.far.convex
    have bound (q) : |(C.classes.far.H ∘ place s x.1) q| ≤ A * K * exp |s| ^ (C.k + 1) * majorant q := by
      have one := Real.one_le_exp (abs_nonneg s)
      have : majorant (place (C := C) s x.1 q) ≤ exp |s| ^ (C.k + 1) * majorant (x.1 q) := by
        change exp |-s| ^ C.k * majorant (x.1 q).1 + |exp s * (x.1 q).2| ≤ _ * (majorant (x.1 q).1 + |(x.1 q).2|)
        rw [abs_neg, abs_mul, Real.abs_exp, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one C.k.le_succ) (majorant_pos _).le)
          (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 (le_abs_self s)).trans (le_self_pow₀ one C.k.succ_ne_zero)) (abs_nonneg _))
      exact (size _).trans (by grw [this, maj]; linarith only)
    generalize e : C.classes.far.H ∘ place s x.1 = V at cH bound
    have cM : IsConvex ((A * K * exp |s| ^ (C.k + 1)) • majorant (P := P)) := Divisors.smul_mem (by positivity) Divisors.majorant_mem
    exact ⟨_, (cE.add cH).add cM, ⟨fun q => by have := mem.1 q; dsimp at this ⊢; linarith only [this, neg_le_of_abs_le (bound q)],
      fun q => by have := mem.2 q; dsimp at this ⊢; linarith only [this, le_of_abs_le (bound q)]⟩,
      List.forall_mem_cons.2 ⟨e ▸ (cE.add cM).congr fun _ => by dsimp; ring, fun y m => (((rest y m).add cH).add cM).congr fun _ => by dsimp; ring⟩⟩

variable (C) in
def HasWall : Prop := ∃ K : ℝ, ∃ c > (0 : ℝ), ∀ s, ∃ t ∈ Icc 0 K,
  C.total.line.IsWall (c • C.T.bandClass s ∘ Prod.fst) (t • FormsAsCovers.Near.Line.pt) (exp (-s) • C.classes.far.Z ∘ place s id)

variable (G) in
theorem eventually_hasWall : ∀ᶠ C in choices G, HasWall C := eventually_choices.2 fun X => .of_forall fun _ => X.T.eventually_isWall.mono fun _ h => .of_forall fun _ =>
  .of_forall fun _ _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ K _ => .of_forall fun A => .of_forall fun _ _ _ =>
    (h K.far.base (K.far.dominates _ (.inl rfl)).convex K.far.nonneg).imp fun _ => .imp fun _ => .imp_right (· A)

variable {w : FactorWithLines C.pr C.total X}

theorem HasWall.broad (h : HasWall C) {σ : ℕ → ℝ} (late : ∀ᶠ L : ℕ in atTop, 17 / 10 * L ≤ σ L) {x} (m : x ∈ w.l) (lift : Lifting C.total.line X x.1) :
    ∀ᶠ y in broad X (C.fast ∘ w.σ) w.s w.i, IsConvex (exp (σ y.1) • y.2 - C.classes.far.Z ∘ place (σ y.1) x.1) := by
  obtain ⟨K, c, -, h⟩ := h
  obtain ⟨j, ne, e⟩ := w.coords _ (List.mem_append_left _ (List.mem_map_of_mem m))
  refine broad_wall w.grid late (K := max K c) (Z := fun s => C.classes.far.Z ∘ place s x.1) ne fun s => (h s).imp fun t => .imp (.imp_right le_max_of_le_left) fun wall => ?_
  rw [e, w.slow]
  refine (wall.pull lift.hom.some).mono fun q => ?_
  change c * (exp (-s) * (C.pr (x.1 q).1).det.z + (C.pr (x.1 q).1).det.mirror.z) ≤ _
  rw [(w.factors.each x m).2.2.2.1 q]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (add_nonneg (mul_nonneg (exp_pos _).le (Grand.Chain.z_nonneg _)) (Grand.Chain.z_nonneg _))

set_option maxHeartbeats 800000 in
theorem HasLineBounds.exists_deep (h : HasLineBounds w) (wall : HasWall C) (lifts : ∀ x ∈ w.l, Lifting C.total.line X x.1) : ∃ U₀ : P → ℝ, IsConvex U₀ ∧
    ∀ U, IsConvex (U - U₀) → ∀ (σ : ℕ → ℚ) (A) (D : ℕ → P → ℝ), (∀ᶠ L : ℕ in atTop, (σ L : ℝ) ∈ Icc (17 / 10 * L : ℝ) (L ^ 2)) →
      (∀ᶠ L in atTop, D L ∈ Icc 0 (C.bandData.V (σ L) ∘ w.σ) ∧ IsRim X (C.fast ∘ w.σ) (w.s w.i) A (σ L) (D L)) →
        (fun L => exp (-σ L) • (C.bandData.plan w.σ w.l w.spare).test d (σ L) (D L)) ∈ wallBoundedTests (w.l.length + w.spare.length) X (C.fast ∘ w.σ) U w.s w.i := by
  obtain ⟨e, h⟩ := h
  obtain ⟨U₁, c₁, h⟩ := (eventually_scaleFilter_iff w).1 h
  obtain ⟨U₀, c₀, U0, least₀⟩ : ∃ U₀, IsConvex U₀ ∧ 0 ≤ U₀ ∧ IsConvex (U₀ - U₁) := let ⟨_, size⟩ := c₁.exists_size
    have c := IsConvex.const_mul (u := majorant (P := P)) Divisors.majorant_mem size.nonneg
    ⟨_, c₁.add c, fun p => neg_le_iff_add_nonneg.1 (neg_le_of_abs_le (size p)), c.congr (by simp)⟩
  refine ⟨U₀, c₀, fun U more σ A D range rims => ?_⟩
  have late := range.mono fun _ => And.left
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have far : ∀ᶠ L : ℕ in atTop, (L : ℝ) ≤ σ L := late.mono fun L l => by linarith [L.cast_nonneg (α := ℝ)]
  have grid : X.IsGrid (C.fast ∘ w.σ) w.s := w.grid
  have θ0 := half_pos (Family.tiny_pos (d := d))
  have rim := rims.mono fun _ => And.imp_left And.left
  have main := ((tendsto_ratCast_atTop_iff.1 (tendsto_atTop_mono' _ far cast)).eventually h).and ((far.and rim).mono fun L k =>
    Summit.Boundary.scales_base (isLow_of_isDominatedByWall grid (L.cast_nonneg.trans k.1) k.2.1 k.2.2))
  obtain ⟨W, K, walls⟩ := exists_broad ((broad_scales grid (i := w.i) (main.mono fun _ k => k.1.and k.2)).and
    ((w.l.finite_toSet.eventually_all.2 fun x m => wall.broad late m (lifts x m)).and ((eventually_all.2 fun j => eventually_imp_distrib_left.2 (broad_line grid (j := j))).and
    ((eventually_dominates_large_multiple grid late rim θ0).and (broad_strict grid late rim θ0 w.coords)))))
  obtain ⟨M, M0, fixed⟩ := exists_fixed (C := C) (l := w.l ++ w.l.map fun x => (fun q => ((x.1 q).1, 0), x.2)) <| List.forall_mem_append.2
    ⟨fun x m => (w.factors.each x m).imp_right And.left, List.forall_mem_map.2 fun x m => ⟨(Exact.Pulls.fst.comp (w.factors.each x m).1).line (zero_mem _), zero_mem _⟩⟩
  choose E cE mE fixed using fixed
  refine ⟨⟨W, fun L => exp (-σ L ^ 2) • E (σ L), ⟨K, walls.mono fun _ => And.left⟩, fun L => Divisors.smul_mem (exp_pos _).le (cE _), fun ε ε0 => ?_⟩, 2 * e + 1, fun p => ?_⟩
  · filter_upwards [far, cast.eventually_ge_atTop (C.k + 3), (Real.tendsto_exp_atTop.comp cast).eventually_ge_atTop (M / ε)] with L far large (small : _ ≤ exp L)
    have s0 := L.cast_nonneg.trans far
    refine ⟨smul_nonneg (exp_pos _).le (mE _).1, (smul_le_smul_of_nonneg_left (mE _).2 (exp_pos _).le).trans ?_⟩
    rw [smul_smul]
    refine smul_le_smul_of_nonneg_right ?_ (majorant_pos · |>.le)
    grw [(div_le_iff₀' ε0).1 small, abs_of_nonneg s0, ← Real.exp_nat_mul, mul_assoc ε, mul_left_comm _ ε, ← Real.exp_add, ← Real.exp_add]
    gcongr; push_cast; nlinarith only [far, large, s0]
  have := cost_twist_constant_pos d 1; have := price_one_le_frameConstant d
  filter_upwards [walls, range, far, rims, cast.eventually_ge_atTop (cost d 1), eventually_ge_atTop 2,
    (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp (cast.atTop_div_const two_pos)).const_mul (2 * price d ^ 3 * cost d 1 * 2 ^ p)).eventually_le_const (u := 1) (by simp)]
    with L ⟨isBroad, ⟨base, pos, sub, all⟩, factor, line, even, strict⟩ range far ⟨mD, _⟩ large two small
  generalize (σ L : ℝ) = s at all factor even strict range far mD ⊢
  have s0 := L.cast_nonneg.trans far
  have cU : IsConvex (U₀ + exp (-s ^ 2) • E s) := c₀.add ((cE s).const_mul (exp_pos _).le)
  have cB : IsConvex (exp s • W L) := isBroad.isConvex.const_mul (exp_pos _).le
  have deg {u : P → ℝ} (c : IsConvex u) := polars_mem (Tests.Space.mem_div (Y := convex P) c)
  filter_upwards [all, deg cU, deg cB, deg Divisors.majorant_mem] with H all mU mB maj big c c0
  have rest (N : ℝ) (p : 0 < N) : IsConvex (least (C.fast ∘ w.σ) U w.s w.i (W L) (exp (-s ^ 2) • E s) L (exp (L / 9)) 1 N - (U₀ + exp (-s ^ 2) • E s + (exp (-s) * N) • exp s • W L)
      - (U - U₀)) := ((grid.convex_box (exp_pos (-(L / 2))).le (sides_pos w.i L · |>.le)).const_mul p.le).congr fun _ => by
    rw [Real.exp_neg s]; dsimp [least, sides]; field_simp; ring
  have ceil : ⌈exp (L / 9)⌉₊ ≤ exp s := by
    have : (2 : ℝ) ≤ L := mod_cast two
    grw [Nat.ceil_le_two_mul (by linarith [Real.add_one_le_exp (L / 9)]), ← one_add_one_eq_two, Real.add_one_le_exp 1, ← Real.exp_add]; gcongr; linarith
  let τ (N : ℝ) (H : (convex P).Convex) : Test H := ((⌈exp (L / 9)⌉₊ : ℝ) * N ^ (w.l.length + w.spare.length + 1)) •
    lineTest (placeClassProfile w s) (D L) d H ((C.bandData.plan w.σ w.l w.spare).classes s) (spare w s)
  have both (S : Scale X) (eH : S.H = H) (eb : S.base = base) (count : S.l.IsCountablyGenerated) (eU : S.U.1 = U₀ + exp (-s ^ 2) • E s + c • H.1) (eB : S.B.1 = exp s • W L) :
      S.fits.family.Deep (fun i => τ (S.N i) S.H) (fun _ => ∅) (s ^ e) ∧ S.fits.family.Deep (fun i => τ (S.N i) S.H) (fun _ => {majorant}) (exp (-s / 2)) := by
    have cH := (big.smul c0).convex
    have same : units w s (spare w s) = (w.l.map (fun x p => (x.1 p).2) ++ w.spare).map (exp s • ·) := by simp [units, spare]
    have dom {u} (k : (convex P).Dominates ((Family.tiny d / 2) • exp s • W L) u) : S.fits.family.Dom (Family.tiny d / 2) u :=
      div_one (_ / 2 : ℝ) ▸ S.fits.dom one_pos (by simp) θ0.le (eB ▸ k)
    have round {u} (k : IsConvex (E s - u)) : IsConvex (exp (s ^ 2) • S.U.1 - u) :=
      (((c₀.add cH).const_mul (exp_pos (s ^ 2)).le).add k).congr fun _ => by rw [eU, Real.exp_neg]; dsimp; field_simp; ring
    refine (all S eH eb).1 (eU ▸ ((least₀.add ((cE s).const_mul (exp_pos (-s ^ 2)).le)).add cH).congr fun _ => by dsimp; ring)
      ⟨count, eB ▸ (X.lows _).smul_mem (exp_pos s).le (low_of_broad grid L.cast_nonneg isBroad), fun x m => ⟨round (fixed s x (List.mem_append_left _ m)), eB ▸ factor x m⟩,
        same ▸ List.forall_mem_map.2 fun υ m => ?_, fun x m => round ((fixed s _ (List.mem_append_right _ (List.mem_map_of_mem m))).congr fun _ => by simp [place])⟩
      _ (all S eH eb).2 mD _ (Nat.ceil_pos.2 (exp_pos _)) ceil (same ▸ dom strict) (dom even)
    obtain ⟨j, ne, e⟩ := w.coords υ m
    rw [eB, smul_posPart (exp_pos s).le, ← smul_sub]
    exact Divisors.smul_mem (exp_pos s).le (show IsConvex (W L - υ ⊔ 0) from e ▸ line j ne)
  have deep {T a} (a0 : 0 ≤ a) := deep_beyond (D := T) τ big c0 (exp_pos (-s)) a0 maj ⟨cU, add_nonneg U0 (smul_nonneg (exp_pos _).le (mE s).1), mU⟩
    ⟨cB, smul_nonneg (exp_pos s).le isBroad.nonneg, mB⟩ (fun N p => sub_add_cancel _ (U - U₀) ▸ Divisors.add_mem (rest N p) more) pos
    fun u m => let ⟨t, t0, k⟩ := sub u m; ⟨t / exp s, by positivity, by rwa [smul_smul, div_mul_cancel₀ _ (exp_pos s).ne']⟩
  have same {l : Filter (ℝ × Deg H)} {T a a'} (k : Deep X l (H := fun _ => H) (fun x => τ (exp (-s) * x.1) H) (fun _ => T) (·.2) a) (a0 : 0 ≤ a) (le : a ≤ a') :
      Deep X l (H := fun _ => H) (fun x => (exp (L / 9) * x.1 ^ (w.l.length + w.spare.length + 1)) • (exp (-s) • (C.bandData.plan w.σ w.l w.spare).test d s (D L)) H)
        (fun _ => T) (·.2) a' := by
    have V : (C.bandData.plan w.σ w.l w.spare).V s = placeClassProfile w s := congrArg (· ∘ w.σ) (C.classes.class_params_eq.2.2.2 s)
    have len : (C.bandData.plan w.σ w.l w.spare).lines.length = w.l.length + w.spare.length := by simp [FactorListData.lines, FactorBandData.plan]
    refine Eq.subst (motive := fun t => Deep X l (H := fun _ => H) t (fun _ => T) (·.2) a') (funext fun x => ?_) (deep_smul k tendsto_id (exp (L / 9) / ⌈exp (L / 9)⌉₊)
      ((mul_le_of_le_one_left a0 ((abs_of_nonneg (by positivity)).trans_le (div_le_one_of_le₀ (Nat.le_ceil _) (Nat.cast_nonneg _)))).trans le))
    simp only [τ, Pi.smul_apply, FactorListData.test, smul_smul, V, len, id]
    exact congrArg₂ (· • ·) (by have := Nat.ceil_pos.2 (exp_pos (L / 9)); field_simp; ring) rfl
  refine ⟨same (deep (pow_nonneg s0 e) fun S a b c d e => (both S a b c d e).1) (by positivity) (by grw [large, range.2, ← pow_mul, ← pow_succ']), fun Z Z0 dom =>
    same (deep_small big (by positivity) Z0 ⟨dom.1, dom.2⟩ c0 ((more.add c₀).congr (by simp)) (eventually_beyond.2 ((eventually_gt_atTop 0).mono fun N p h k => ?_))
      (deep (exp_pos _).le fun S a b c d e => (both S a b c d e).2)) (by positivity) ?_⟩
  · exact (((k.add (rest N p)).add ((cE s).const_mul (exp_pos (-s ^ 2)).le)).add (cB.const_mul (mul_pos (exp_pos (-s)) p).le)).congr fun _ => by dsimp; ring
  rw [← one_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ small
  grw [← far, neg_div, Function.comp_apply, div_pow]; field_simp; rfl

theorem HasLineBounds.isDeep (h : HasLineBounds w) (wall : HasWall C) (lifts : ∀ x ∈ w.l, Lifting C.total.line X x.1) : w.IsDeep C.bandData :=
  (h.exists_deep wall lifts).imp fun _ => .imp_right fun k U more y A m D rims => by
    have := k U more (fun L => y + ((m + 2) * L : ℕ)) A (fun L => D ((m + 2) * L))
    simp only [Rat.cast_add, Rat.cast_natCast] at this
    refine this ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * |(y : ℝ)| + m + 3)).mono fun L l => ?_) ((tendsto_id.const_mul_atTop' (by omega)).eventually rims)
    have := m.cast_nonneg (α := ℝ); have := abs_le.1 (le_refl |(y : ℝ)|)
    push_cast; constructor <;> nlinarith

theorem eventuallyOnAllWings_isDeep : EventuallyOnAllWings G fun C _ _ _ _ _ w => HasLineBounds w → w.IsDeep C.bandData := (eventually_hasWall G).mono fun C wall _ =>
  have side i := (Lifting.toLine C.total.line).andThen (C.lifting_side i)
  ⟨fun _ h => h.isDeep wall (List.forall_mem_singleton.2 (.toLine _)), fun _ h => h.isDeep wall (List.forall_mem_cons.2 ⟨side 0, List.forall_mem_singleton.2 (side 1)⟩)⟩

end FormsAsCovers.Summit.Joint
