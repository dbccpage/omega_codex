import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.AmpleDegree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.LargeDegree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.BoundedLayers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Summit.Transport Filter Topology Real
open Grand.Limit (Divisors IsConvex majorant)

variable {P I : Type} [Divisors P] {d r k : ℕ} {X : Summit.Model P d}

section
variable {l : Filter I} {H : I → (convex P).Convex} {t t' : ∀ i, Test (H i)} {D : I → Set (P → ℝ)} {h : ∀ i, Deg (H i)} {a a' : ℝ}

theorem deep_add (p : Deep X l t D h a) (q : Deep X l t' D h a') : Deep X l (t + t') D h (a + a') := fun ω lim ε pos => by
  obtain ⟨⟨ι, _, b, θ, w, sum, p⟩, ι', _, b', θ', w', sum', q⟩ := And.intro (p lim _ (half_pos pos)) (q lim _ (half_pos pos))
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim b b', Sum.elim θ θ', .mono ⟨Sum.rec w.1 w'.1, Sum.rec w.2 w'.2, Sum.rec w.3 w'.3⟩ (half_le_self pos.le), by simp; linarith,
    (p.and q).mono fun i k Y E fine => (abs_add_le ..).trans ((add_le_add (k.1 fine) (k.2 fine)).trans_eq (by simp [gauges]; ring))⟩

theorem deep_smul (p : Deep X l t D h a) {J : Type} {l' : Filter J} {σ : J → I} (sub : Tendsto σ l' l) (c : ℝ) (le : |c| * a ≤ a') :
    Deep X l' (fun j => c • t (σ j)) (D ∘ σ) (h <| σ ·) a' := fun ω lim ε pos => by
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt pos (|c| + 1)
  obtain ⟨ι, _, b, θ, w, sum, p⟩ := p lim δ pδ
  have := abs_nonneg c
  refine ⟨ι, inferInstance, _, θ, (w.heavier this).mono (by nlinarith), by simp only [mul_assoc, ← Finset.mul_sum]; nlinarith, (sub.eventually p).mono fun j k Y E fine => ?_⟩
  have := size_nonneg (h (σ j)) E
  refine (abs_mul ..).trans_le ((mul_le_mul_of_nonneg_left (k fine) ‹_›).trans ?_)
  dsimp only
  rw [gauges_mul, mul_add, ← mul_assoc]; gcongr; linarith

end

variable {f U : P → ℝ} {s : Fin r → P → ℝ} {i : Fin r} {H : (convex P).Convex}

variable (f U s i) in
def least (W E : P → ℝ) (L A K N : ℝ) : P → ℝ := U + (N * exp (-(L / 2))) • f + N • (∑ j, Function.update (fun _ => K) i A j • s j + W) + E

variable (H) in
def beyond (b : ℝ → P → ℝ) (c : ℝ) : Filter (ℝ × Deg H) := comap Prod.fst atTop ⊓ 𝓟 {x | IsConvex (x.2.1 - b x.1 - c • H.1)}

variable (H) in
def above (b : ℝ → P → ℝ) : Filter (ℝ × Deg H) := ⨆ c > 0, beyond H b c

theorem eventually_beyond {b c} {p : ℝ × Deg H → Prop} : (∀ᶠ x in beyond H b c, p x) ↔ ∀ᶠ N in atTop, ∀ h : Deg H, IsConvex (h.1 - b N - c • H.1) → p (N, h) := by
  rw [beyond, eventually_inf_principal, eventually_comap]
  exact eventually_congr (.of_forall fun N => ⟨fun k h => k (N, h) rfl, by rintro k x rfl; exact k x.2⟩)

theorem eventually_above {b} {p : ℝ × Deg H → Prop} :
    (∀ᶠ x in above H b, p x) ↔ ∀ c > (0 : ℝ), ∀ᶠ N in atTop, ∀ h : Deg H, IsConvex (h.1 - b N - c • H.1) → p (N, h) := by simp only [above, eventually_iSup, eventually_beyond]

theorem exists_degree {q : Deg H} {D : P → ℝ} (c : IsConvex D) (l : IsConvex (q.1 - D)) : ∃ h : Deg H, h.1 = D :=
  ⟨⟨D, Model.mem_deg_of_dominates q.2 ⟨((l.add c).add c).congr (by simp), l⟩⟩, rfl⟩

theorem beyond_mono {b b' : ℝ → P → ℝ} (h : ∀ N ≥ 0, IsConvex (b' N - b N)) (c) : beyond H b' c ≤ beyond H b c := fun _ m => eventually_beyond.2 <|
  ((eventually_beyond.1 m).and (eventually_ge_atTop 0)).mono fun N k g x => k.1 g ((x.add (h N k.2)).congr fun _ => by dsimp; ring)

theorem above_mono {b b' : ℝ → P → ℝ} (h : ∀ N ≥ 0, IsConvex (b' N - b N)) : above H b' ≤ above H b := iSup₂_mono fun c _ => beyond_mono h c

variable (X f s i) in
structure Extras where
  W : ℝ → P → ℝ
  E : ℕ → P → ℝ
  walls : ∃ K, ∀ᶠ L : ℕ in atTop, IsBroad X f s i K L (W L)
  convex (L) : IsConvex (E L)
  tiny : ∀ ε > 0, ∀ᶠ L : ℕ in atTop, E L ∈ Set.Icc 0 ((ε * exp (-L)) • majorant)

theorem Extras.eventually_convex (e : Extras X f s i) : ∀ᶠ L : ℕ in atTop, IsConvex (e.W L) :=
  e.walls.choose_spec.mono fun _ => (·.isConvex)

theorem Extras.exists_broad (e : Extras X f s i) (grid : X.IsGrid f s) : ∃ K ≥ 1, ∀ᶠ L : ℕ in atTop, IsBroad X f s i K L (e.W L) :=
  ⟨_, le_max_left .., e.walls.choose_spec.mono fun _ => .mono grid (le_max_right ..)⟩

instance : Inhabited (Extras X f s i) := ⟨0, 0, ⟨0, .of_forall fun _ => .zero⟩, fun _ => .zero, fun _ _ => .of_forall fun _ =>
  ⟨le_rfl, smul_nonneg (by positivity) (Grand.Limit.majorant_pos · |>.le)⟩⟩

def Extras.add (a b : Extras X f s i) : Extras X f s i := ⟨a.W + b.W, a.E + b.E, ⟨_, (a.3.choose_spec.and b.3.choose_spec).mono fun _ k => k.1.add k.2⟩,
  fun L => (a.4 L).add (b.4 L),
  fun _ z => ((a.5 _ (half_pos z)).and (b.5 _ (half_pos z))).mono fun _ ⟨p, q⟩ => ⟨add_nonneg p.1 q.1, (add_le_add p.2 q.2).trans_eq (by module)⟩⟩

noncomputable def Extras.room : ℕ → ℝ | 0 => 1 | d + 1 => Layers.slight (d + 1) / 2

theorem Extras.room_pos : ∀ d, 0 < Extras.room d | 0 => one_pos | _ + 1 => half_pos (Layers.slight_pos _)

variable (k U) in
def Extras.Bounds (e : Extras X f s i) (j : ℕ) (t : ℕ → ∀ H : (Summit.convex P).Convex, Test H) : Prop := ∀ p : ℕ, ∀ᶠ L : ℕ in atTop, ∀ᶠ H in polars P, X.IsBig H.1 → ∀ c > 0,
  letI deep D := Deep X (beyond H (least f U s i (e.W L) (e.E L) L (exp (L / 9)) 1) c) (H := fun _ => H) (fun x => (exp (L / 9) * x.1 ^ (k + 1)) • t L H) (fun _ => D) (·.2)
  deep ∅ (L ^ j) ∧ ∀ Z ≥ 0, Grand.Limit.Dominates (Extras.room d • U) Z → deep {Z} (L ^ p)⁻¹

theorem Extras.Bounds.add {a b : Extras X f s i} {m n t u} (p : a.Bounds k U m t) (q : b.Bounds k U n u) : (a.add b).Bounds k U (m + n + 1) (t + u) := fun e => by
  filter_upwards [p (e + 1), q (e + 1), a.eventually_convex, b.eventually_convex, eventually_ge_atTop 2] with L p q x y two
  replace two : (2 : ℝ) ≤ L := mod_cast two
  filter_upwards [p, q] with H p q big c pc
  have left := beyond_mono (H := H) (b := least f U s i (a.W L) (a.E L) L (exp (L / 9)) 1) (b' := least f U s i ((a.add b).W L) ((a.add b).E L) L (exp (L / 9)) 1)
    fun N z => ((y.const_mul z).add (b.4 L)).congr fun _ => by dsimp [least, Extras.add]; ring
  have right := beyond_mono (H := H) (b := least f U s i (b.W L) (b.E L) L (exp (L / 9)) 1) (b' := least f U s i ((a.add b).W L) ((a.add b).E L) L (exp (L / 9)) 1)
    fun N z => ((x.const_mul z).add (a.4 L)).congr fun _ => by dsimp [least, Extras.add]; ring
  have key {l l' : Filter (ℝ × Deg H)} {t D v w} (h : Deep X l (H := fun _ => H) t D (·.2) v) (sub : l' ≤ l) (le : v ≤ w) : Deep X l' t D (·.2) w := by
    simpa using deep_smul h (σ := id) sub 1 (a' := w) (by simpa)
  simp only [Pi.add_apply, smul_add]
  refine ⟨key (deep_add (key (p big c pc).1 (left c) le_rfl) (key (q big c pc).1 (right c) le_rfl)) le_rfl ?_,
    fun Z z dom => key (deep_add (key ((p big c pc).2 Z z dom) (left c) le_rfl) (key ((q big c pc).2 Z z dom) (right c) le_rfl)) le_rfl (by rw [pow_succ]; field_simp; linarith)⟩
  have one := one_le_two.trans two
  rw [pow_succ]; nlinarith [pow_le_pow_right₀ one (m.le_add_right n), pow_le_pow_right₀ one (n.le_add_left m), one_le_pow₀ (n := m) one]

theorem Extras.Bounds.smul {a : Extras X f s i} {m t} (p : a.Bounds k U m t) {c : ℕ → ℝ} (le : ∀ᶠ L in atTop, |c L| ≤ L) : a.Bounds k U (m + 1) (c • t) := fun e => by
  filter_upwards [p (e + 1), le, eventually_gt_atTop 0] with L p le pos
  filter_upwards [p] with H p big x px
  simp only [Pi.smul_apply', Pi.smul_apply, smul_comm _ (c L)]
  exact ⟨deep_smul (p big x px).1 tendsto_id _ (by grw [le, pow_succ']), fun Z z dom => deep_smul ((p big x px).2 Z z dom) tendsto_id _ (by grw [le, pow_succ]; field_simp; rfl)⟩

variable (X k f U s i) in
def wallBoundedTests : Submodule ℝ (ℕ → ∀ H, Test (P := P) H) where
  carrier := {t | ∃ (e : Extras X f s i) (j : ℕ), e.Bounds k U j t}
  zero_mem' := ⟨default, 0, fun _ => .of_forall fun L => .of_forall fun H _ _ _ => by
    refine ⟨?_, fun _ _ _ => ?_⟩ <;> exact .of_linear fun ε _ => ⟨0, fun _ _ => .of_forall fun x _ E _ => by have := size_nonneg x.2 E; simp [value]; positivity⟩⟩
  add_mem' := fun ⟨_, _, p⟩ ⟨_, _, q⟩ => ⟨_, _, p.add q⟩
  smul_mem' := fun c _ ⟨_, _, p⟩ => ⟨_, _, p.smul (c := fun _ => c) (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)⟩

variable (X) in
def OnTame (t : Test H) (h : Deg H) (κ B ε : ℝ) : Prop :=
  ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄ ⦃m⦄, IsFine ∅ h E → (∀ x ∈ Set.Ioc (0 : ℝ) 1, gauge h x E ≤ m * x ^ κ) → |value t E| ≤ B * size h E + ε * m

set_option maxHeartbeats 800000 in
theorem exists_tame (d : ℕ) [NeZero d] : ∃ C > 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {r f U} {s : Fin r → P → ℝ} {i} (e : Extras X f s i) (big : X.IsBig U),
    IsSpare X → X.IsGrid f s → majorant ∈ Deg ⟨U, big.convex⟩ → ∃ K₀ ≥ (1 : ℝ), ∀ K ≥ K₀, ∀ {k j t}, e.Bounds k U j t → ∀ a ≥ K₀, ∀ c : ℝ, ∀ B > 0, ∀ κ > 0, ∀ ε > 0,
      ∀ᶠ L : ℕ in atTop, ∀ᶠ H in polars P, X.IsBig H.1 →
        letI b := least f U s i (e.W L) (e.E L) L (a * exp (L / 9)) K
        letI τ (N : ℝ) := c • (exp (L / 9) * N ^ (k + 1)) • t L H
        (∀ᶠ x in above H b, ∀ F : Deg H, ∀ y > (0 : ℝ), F.1 = y • f → Slopes X (τ x.1) x.2 F B) →
          ∀ᶠ x in above H fun N => b N + (N * exp (-(L / 4))) • f, OnTame X (τ x.1) x.2 κ (C * B) ε := by
  obtain ⟨C, pC, δ, pδ, tame⟩ := exists_boundsTame d
  refine ⟨C, pC, ?_⟩
  intro P _ X r f U s i e big spare grid maj
  obtain ⟨n, v, polar⟩ := exists_polar_broad grid big maj (lt_min pδ (Extras.room_pos d))
  obtain ⟨M, pM, polar⟩ := ((eventually_gt_atTop 0).and polar).exists
  obtain ⟨K₀, p₀, broad⟩ := e.exists_broad grid
  refine ⟨K₀, p₀, ?_⟩
  intro K long k j t bounds a wide c B pB κ pκ ε pε
  have one := p₀.trans long; have pa := p₀.trans wide
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have grows (c : ℝ) : ∀ᶠ L : ℕ in atTop, c ≤ exp (L / 9) := (tendsto_exp_atTop.comp (cast.atTop_div_const (by simp))).eventually_ge_atTop c
  obtain ⟨η, pη, small, le⟩ : ∃ η > 0, η ≤ ε / 2 ∧ η ≤ 1 := ⟨_, lt_min (half_pos pε) one_pos, le_min_iff.1 le_rfl⟩
  filter_upwards [cast.eventually (tame spare n v (j + 1) (min κ 10⁻¹) (by positivity) η pη), cast.eventually polar, bounds 1, e.eventually_convex, e.tiny 1 one_pos, broad, grows 2,
    grows (2 * M * K₀), cast.eventually_ge_atTop |c|, cast.eventually_ge_atTop B, cast.eventually_ge_atTop (|c| / B), cast.eventually_ge_atTop 1]
    with L tame ⟨Z, pZ, dom, polar⟩ bounds wall tiny g₀ g₁ g₂ l₁ l₂ l₃ l₄
  have cf := grid.first.convex
  filter_upwards [bounds, polars_mem (Tests.Space.mem_div cf), polars_mem (Tests.Space.Dominates.div (Y := convex P) ⟨dom.1, dom.2⟩)] with H bounds mem memZ bigH slopes
  obtain ⟨S, pS, under⟩ := bigH.convex.exists_size.imp fun _ h => And.intro h.nonneg h
  obtain ⟨u, pu, lt⟩ := exists_pos_mul_lt (half_pos (exp_pos (-(L / 9)))) S
  set b := least f U s i (e.W L) (e.E L) L (a * exp (L / 9)) K
  have box {t : Fin r → ℝ} (p : ∀ j, 0 ≤ t j) {N : ℝ} (z : 0 ≤ N) := (grid.convex_box le_rfl p).const_mul z
  have more {N} (z : 0 ≤ N) : IsConvex (b N - U) := ((((box (t := Function.update (fun _ => K) i (a * exp (L / 9))) (fun j => by
    rw [Function.update_apply]; split_ifs <;> positivity) z).add (wall.const_mul z)).add (e.convex L)).add (cf.const_mul (mul_nonneg z (exp_pos (-(L / 2))).le))).congr
      fun _ => by dsimp [b, least]; ring
  refine eventually_iSup.2 fun γ => eventually_iSup.2 fun pγ => ?_
  have pos := lt_min pγ pu
  have pick : ∀ᶠ x in beyond H (fun N => b N + (N * exp (-(L / 4))) • f) γ, ∃ h : Deg H, exp (L / 2) ≤ x.1 ∧ IsConvex (x.2.1 - h.1 - (x.1 * exp (-(L / 4))) • f) ∧
      h.1 = b x.1 + min γ u • H.1 := eventually_beyond.2 <| (eventually_ge_atTop (exp (L / 2))).mono fun N z g k => by
    have pN := (exp_pos _).le.trans z
    have rest : IsConvex (g.1 - (b N + min γ u • H.1) - (N * exp (-(L / 4))) • f) :=
      (k.add (bigH.convex.const_mul (sub_nonneg.2 (min_le_left γ u)))).congr fun _ => by dsimp; ring
    exact (exists_degree (q := g) (D := b N + min γ u • H.1) ((((more pN).add big.convex).add (bigH.convex.const_mul pos.le)).congr (by simp))
      ((rest.add (cf.const_mul (mul_nonneg pN (exp_pos (-(L / 4))).le))).congr (by simp))).imp fun h (e : h.1 = b N + min γ u • H.1) =>
        ⟨z, e ▸ rest, e⟩
  obtain ⟨h, pick⟩ := skolem.1 pick
  set l := beyond H (fun N => b N + (N * exp (-(L / 4))) • f) γ
  have scale : Tendsto Prod.fst l atTop := tendsto_comap.mono_left inf_le_left
  have sub : Tendsto (fun x => (x.1, h x)) l (beyond H b (min γ u)) := tendsto_inf.2 ⟨tendsto_comap_iff.2 scale, tendsto_principal.2 <| pick.mono fun x ⟨_, _, e⟩ =>
    IsConvex.zero.congr (by simp [e])⟩
  have low := sub.mono_right <| beyond_mono (c := min γ u) (b := least f U s i (e.W L) (e.E L) L (exp (L / 9)) 1) fun N z =>
    (box (t := Function.update (fun _ => K) i (a * exp (L / 9)) - Function.update (fun _ => (1 : ℝ)) i (exp (L / 9))) (fun j => by
      simp only [Pi.sub_apply, Function.update_apply]; split_ifs <;> nlinarith [exp_pos (L / 9)]) z).congr fun _ => by
        simp [b, least, sub_mul, Finset.sum_sub_distrib]; ring
  refine Exists.elim (tame (l := l) (H := fun _ => H) (D := fun _ => ∅) (h := h) (f := fun x => (M * ⌈K₀ * (x.1 * exp (-(L / 2)))⌉₊ : ℝ) • ⟨f, mem⟩) (Z := fun _ => ⟨Z, memZ⟩)
    (h' := (·.2)) (exp (-(10⁻¹ * L))) (by grw [min_le_right]) B ⟨pB.le, l₂.trans (le_self_pow₀ l₄ j.succ_ne_zero)⟩ ?_ (deep_smul (bounds bigH _ pos).1 low c (by grw [l₁, pow_succ']))
    (by simpa only [insert_empty_eq] using! deep_smul ((bounds bigH _ pos).2 Z pZ (dom.mono ((big.convex.const_mul (sub_nonneg.2 (min_le_right δ (Extras.room d)))).congr (by simp [sub_mul])))) low c
          (a' := B) (by rwa [pow_one, ← div_eq_mul_inv, div_le_comm₀ (by positivity) pB])))
    fun ι ⟨_, β, θ, w, sum, final⟩ => final.mono fun x k Y E m fine mod => (k fine).trans ?_
  · filter_upwards [pick, scale.eventually polar, sub.eventually (eventually_iSup.1 (eventually_iSup.1 slopes _) pos)] with x ⟨z, rest, eq⟩ polar slopes
    obtain ⟨c, pc, lc, eq⟩ : ∃ c > 0, c ≤ u ∧ (h x).1 = b x.1 + c • H.1 := ⟨_, pos, min_le_right .., eq⟩
    have pN := (exp_pos _).trans_le z
    have ceil := (Nat.ceil_le_two_mul (a := K₀ * (x.1 * exp (-(L / 2)))) (by grw [← z, ← exp_add]; norm_num; linarith))
    have up : IsConvex ((h x).1 - U) := ((more pN.le).add (bigH.convex.const_mul pc.le)).congr fun _ => by simp [eq]; ring
    have inside := dom.mono (H' := δ • (h x).1) (((up.const_mul pδ.le).add (big.convex.const_mul (sub_nonneg.2 (min_le_left δ (Extras.room d))))).congr fun _ => by dsimp; ring)
    have gap : exp (min κ 10⁻¹ * L) * (M * ⌈K₀ * (x.1 * exp (-(L / 2)))⌉₊) ≤ x.1 * exp (-(L / 4)) := by
      grw [ceil, min_le_right, ← mul_assoc (M : ℝ), mul_comm (M : ℝ), ← mul_assoc _ K₀, g₂, mul_left_comm _ x.1, mul_left_comm _ x.1, ← exp_add, ← exp_add]; gcongr; linarith
    refine ⟨bigH, ⟨c, pc, show IsConvex ((h x).1 - c • H.1) from ((more pN.le).add big.convex).congr (by simp [eq])⟩, nofun, ⟨inside.1, inside.2⟩,
      (polar (t := Function.update (fun _ => K) i (a * exp (L / 9))) (E := e.E L + c • H.1) g₀ p₀ (Nat.le_ceil _)
        (fun j => by simp only [sides, Function.update_apply]; split_ifs <;> nlinarith [exp_pos (L / 9)]) ((e.convex L).add (bigH.convex.const_mul pc.le))
        ⟨add_nonneg tiny.1 (smul_nonneg pc.le bigH.nonneg), fun p => ?_⟩ (eq.trans (add_assoc ..)) rfl).2, slopes _ _ (by positivity) rfl,
      (rest.add (cf.const_mul (sub_nonneg.2 gap))).congr fun _ => by simp; ring⟩
    have half : 2 * exp (-L) ≤ exp (-(L / 9)) := by grw [g₁, ← exp_add]; gcongr; linarith
    have := Grand.Limit.majorant_pos p
    dsimp
    grw [tiny.2 p, le_of_abs_le (under p), lc]; dsimp; nlinarith
  have top : size x.2 E ≤ m := by have := mod 1 (by simp); simp only [Transport.gauge, one_mul, one_rpow] at this; linarith [thin_nonneg (injective Y H) x.2 ((1 : ℝ) • x.2) E]
  have pm := (size_nonneg ..).trans top
  have : gauges x.2 β θ E ≤ m * η := by
    grw [← sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := w.nonneg i
    grw [mod _ ⟨w.pos i, (w.le i).trans le⟩, rpow_le_rpow_of_exponent_ge (w.pos i) ((w.le i).trans le) (min_le_left κ 10⁻¹), mul_left_comm]
  dsimp only; nlinarith

end FormsAsCovers.Summit.Fibres
