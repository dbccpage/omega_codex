import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.SimpleWordCriterion

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Filter Orders
open scoped NNReal Pointwise

variable {K Φ P Arr B J I E : Type} [OpField K] [OpField Φ] [Consts K Φ] {S : Surface K Φ P} {r : ℕ} {D₀ : S.Excess} {f : P → ℝ} {g : ℕ → P → ℝ} {c C : ℝ≥0} {Q : Set Site}
  {ρ : ℕ → Reference S r D₀} {X : ∀ j, Cross S (g j)} {𝒩₀ 𝒩 : Set Φ} {ring : Subring Φ} {arrow₀ arrow : ℕ → ℕ → Arr → Φ} {R₀ R : ℕ → Rule Arr B}

theorem closed_short {Λ : Degrees K Φ} (a : ℝ) : Lat.Closed (𝓟 {W : Lat Λ | W.base.space.len ≤ a}) := ⟨fun _ => tendsto_principal_principal.2 fun _ => id,
  fun e W l _ z => e (a := z.quot) ((ENNReal.toReal_mono W.base.finite ((length W.V).anti_right z.lo)).trans l), fun e W l E => e (a := E.lat) <|
    (congrArg ENNReal.toReal ((E.lat.length_hi le_rfl).trans ((E.length_big (W.finite 0) W.between_lo).trans (W.length_hi le_rfl).symm))).trans_le l⟩

theorem Cross.means_short (X : Cross S f) (wide : 0 ≤ X.width) : ∀ᶠ W in X.means r D₀ 4, W.base.space.len ≤ 4 * (X.width + 1) :=
  eventually_means.2 <| (X.eventually_box (r := r) (D₀ := D₀) one_pos).mono fun _ box m l W => ENNReal.toReal_le_of_le_ofReal (by positivity) <|
    (Gauge.mono_left _ (Lat.hi_mean (r := W.scale) (W.piece · |>.on)).le).trans <| (Lat.length_pi ..).trans_le <| W.sum_le (by positivity) fun i =>
      (Gauge.mono _ ((W.piece i).hi_on.trans_le (W.piece i).hi) (W.piece i).lo).trans (box m l W.B.rows.bundle _ (W.piece i).flat)

theorem AreReached.width (h : AreReached ρ X) (j) : (ρ j).cross.width = (X j).width := let ⟨_, _, _, k, _⟩ := h.reaches j; by simpa [h.one] using k.width

variable [Serves K Φ] (b : Blocks Q) (part : Fin 3 → Option B)

theorem AreSimple.ready (h : AreSimple c C (X · |>.degrees) 𝒩 ring arrow R) (reach : AreReached ρ X) (F : ℕ → ∀ j, Letters Arr I E (X j).degrees Q)
    (eq : ∀ n j, (F n j).ring = ring ∧ (F n j).arrow = arrow n j) (kills : ∀ j, (X j).Kills r D₀ 𝒩) (k) {η} (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ j, Ready r k D₀ η 4 c C ((F n j).setup J b part) (R n) := by
  obtain ⟨w, narrow⟩ := reach.narrow
  refine (h.simple k (4 * (w + 1)) η p).mono fun n simple j => ?_
  obtain ⟨a, deep⟩ := (X j).exists_deep r D₀
  exact ⟨h.bounded n, _, le_inf (deep 4 (𝓐 := {A | (X j).degrees.IsTame A}) (kills j) fun _ => id) (le_principal_iff.2 (((X j).means_short (reach.width j ▸ (ρ j).wide)).mono
    fun _ l => l.trans (by grw [narrow]))), closed_inf (Lat.closed_deep (fun _ => id) (h.nil j)) (closed_short (4 * (w + 1))), eventually_inf_principal.2 <|
    simple _ (eq n j).1 (eq n j).2 (fun _ => id) ⟨(eq n j).1 ▸ (F n j).isRing.tame, fun s => (((F n j).setup J b part).rings s).tame⟩ _⟩

theorem eventually_joined (h₀ : AreSimple c C (ρ · |>.cross.degrees) 𝒩₀ ring arrow₀ R₀) (h : AreSimple c C (X · |>.degrees) 𝒩 ring arrow R) (self : AreReached ρ (ρ · |>.cross))
    (reach : AreReached ρ X) (kills : ∀ j, (ρ j).cross.Kills r D₀ 𝒩₀ ∧ (X j).Kills r D₀ 𝒩) (tied : AreTied C ρ X ring arrow₀ arrow R₀ R)
    (F₀ : ℕ → ∀ j, Letters Arr I E (ρ j).cross.degrees Q) (F : ℕ → ∀ j, Letters Arr I E (X j).degrees Q) (eq₀ : ∀ n j, (F₀ n j).ring = ring ∧ (F₀ n j).arrow = arrow₀ n j)
    (eq : ∀ n j, (F n j).ring = ring ∧ (F n j).arrow = arrow n j) (same : ∀ n j, (F₀ n j).J = (F n j).J ∧ (F₀ n j).S = (F n j).S ∧ ∀ i, ((F₀ n j).letter i : Φ) = (F n j).letter i)
    (k) : ∀ η > 0, ∀ᶠ n in atTop, ∀ᶠ j in atTop, Joined k η 1 c C (ρ j) ((F₀ n j).setup J b part) ((F n j).setup J b part) (R₀ n) (R n) := fun η p => by
  filter_upwards [h₀.ready (J := J) b part self F₀ eq₀ (kills · |>.1) k p, h.ready (J := J) b part reach F eq (kills · |>.2) k p, tied η p] with n first second tied
  refine tied.mono fun j tied => ?_
  have e : (F₀ n j).rings b = (F n j).rings b := funext fun _ => congrArg (Subring.map _) ((eq₀ n j).1.trans (eq n j).1.symm)
  refine ⟨p, e, ⟨funext fun _ => by dsimp only [Letters.setup]; rw [(same n j).1], ?_⟩, reach.reaches j, 4, ⟨le_rfl, by norm_num [reach.one]⟩, first j, second j, ?_⟩
  · rintro (_ | (_ | _ | ⟨_, _, _⟩) | _ | _) no
    exacts [(no _ _ rfl).elim, rfl, rfl, congrArg (move _) ((same n j).2.2 _), congrArg (move _) ((same n j).2.2 _), 
      open Classical in if_congr (by unfold Letters.sites; rw [e, (same n j).2.1]) rfl rfl]
  generalize ((F₀ n j).setup J b part).tame = t₀, ((F n j).setup J b part).tame = t
  revert t₀ t
  dsimp only [Letters.setup]
  rwa [(eq₀ n j).1, (eq₀ n j).2, (eq n j).1, (eq n j).2]

variable [Algebra ℚ Φ]

theorem AreSimple.flat (h : AreSimple c C (X · |>.degrees) 𝒩 ring arrow R) (pos : 0 < (c : ℝ)) (reach : AreReached ρ X) (count) {F : ℕ → ∀ j, Letters Arr I E (X j).degrees Q}
    (eq : ∀ n j, (F n j).ring = ring ∧ (F n j).arrow = arrow n j) {𝓐 : ℕ → Set (Subring Φ)} (tame : ∀ j, ∀ A ∈ 𝓐 j, (X j).degrees.IsTame A)
    (mem : ∀ n j, ring ∈ 𝓐 j ∧ ∀ s : Finset ℕ, s.sup ((F n j).rings b) ∈ 𝓐 j) {σ : ℕ → ∀ j, _}
    (joined : ∀ k, ∀ η > 0, ∀ᶠ n in atTop, ∀ᶠ j in atTop, Joined k η 1 c C (ρ j) (σ n j) ((F n j).setup J b part) (R₀ n) (R n)) (m : ℕ → _) (a) :
    Case.Flat c C count b part (cases J F R fun j => Lat.deep _ (𝓐 j) 𝒩 (m j) ⊓ (X j).boxed r D₀ a) := fun k l T y _ δ p => by
  obtain ⟨⟨D, holds⟩, w, narrow⟩ := And.intro (Setup.exists_holds pos C k l) reach.narrow
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p D
  have each (y) : ∀ᶠ n in atTop, ∀ᶠ j in atTop, ∀ᶠ W : Lat (X j).degrees in (X j).boxed r D₀ a, ∀ ⦃Z⦄ (z : W.Between Z),
      letI q := corank ((F n j).setup J b part) (R n) k l (Letters.late k T) y; q z.sub + q z.quot ≤ q W + η := by
    obtain ⟨A, adds⟩ := exists_adds (K := K) (L := layout part) pos C k l y
    obtain ⟨θ, z, less⟩ := exists_pos_mul_lt q (A * a)
    exact (joined (k + l) θ z).mono fun _ h => h.mono fun _ h => (adds h (by rintro _ ⟨m, i, a, rfl⟩; exact (List.mem_range'_1.1 i).1) a).mono
      fun W h Z z => (h z).trans (add_le_add_right (by linarith) _)
  rw [eventually_cases]
  filter_upwards [h.simple (k + l) ((w + 1) * |a|) η q, each 0, each y] with n simple zero adds
  filter_upwards [zero, adds] with j zero adds
  have wide := reach.width j ▸ (ρ j).wide
  refine (holds (y := y) (η := η) (h.bounded n) (closed_inf (Lat.closed_deep (tame j) (h.nil j)) Cross.closed_boxed) ((F n j).cut b part k l T) small.le
    (((simple _ (eq n j).1 (eq n j).2 (tame j) (mem n j) (m j)).filter_mono inf_le_left).mp ((((X j).eventually_len wide one_pos a).filter_mono inf_le_right).mono
      fun _ l h => h (l.trans (by grw [← narrow j, ← le_abs_self a])))) (((zero.and adds).filter_mono inf_le_right).mono fun _ h => by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] using h)).mono fun W h w _ _ => h _ fun g i => ?_
  split
  exacts [i.elim, rfl]

set_option maxHeartbeats 1600000 in
theorem decides {X : ℕ → Cross S f} {π : Fin 3 ↪ B} (pos : 0 < c) (h₀ : AreSimple c C (ρ · |>.cross.degrees) 𝒩₀ ring arrow₀ R₀) (h : AreSimple c C (X · |>.degrees) 𝒩 ring arrow R)
    (self : AreReached ρ (ρ · |>.cross)) (reach : AreReached ρ X) (kills : ∀ j, (ρ j).cross.Kills r D₀ 𝒩₀ ∧ (X j).Kills r D₀ 𝒩) (tame₀ : ∀ j, (ρ j).cross.degrees.IsTame ring)
    (arrows : ∀ n j a, arrow₀ n j a = arrow n j a ∧ arrow₀ n j a ∈ ring ∨ (∃ c, arrow₀ n j a ∈ (ρ j).cross.degrees.sec c) ∧ Lies ∅ (arrow₀ n j a))
    (tied₀ : AreTied C ρ (ρ · |>.cross) ring arrow₀ arrow₀ R₀ R₀) (tied : AreTied C ρ X ring arrow₀ arrow R₀ R) (null : Dominated c ρ ring arrow₀ R₀ π)
    (idem : ∀ ⦃J I E Q⦄ (Y : Case K Φ Arr B J I E Q) o, Y.R ∈ Set.range R ∪ .range R₀ → Y.F.letter (.inl o) = 1 → ∀ p,
      letI e : FreeRing (Slot J I E) := .of (.inr (p, .inl o)); (Y.lift (some ∘ π)).type (.image (e * e - e)) = 0) : Decides c r D₀ X 𝒩 ring arrow R π := by
  intro J I E α Q count b F o 𝓐 eq tame mem m a 𝓘 Y tends μ μ0 large
  let F₀ (n j) := (F n j).chart ((eq n j).1 ▸ tame₀ j) (arrow := arrow₀ n j) ((eq n j).1 ▸ (eq n j).2.1 ▸ arrows n j)
  have e (n j) := And.intro (eq n j).1 (eq n j).2.1
  have e₀ (n j) : (F₀ n j).ring = ring ∧ (F₀ n j).arrow = arrow₀ n j := ⟨(eq n j).1, rfl⟩
  have joined := eventually_joined (J := J) b (some ∘ π) h₀ h self reach kills tied F₀ F e₀ e fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩
  have joined₀ := eventually_joined (J := J) b (some ∘ π) h₀ h₀ self self (fun j => ⟨(kills j).1, (kills j).1⟩) tied₀ F₀ F₀ e₀ e₀ fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩
  obtain ⟨𝒰, wild⟩ := Case.exists_limit count b (some ∘ π) (C := C) pos (𝒰 := 𝓘.map Y)
    (fun k l T y i δ p => tends (h.flat b _ pos reach count e tame mem joined m a k l T y i δ p)) μ0 large
  obtain ⟨𝓚, same, follows⟩ : ∃ 𝓚 : Ultrafilter (Case K Φ Arr B J I E Q × (ℕ × ℕ) × ℕ), Filter.map Prod.fst 𝓚.toFilter = .map Y 𝓘 ∧ 
      ∀ ⦃p : Case K Φ Arr B J I E Q × (ℕ × ℕ) × ℕ → Prop⦄, (∀ᶠ n in atTop, ∀ᶠ j in atTop,
      ∀ᶠ W in Lat.deep _ (𝓐 j) 𝒩 (m j) ⊓ (X j).boxed r D₀ a, ∀ w h k, ∀ᶠ s in atTop, p (⟨_, F n j, R n, W, w, h, k⟩, (n, j), s)) → ∀ᶠ x in 𝓚, p x := by
    let 𝓖 : Filter (Case K Φ Arr B J I E Q × (ℕ × ℕ) × ℕ) := atTop.bind fun n => atTop.bind fun j => (Lat.deep _ (𝓐 j) 𝒩 (m j) ⊓ (X j).boxed r D₀ a).bind fun W =>
      ⨆ (w) (h) (k), atTop.map fun s => (⟨_, F n j, R n, W, w, h, k⟩, (n, j), s)
    have le : Filter.map Y 𝓘 ≤ 𝓖.map Prod.fst := fun s (i : ∀ᶠ x in 𝓖, Prod.fst x ∈ s) =>
      tends (eventually_cases.2 (by simpa only [𝓖, eventually_bind, eventually_iSup, eventually_map, eventually_const] using! i))
    have : (𝓖 ⊓ .comap Prod.fst (.map Y 𝓘)).NeBot := by rw [← map_neBot_iff Prod.fst, Filter.push_pull, inf_eq_right.2 le]; infer_instance
    obtain ⟨𝓚, l⟩ := Ultrafilter.exists_le (𝓖 ⊓ .comap Prod.fst (.map Y 𝓘))
    exact ⟨𝓚, (𝓘.map Y).unique (map_le_iff_le_comap.2 (l.trans inf_le_right)), fun p k => Eventually.filter_mono (l.trans inf_le_left)
      (by simpa only [𝓖, eventually_bind, eventually_iSup, eventually_map] using k)⟩
  let Y₀ (x : (ℕ × ℕ) × ℕ) : Case K Φ Arr B J I E Q := ⟨_, F₀ x.1.1 x.1.2, R₀ x.1.1, (ρ x.1.2).lat x.2, 0, fun _ => zero_mem _, fun _ _ _ => .zero_left _⟩
  have late {p : (ℕ × ℕ) × ℕ → Prop} (k : ∀ᶠ n in atTop, ∀ᶠ j in atTop, ∀ᶠ s in atTop, p ((n, j), s)) : ∀ᶠ x in 𝓚.map Prod.snd, p x :=
    follows (k.mono fun _ k => k.mono fun _ k => .of_forall fun _ _ _ _ => k)
  replace large : ∀ᶠ x : Case K Φ Arr B J I E Q × (ℕ × ℕ) × ℕ in 𝓚, μ ≤ x.1.len := Eventually.filter_mono same.le (p := (μ ≤ Case.len ·)) large
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt μ0 (2 * |a|)
  have wide : ∀ᶠ x : (ℕ × ℕ) × ℕ in 𝓚.map Prod.snd, θ ≤ (ρ x.1.2).cross.width := large.mp <| follows <| .of_forall fun n => .of_forall fun j =>
    ((((X j).eventually_len (reach.width j ▸ (ρ j).wide) θ0 a).filter_mono inf_le_right)).mono fun W l _ _ _ => .of_forall fun _ (k : μ ≤ W.base.space.len) => by
      rw [← reach.width] at l
      by_contra! (no : ¬θ ≤ (ρ j).cross.width)
      nlinarith [le_abs_self a, abs_nonneg a, (ρ j).wide]
  obtain ⟨w, narrow⟩ := self.narrow
  have size : ∀ᶠ x in 𝓚.map Prod.snd, (Y₀ x).len ∈ Set.Icc θ (w + 1) := wide.mp <| late <| .of_forall fun _ => .of_forall fun j => ((ρ j).eventually_len one_pos).mono fun s k l => by
    rw [self.one, mul_one, mul_one] at k
    exact ⟨l.trans k.1, k.2.trans (add_le_add_left (narrow j) _)⟩
  choose m₀ tends₀ using fun j => (ρ j).exists_tendsto (kills j).1
  obtain ⟨𝒱, reference⟩ := Case.exists_limit count b (some ∘ π) (C := C) pos (𝒰 := (𝓚.map Prod.snd).map Y₀) (fun k l T y i δ p => late <|
    (eventually_cases.1 (h₀.flat b _ pos self count e₀ (𝓐 := fun j => {A | (ρ j).cross.degrees.IsTame A}) (fun _ _ => id)
      (fun n j => ⟨tame₀ j, fun s => (((F₀ n j).setup J b (some ∘ π)).rings s).tame⟩) joined₀ m₀ 1 k l T y i δ p)).mono fun _ h => h.mono fun j h =>
        ((self.one j ▸ tends₀ j).eventually h).mono fun _ h => h ..) θ0 (size.mono fun _ => And.left)
  refine ⟨𝒰, _, wild, Case.IsLimit.compares (𝓘 := 𝓚) (X := Prod.fst) (X' := (Y₀ ·.2)) (same ▸ wild) reference pos (D := (|a| + 1) * (w + 1) / μ) ?_ ?_ ?_
    (null count b F₀ o (fun n j => ⟨(eq n j).1, rfl, (eq n j).2.2⟩) (𝓚.map Prod.snd) (fun _ k => late (eventually_curry_iff.1 (eventually_curry_iff.1 k))) θ θ0 wide reference)⟩
  · have := (ρ 0).wide.trans (narrow 0); positivity
  · exact follows (.of_forall fun n => .of_forall fun j => .of_forall fun _ _ _ _ => .of_forall fun _ =>
      Set.forall_mem_insert.2 ⟨idem _ o (.inl ⟨n, rfl⟩) (eq n j).2.2, fun _ i => i ▸ idem _ o (.inr ⟨n, rfl⟩) (eq n j).2.2⟩)
  intro k x p y q ε ε0
  let own := FreeRing.map fun g => (Sym.op (.own g) : Words.Sym (Name K Φ Arr J I E) Φ)
  obtain ⟨A, among⟩ := exists_among (K := K) (L := layout (some ∘ π)) (c := c) pos C 0 k (own x) (own y)
  obtain ⟨η, η0, less⟩ := exists_pos_mul_lt ε0 (2 * (|a| + 1) * A / μ)
  refine (large.and size).mp (follows ?_)
  filter_upwards [joined (0 + k) η η0, joined₀ (0 + k) η η0] with n first second
  filter_upwards [first, second] with j first second
  obtain ⟨N, among⟩ := among first ((self.one j).symm ▸ second) (T := Letters.late 0 ∅) (by rintro _ ⟨m, -, a, rfl⟩; exact m.zero_le) a
  refine (among.filter_mono inf_le_right).mono fun W among _ _ _ => (eventually_ge_atTop N).mono fun s big ⟨large, size⟩ => ?_
  replace among := @among ((ρ j).lat s) ((ρ j).scaled s).rows 0 (zero_mem _) (s + 1) (by omega) (s + 1) le_rfl (Cross.Thin.hi_lat _) rfl
  have nonneg := sub_nonneg.2 (onSheets_mono ((F₀ n j).setup J b (some ∘ π)) (R₀ n) 0 k (Letters.late 0 ∅) (own x) (own y) ((ρ j).scaled s) ((ρ j).lat s).hi ((ρ j).lat s).lo)
  rw [← corank_eq (W := (ρ j).lat s) _ _ _ ((ρ j).scaled s).rows, ← corank_eq (W := (ρ j).lat s) _ _ _ ((ρ j).scaled s).rows] at nonneg
  rw [Reference.area_eq, self.one, div_one, div_one, one_mul] at among
  have real {v z l l' : ℝ} (z0 : 0 ≤ z) (h : v ≤ a * (z + A * η + A * η)) (p : μ ≤ l) (q : l' ∈ Set.Icc θ (w + 1)) : v / l ≤ (|a| + 1) * (w + 1) / μ * (z / l') + ε := by
    have := μ0.trans_le p; have := θ0.trans_le q.1
    grw [h.trans (mul_le_mul_of_nonneg_right ((le_abs_self a).trans (lt_add_one _).le) (by positivity)), ← p, ← q.2, ← less]
    exact le_of_eq (by field_simp; ring)
  change _ - _ ≤ _ * (_ - _) + _
  rw [density_eq (m := p), density_eq (m := p), density_eq (m := mul_mem p q), density_eq (m := mul_mem p q), ← sub_div, ← sub_div, map_mul]
  exact real nonneg among large size

end FormsAsCovers.Summit.Far.Boxes
