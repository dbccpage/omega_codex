import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.CrossDensity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.SingleLiftBound

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Filter
open scoped NNReal Pointwise

variable {K F P G Arr B J I E : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] {S : Surface K F P} {r k n : ℕ} {D₀ : S.Excess} {f : P → ℝ} {η u : ℝ} {s c C : ℝ≥0}
  {Λ : Degrees K F} {L : Layout G Arr B} {T : Set G} {X : Cross S f}

abbrev corank (σ : Setup Λ L) (R : Rule Arr B) (k n : ℕ) (T : Set G) (y : FreeRing (Words.Sym G F)) (W : Lat Λ) : ℝ :=
  R.gauge L.levels (.range' k n) y (W.ops (σ.rings (.Ico k (k + n))).tame (σ.restrictedSymbolValue (.Ico k (k + n)) T))

omit [Serves K F] in
theorem acts_sup_ring (σ : Setup Λ L) (s T g) : Acts Λ (Finset.sup s σ.ring) (σ.restrictedSymbolValue s T g) := by
  obtain g | _ | _ | _ := g <;> simp only [Setup.restrictedSymbolValue] <;> try exact .inl (zero_mem _)
  split_ifs with i
  exacts [σ.mem i.2, .inl (zero_mem _)]

omit [Serves K F] in
theorem commute_arr_of_tag_ne_zero (σ : Setup Λ L) (s T m g) (ne : L.levels.tag m g ≠ 0) (a) : Commute (σ.restrictedSymbolValue s T g) (σ.restrictedSymbolValue s T (L.levels.arr m a)) := by
  obtain g | _ | _ | _ := g <;> simp only [Setup.restrictedSymbolValue, Layout.levels_arr, Commute.zero_left]
  split_ifs <;> simp [σ.comm m g ne a]

variable (r D₀ s c C n η) in
def Ready (σ : Setup X.degrees L) (R : Rule Arr B) : Prop := R.Bounded C ∧ ∃ 𝓕 ≥ X.means r D₀ s, Lat.Closed 𝓕 ∧ ∀ᶠ W in 𝓕, σ.Simple R η c C n W

variable (c C n η u) in
structure Joined (ρ : Reference S r D₀) (σ₀ : Setup ρ.cross.degrees L) (σ : Setup X.degrees L) (R₀ R : Rule Arr B) : Prop where
  pos : 0 < η
  ring : σ₀.ring = σ.ring
  x : σ₀.J = σ.J ∧ {g | ∀ m a, g ≠ L.arr m a}.EqOn σ₀.x σ.x
  reaches : ∃ e Γ γ, ρ.Reaches X Γ (S.dot e f) u ∧ X.Carries Γ e ∧ X.Equation γ
  ties : ∃ s : ℝ≥0, (4 ≤ s ∧ ρ.rows.u ≤ s * u) ∧ Ready r n D₀ η s c C σ₀ R₀ ∧ Ready r n D₀ η s c C σ R ∧
    ∀ᶠ k in atTop, ∃ 𝓐, Bounded σ₀.frame (FreeRing.lift σ₀.arrow '' 𝓐) ρ.cross.degrees ∧ 𝓐.EqOn (FreeRing.lift σ₀.arrow) (FreeRing.lift σ.arrow) ∧
      ∀ᶠ j in atTop, ∀ᶠ m in atTop, ∀ (W₀ : ρ.cross.Mean r k j D₀ s) (W : X.Mean r k m D₀ s),
      letI Z₀ := W₀.lat.ops σ₀.tame σ₀.arrow; letI Z := W.lat.ops σ.tame σ.arrow; R₀.PreserveApproximateGraphs R 𝓐 C η (R₀.len Z₀) (R.len Z) Z₀.type Z.type

abbrev onSheets (σ : Setup Λ L) (R : Rule Arr B) (k n : ℕ) (T : Set G) (y) (B : Sheet S r D₀) :=
  gaugeOf ((Finset.Ico k (k + n)).sup σ.ring) B.φ R L.levels (.range' k n) y (σ.restrictedSymbolValue (.Ico k (k + n)) T)

theorem isGauge_sheets (σ : Setup Λ L) (R : Rule Arr B) (k n T y) (W : Sheet S r D₀) :
    IsGauge Λ ((Finset.Ico k (k + n)).sup σ.ring) W.φ (R.C ^ (List.range' k n).length) (onSheets σ R k n T y W) := isGauge R _ y (acts_sup_ring σ _ T) (commute_arr_of_tag_ne_zero σ _ T)

theorem onSheets_mono (σ : Setup Λ L) (R : Rule Arr B) (k n T y z) : onSheets (S := S) (r := r) (D₀ := D₀) σ R k n T y ≤ onSheets σ R k n T (y * z) := fun W Z Z' => by
  unfold onSheets gaugeOf
  split_ifs with h
  · obtain ⟨_, Y, -, e⟩ := R.exists_word ((wordPair h).valid (ω := (W.φ <| σ.restrictedSymbolValue (.Ico k (k + n)) T ·)) fun m g ne a => (commute_arr_of_tag_ne_zero σ _ T m g ne a).map W.φ) (.range' k n)
    rw [Rule.gauge, Rule.gauge, ← e, Y.type_image (y := y), Y.type_image (y := y * z), map_mul]
    exact sub_le_sub_left (Y.space.dim_mono (LinearMap.range_comp_le_range ..)) _
  · rfl

theorem type_keep (R : Rule Arr B) (l : List ℕ) {V} {Y : Ops G V} (h : ∀ g ∉ T, Y.op g = 0 ∨ ∃ m ∈ l, L.tag m g = 0) (p : System G) : R.type L l Y (p.subst (keep T)) = R.type L l Y p := by
  induction l generalizing V with
  | nil => exact (Y.type_mask p).symm.trans (congrArg (Ops.type ⟨Y.space, ·⟩ p) (funext fun g => Set.indicator_apply_eq_self.2 fun no => (h g no).resolve_right nofun))
  | cons m l k =>
    refine k fun g no => ?_
    obtain z | ⟨_, _ | ⟨_, i⟩, z⟩ := h g no
    exacts [.inl (by simp [z]), .inl (by simp [z]), .inr ⟨_, i, z⟩]

theorem onSheets_keep (σ : Setup Λ L) (R : Rule Arr B) (y) :
    onSheets (S := S) (r := r) (D₀ := D₀) σ R k n T (keep (.op '' {g | ∀ m a, g ≠ L.arr m a}) y) = onSheets σ R k n T y := by
  funext W Z Z'
  refine dite_congr rfl (fun h => ?_) fun _ => rfl
  rw [Rule.gauge, Rule.gauge, ← System.subst_image, type_keep]
  rintro (g | _ | _ | _) no <;> try (left; simp only [Setup.restrictedSymbolValue, map_zero, Pair.act_zero]; done)
  obtain ⟨m, a, rfl⟩ : ∃ m a, g = L.arr m a := by simpa using no
  by_cases i : m ∈ Finset.Ico k (k + n)
  exacts [.inr ⟨m, by simpa using i, (L.tag_arrow ..).trans (ite_eq_left rfl)⟩, .inl (by simp only [Setup.restrictedSymbolValue, Layout.within_arr_iff_mem, i, and_false, ite_false, map_zero, Pair.act_zero])]

theorem exists_bounds [Algebra ℚ F] (pos : 0 < (c : ℝ)) (C : ℝ≥0) (k n : ℕ) (y) : ∃ E : ℝ≥0, ∀ ⦃P⦄ ⦃S : Surface K F P⦄ ⦃r D₀ f η u R₀ R T⦄ ⦃ρ : Reference S r D₀⦄ ⦃X : Cross S f⦄ ⦃σ₀⦄
    ⦃σ : Setup X.degrees L⦄, Joined (k + n) η u c C ρ σ₀ σ R₀ R → L.arrows (.range' k n) ⊆ T → letI d := ρ.density u (onSheets σ₀ R₀ k n T y ρ.sheet)
      X.Lower (r := r) (D₀ := D₀) (d - E * η) (onSheets σ R k n T y) ∧ X.Upper (r := r) (D₀ := D₀) (d + E * η) (onSheets σ R k n T y) := by
  obtain ⟨⟨E, density⟩, D, repeats⟩ := And.intro (exists_density (Arr := Arr) (B := B) pos C k n (keep_mem (S := .op '' {g | ∀ m a, g ≠ L.arr m a}) y))
    (Setup.exists_repeats (G := G) (A := Arr) (B := B) pos C k n)
  refine ⟨E * (D + 1), fun P S r D₀ f η u R₀ R T ρ X σ₀ σ ⟨η0, ring, x, ⟨e, Γ, γ, reach, carries, eq⟩, s, big, ⟨b₀, _, l₀, c₀, s₀⟩, ⟨b, _, l, c₁, s₁⟩, ties⟩ arr => ?_⟩
  have more : D * η ≤ (D + 1) * η := by linarith
  have rep₀ := l₀ (repeats b₀ c₀ arr more s₀)
  have acts₀ := acts_sup_ring σ₀ (.Ico k (k + n)) T
  generalize (σ₀.rings (.Ico k (k + n))).tame = tame₀ at rep₀
  revert tame₀ acts₀
  rw [← onSheets_keep σ₀, ← onSheets_keep σ, onSheets, ring, NNReal.coe_mul, mul_assoc]
  refine fun acts₀ tame₀ rep₀ => density (η := (D + 1) * η) tame₀ (σ.rings _).tame reach carries eq big (by positivity) acts₀ (acts_sup_ring σ _ T)
    (Set.forall_mem_image.2 fun g i => by simp only [Setup.restrictedSymbolValue, x.2 i]) (commute_arr_of_tag_ne_zero σ₀ _ T) (commute_arr_of_tag_ne_zero σ _ T) rep₀
    (l (repeats b c₁ arr more s₁)) (ties.mono fun _ ⟨𝓐, bounded, agree, h⟩ => ⟨𝓐, fun j i => ?_, h.mono fun _ h => h.mono fun _ h W₀ W => ?_⟩)
  · have e {Λ : Degrees K F} (σ : Setup Λ L) : (FreeRing.lift (σ.restrictedSymbolValue (.Ico k (k + n)) T)).comp (FreeRing.map (L.levels.arr j)) = (moveHom (σ.J j)).comp (FreeRing.lift σ.arrow) :=
      FreeRing.hom_ext fun a => by simp [Setup.restrictedSymbolValue, arr ⟨j, by simpa using i, a, rfl⟩, Finset.mem_Ico.1 i, σ.arr]
    refine ⟨bounded.mono fun d sub => ?_, Set.forall_mem_image.2 fun z m => by
      rw [← RingHom.comp_apply, ← RingHom.comp_apply, e, e, x.1]; exact congrArg (moveHom _) (agree m)⟩
    rintro _ ⟨_, ⟨z, m, rfl⟩, rfl⟩
    rw [← RingHom.comp_apply, e]
    refine (AddSubgroup.closure_le (.comap (moveHom (σ₀.J j)).toAddMonoidHom (.closure _))).2 ?_ (sub ⟨z, m, rfl⟩)
    rintro _ ⟨a, p, b, q, rfl⟩
    exact AddSubgroup.subset_closure ⟨_, Finset.le_sup (f := σ.ring) i (ring ▸ σ₀.moved j a p), moveHom (σ₀.J j) b, ρ.cross.degrees.copy _ q, ((moveHom _).map_mul a b).symm⟩
  · intro _ _ _ _ _ _ _ _ _ t v w p a b x y sub tie
    obtain ⟨V, Y, Y', U, a, b, x, y, tie⟩ := h W₀ W v w p a b x y sub tie
    exact ⟨V, Y, Y', U, a, b, x, y, tie.mono le_rfl (by linarith [show 0 ≤ t * (D * η) by positivity])⟩

theorem corank_eq (σ : Setup Λ L) (R : Rule Arr B) (y) {W : Lat Λ} (B : Rows S r D₀ (space W.V W.φ)) : corank σ R k n T y W = onSheets σ R k n T y (Cross.sheet B) W.hi W.lo :=
  gauge_pair R _ _ y _ rfl rfl

theorem exists_adds [Algebra ℚ F] (pos : 0 < (c : ℝ)) (C : ℝ≥0) (k n : ℕ) (y) : ∃ E : ℝ≥0, ∀ ⦃P⦄ ⦃S : Surface K F P⦄ ⦃r D₀ f η u R₀ R T⦄ ⦃ρ : Reference S r D₀⦄ ⦃X : Cross S f⦄ ⦃σ₀⦄
    ⦃σ : Setup X.degrees L⦄, Joined (k + n) η u c C ρ σ₀ σ R₀ R → L.arrows (.range' k n) ⊆ T → ∀ a, ∀ᶠ W : Lat X.degrees in X.boxed r D₀ a, ∀ ⦃Z⦄ (z : W.Between Z),
      corank σ R k n T y z.sub + corank σ R k n T y z.quot ≤ corank σ R k n T y W + E * η * a := by
  obtain ⟨E, bounds⟩ := exists_bounds (K := K) (L := L) pos C k n y
  refine ⟨2 * E + 1, fun P S r D₀ f η u R₀ R T ρ X σ₀ σ h arr a => Cross.eventually_boxed.2 ?_⟩
  obtain ⟨lo, hi⟩ := bounds h arr
  have := h.pos
  refine (eventually_atTop.1 (Cross.sandwich (σ.rings _).tame (isGauge_sheets σ R k n T y) (isGauge_sheets σ R k n T y) hi lo le_rfl h.pos)).imp fun _ all W B G b m l area inside Z z => ?_
  rw [corank_eq σ R y B, corank_eq σ R y (W := z.sub) B, corank_eq σ R y (W := z.quot) B, show z.sub.hi = Z from z.iSup_eq, ← sub_le_iff_le_add']
  exact (all b l inside z).trans (by grw [← area]; push_cast; linarith)

theorem exists_among [Algebra ℚ F] (pos : 0 < (c : ℝ)) (C : ℝ≥0) (k n : ℕ) (y z) : ∃ E : ℝ≥0, ∀ ⦃P⦄ ⦃S : Surface K F P⦄ ⦃r D₀ f η u R₀ R T⦄ ⦃ρ : Reference S r D₀⦄ ⦃X : Cross S f⦄ ⦃σ₀⦄
    ⦃σ : Setup X.degrees L⦄, Joined (k + n) η u c C ρ σ₀ σ R₀ R → Joined (k + n) η ρ.rows.u c C ρ σ₀ σ₀ R₀ R₀ → L.arrows (.range' k n) ⊆ T → ∀ a, ∃ N,
    ∀ᶠ W in X.boxed r D₀ a, ∀ ⦃W₀ : Lat ρ.cross.degrees⦄ (B : Rows S r D₀ (space W₀.V W₀.φ)), ∀ D ∈ ρ.cross.flat, ∀ b ≥ N, ∀ m ≥ b,
      W₀.hi = ρ.cross.top (Cross.sheet B) D → W₀.lo = ρ.cross.bot (Cross.sheet B) b m D → corank σ R k n T (y * z) W - corank σ R k n T y W ≤
        a * (ρ.rows.u / u * ((corank σ₀ R₀ k n T (y * z) W₀ - corank σ₀ R₀ k n T y W₀) / (b * (m * B.u)) + E * η) + E * η) := by
  obtain ⟨⟨E, first⟩, E', second⟩ := And.intro (exists_bounds (K := K) (L := L) pos C k n y) (exists_bounds (K := K) (L := L) pos C k n (y * z))
  refine ⟨E + E' + 1, fun P S r D₀ f η u R₀ R T ρ X σ₀ σ h h₀ arr a => ?_⟩
  have η0 := h.pos
  have u0 : 0 < u := let ⟨_, _, _, k, _⟩ := h.reaches; k.pos
  have u1 := ρ.rows.pos
  have zero : onSheets (S := S) (r := r) (D₀ := D₀) σ₀ R₀ k n T 1 = 0 := by funext _ _ _; exact dite_eq_right_iff.2 fun _ => sub_self _
  obtain ⟨N, reference⟩ := eventually_atTop.1 (((second h₀ arr).1.and (Cross.sandwich (ρ' := 0) (σ₀.rings _).tame (isGauge_sheets σ₀ R₀ k n T y) (isGauge_sheets σ₀ R₀ k n T 1)
    (first h₀ arr).2 (.of_forall fun _ _ _ W _ _ => (zero_mul _).trans_le ((isGauge_sheets σ₀ R₀ k n T 1 W).mem _ _).1)
    (one_mul y ▸ onSheets_mono σ₀ R₀ k n T 1 y) η0)).and (eventually_gt_atTop 0))
  refine ⟨N, Cross.eventually_boxed.2 <| (eventually_atTop.1 (Cross.sandwich (σ.rings _).tame (isGauge_sheets σ R k n T (y * z)) (isGauge_sheets σ R k n T y) (second h arr).2
    (first h arr).1 (onSheets_mono σ R k n T y z) η0)).imp fun _ all W B _ b m l area inside W₀ B₀ D flat b₀ big m₀ long hi lo => ?_⟩
  obtain ⟨⟨lower, upper⟩, b0⟩ := reference b₀ big
  have m0 : 0 < m₀ := by omega
  have v0 := B₀.pos
  replace upper := upper (B := B₀) ⟨flat, long, Gauge.eq_zero _ hi.le, Gauge.eq_zero _ lo.ge⟩ W₀.between_hi
  replace lower := lower m₀ long (Cross.sheet B₀) D flat
  replace all := all b l inside W.between_hi
  have nonneg := sub_nonneg.2 (onSheets_mono σ₀ R₀ k n T y z (Cross.sheet B₀) W₀.hi W₀.lo)
  have x := ((isGauge_sheets σ₀ R₀ k n T y (Cross.sheet B₀)).mem W₀.hi W₀.hi).1
  have x' := ((isGauge_sheets σ R k n T (y * z) (Cross.sheet B)).mem W.hi W.hi).1
  rw [← hi, ← lo] at lower
  rw [zero, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply] at upper
  rw [corank_eq σ R _ B, corank_eq σ R _ B, corank_eq σ₀ R₀ _ B₀, corank_eq σ₀ R₀ _ B₀]
  have scale (q) : ρ.density u q = ρ.rows.u / u * ρ.density ρ.rows.u q := by unfold Reference.density; field_simp
  rw [scale, scale] at all
  have := B.pos
  grw [← area, ← (le_div_iff₀ (show 0 < b₀ * (m₀ * B₀.u) by positivity) (a := ρ.density ρ.rows.u (onSheets σ₀ R₀ k n T (y * z) ρ.sheet) -
    ρ.density ρ.rows.u (onSheets σ₀ R₀ k n T y ρ.sheet) - (E + E' + 1) * η)).2]
  · push_cast; linarith only [all, x']
  · linarith only [upper, lower, x]

theorem density_eq {Q} (X : Case K F Arr B J I E Q) (count b part n) {U y} (m : y ∈ Orders.polys (Orders.gens .univ False U)) :
    X.density count b part n y = corank (X.F.setup J b part) X.R 0 n (Letters.late 0 ∅) (FreeRing.map (.op <| .own ·) y) X.P / X.len := by
  have e : X.P.ops ((X.F.setup J b part).rings (.Ico 0 (0 + n))).tame ((X.F.setup J b part).restrictedSymbolValue (.Ico 0 (0 + n)) (Letters.late 0 ∅)) =
      ((X.cube count b part).word (.Ico 0 (0 + n))).mask (.op '' Letters.late 0 ∅) := congrArg (Ops.mk _) <| funext fun g =>
    (congrArg ((X.cube count b part).pair _).act (congrFun ((X.wild b part count).indicator_cube_op_eq _ fun g i => by split; exacts [i.elim, rfl]) g)).symm.trans
      (congrFun (Set.indicator_comp_of_zero Pair.act_zero) g).symm
  have arr : (layout part).levels.arrows (.range' 0 n) ⊆ (.op '' Letters.late 0 ∅ : Set (Words.Sym (Name K F Arr J I E) F)) := fun _ ⟨m, _, a, e⟩ => ⟨.arr m a, m.zero_le, e⟩
  have maps : Set.MapsTo (.op <| .own ·) (Orders.gens .univ False U) (.op '' Letters.late 0 ∅ : Set (Words.Sym (Name K F Arr J I E) F)) := fun g i =>
    ⟨.own g, by obtain _ | _ | _ := g <;> simp_all [Letters.late, Nominal.lies], rfl⟩
  rw [corank, e, Rule.gauge, X.R.type_mask (Cube.valid_word _ _) arr, X.R.type_mask (Cube.valid_word _ _) arr, System.subst_image, System.subst_image, map_one,
    keep_eq (Orders.map_mem m maps), zero_add, ← Finset.range_eq_Ico, ← List.range_eq_range']
  rfl

end FormsAsCovers.Summit.Far.Boxes
