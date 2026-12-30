import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.LevelFiltrationData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.TorusHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.RowHypotheses

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Supply
open Filter GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit _root_.FormsAsCovers.Summit.Main Diagonal
open Grand.Variety hiding Term
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open scoped NNReal

variable {G : Given} {C : Choices G} {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → FormsAsCovers.Cover.Model.Special G.n) → P → P} {c : P → Chain (Graph.base G.n)} {atlas : C.chained.counted.Atlas}
  {small : C.target.square.full.source.Small} {R : Seeded C.o ι C.𝓖 X X₀ turn c} {H Z : P → ℝ} (S : R.Stands atlas small)

theorem large_majorant : IsLarge (majorant : P → ℝ) := ⟨1, one_pos, (one_smul ..).ge⟩

theorem area_le {K F Q : Type} [OpField K] [OpField F] [Consts K F] {V : Boxes.Surface K F Q} {D₀ : V.Offset} {v u O} (fits : D₀.Fits v u) (mem : O ∈ V.cone) (pos : 0 < V.dot O O) (s : ℕ) :
    s ^ 2 * u ≤ 2 / V.dot O O * v (s • O) := by
  grw [← (fits.2 _ (nsmul_mem mem s)).1, map_nsmul (V.dot _), V.comm (s • O), map_nsmul (V.dot O), nsmul_eq_mul, nsmul_eq_mul]; exact le_of_eq (by field_simp)

section
variable {Q E : Type} [Graph.Meets 1 Q] [AddCommGroup E] [Module ℚ E] {Ω : Submodule ℚ E} {X₁ : Summit.Model Q 2} {T : Steady.Strip Ω} {τ : Torus E X₁} {F : Steady.Foot T τ} {Y : X₁.Over}
  (ℓ : Lined ι X₀ X) (π : Boxes.Link (Wild.Base.surface Y ⊤) X) {μ : Torus E X} {𝓑 : Diagonal.Base X}

def HasProducts {wide β F₀ t} {κ : Diagonal.Kernel 𝓑 wide β F₀} (f : Subquotient₃.ScaledKernel κ t) : Prop := ∀ {J : Type} [Fintype J] {H M τ₀} {A : J → P₀ → ℝ} {τ : J → ℝ}, IsConvex H ∧ IsConvex M →
  IsLarge H ∧ IsLarge M → 0 ≤ τ₀ ∧ Second.HasRoom (ℓ.up M τ₀) H → (∀ j, IsConvex (A j) ∧ 0 ≤ A j ∧ 0 ≤ τ j) → ∃ s ≥ (0 : ℝ), ∀ D₀ : (Wild.Base.surface Y ⊤).Offset, ∃ (𝓔 : _) (rank : J → ℝ≥0),
    ∀ (j) {N : Native X} {Γ ρ a b u} (K : N.Limit) [Boxes.Faithful K] (L : (Second.native f K.host).Limit) [Boxes.Faithful L], Boxes.IsFree N Γ ρ → IsConvex a → IsLarge a → Second.HasRoom b H →
      Second.IsFinite (A := K.host) f (K.hull (Γ a) b) → D₀.Fits (X.vol <| a + b + ℓ.up 0 (τ₀ + τ j) + π.pull ·) u →
      ∃ B : Boxes.Rows (Wild.Base.surface Y ⊤) d 𝓔 (Boxes.space ⟨L.R⟩ (L.w.comp π.j)),
        B.row = (L.hull (Second.cover f K.host (t • ℓ.up M τ₀) (K.hull (Γ a) b)) <| ℓ.up (A j + s • M) (τ j) + π.pull ·) ∧ B.u = rank j * (ρ * u)

variable {ℓ π}

set_option maxHeartbeats 600000 in
theorem Ground.exists_bundles {ν C₀} (ground : Ground F π μ H Z (ℓ.up 0 1) 𝓑 ν C₀) (ends : ℓ.up 0 1 ∈ 𝓑.cone) (area : ∃ O, IsConvex O ∧ 0 < (Wild.Base.surface Y ⊤).dot O O)
    (fits : ∀ g, X₀.IsBig g → ∃ D₀ : (Wild.Base.surface Y ⊤).Offset, ∀ K > 0, ∃ u, D₀.Fits (fun D => X.vol (ℓ.up g K + π.pull D)) u) (big : ∀ D ∈ 𝓑.cone, ∃ n : ℕ, D ≤ n • Z) (c₁ c₃ : ℕ) {δ}
    (narrow : δ ∈ Set.Ioc 0 1) {j : ℕ → ℕ} (deep : ∀ n, F.K ≤ j n) : ∃ p : LevelParameters₂ F π μ 𝓑 H Z (ℓ.up 0 1) c₁ c₃ δ j,
      ∀ {wide β F₀ t} {κ : Diagonal.Kernel 𝓑 wide β F₀} (f : Subquotient₃.ScaledKernel κ t), KernelExchangeHypotheses f → HasProducts ℓ π f → HasBundles π H Z f p.a p.b := by
  obtain ⟨cv, large⟩ := ground.slow; have mem := ground.mem.1; have Z0 := ground.nonneg mem; have H0 := large.nonneg
  obtain ⟨A, k, cA, lA, le⟩ : ∃ (A : _) (k : ℕ), IsConvex A ∧ IsLarge A ∧ H ≤ ℓ.up A k := by
    obtain ⟨A, k, cA, le⟩ := ℓ.exists_up cv
    obtain ⟨x, x0, top⟩ := ((eventually_gt_atTop 0).and (large_majorant.eventually_le cA)).exists
    exact ⟨_, k, isConvex_smul Divisors.majorant_mem x, Second.large_smul x0 large_majorant, le.trans (ℓ.up_mono top le_rfl)⟩
  have lin (x y : ℝ) : ℓ.up (x • A) y = x • ℓ.up A 0 + y • ℓ.up 0 1 := by ext; simp [Lined.up]
  have one (y : ℝ) := one_smul ℝ A ▸ lin 1 y
  obtain ⟨⟨a, fibre⟩, e, lines⟩ := And.intro (tendsto_natCast_atTop_atTop.eventually (large.eventually_le (ℓ.up_convex cA le_rfl))).exists (big _ ends)
  have key (x y : ℝ) (x0 : 0 ≤ x) (y0 : 0 ≤ y) : ∃ n : ℕ, ∀ s : ℕ, ∀ z ≤ s * y, ℓ.up (x • A) z ≤ n • (H + s • Z) := ⟨⌈x * a + y * e⌉₊, fun s z l => by
    grw [ℓ.up_mono le_rfl l, lin, fibre, lines, ← Nat.cast_smul_eq_nsmul ℝ ⌈_⌉₊, ← smul_le_smul_of_nonneg_right (Nat.le_ceil _) (add_nonneg H0 (nsmul_nonneg Z0 s))]
    exact (le_add_of_nonneg_right (add_nonneg (smul_nonneg (by positivity : 0 ≤ y * e) H0) (smul_nonneg (by positivity : 0 ≤ x * a * s) Z0))).trans_eq (by module)⟩
  have times {s : ℕ} (p : 0 < s) {x y : ℝ} (y0 : 0 ≤ y) : s * x + y ≤ s * (x + y) := by nlinarith only [(Nat.one_le_cast (α := ℝ)).2 p, y0]
  let w : ℝ := (c₁ + 2) * (k + C₀ + 1)
  obtain ⟨c₂, below⟩ := key (c₁ + 2 + 1) (w + k) (by positivity) (by positivity)
  obtain ⟨p, first, second⟩ := ground.exists_level_filtration_data (c₁ := c₁) (c₂ := c₂) (a := fun s => ℓ.up ((c₁ + 2 : ℝ) • A) (s * w)) c₃ big narrow deep ⟨ℓ.up_convex cA k.cast_nonneg, le, fun s pos =>
    ⟨ℓ.up_convex (isConvex_smul cA _) (by positivity), by
      grw [le, one, ← ℓ.up_mono le_rfl (show (c₁ + 2) * (s * C₀ + k) ≤ s * w by grw [times pos k.cast_nonneg]; simp only [w]; nlinarith only [(by positivity : (0 : ℝ) ≤ s * (c₁ + 2))]), lin]
      exact le_of_eq (by module), le_of_eq_of_le (by rw [ℓ.up_add, add_smul _ 1, one_smul]) (below s _ (times pos k.cast_nonneg))⟩⟩
  refine ⟨p, @fun _ _ _ t _ f trades rows D cD => ?_⟩; rw [first, second]
  have t0 := trades.pos
  have cU := ℓ.up_convex cA k.cast_nonneg; have lU := large_mono large le
  have scale (x : ℝ) : ℓ.up (x • A) (x * k) = x • ℓ.up A k := by rw [lin, one k]; module
  obtain ⟨x, x0, high⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop t0).eventually (lU.eventually_le cD))).exists
  refine ⟨(t : ℝ) • ℓ.up (x • A) (x * k), by rwa [scale, smul_smul], scale x ▸ isConvex_smul (isConvex_smul cU x) t, fun J _ lv => ?_⟩
  obtain ⟨y, y0, rows⟩ := rows (H := ℓ.up A k) (M := x • A) (τ₀ := x * k) (A := fun j => (1 + lv j : ℝ) • A) (τ := fun j => (1 + lv j) * k) ⟨cU, isConvex_smul cA x⟩
    ⟨lU, Second.large_smul x0 lA⟩ ⟨by positivity, scale x ▸ Second.hasRoom x0⟩ fun j => ⟨isConvex_smul cA _, smul_nonneg (by positivity) lA.nonneg, by positivity⟩
  obtain ⟨D₀, fits⟩ := fits ((c₁ + 2 + 1 : ℝ) • A) ((Second.large_smul (by positivity) lA).isBig (isConvex_smul cA _) le_rfl)
  obtain ⟨⟨𝓔, rank, rows⟩, O, cO, area⟩ := And.intro (rows D₀) area
  obtain ⟨o, over'⟩ := ground.exists_le cO
  choose n less using fun j => key (c₁ + 2 + 1) (w + (k + (x * k + (1 + lv j) * k))) (by positivity) (by positivity)
  refine ⟨𝓔, ℓ.up A k, ℓ.up (A + y • x • A) k, fun j => ⟨rank j * (2 / (Wild.Base.surface Y ⊤).dot O O * (n j + o) ^ d), by positivity⟩,
    ⟨le, cU, ℓ.up_convex (isConvex_add₂ cA (isConvex_smul (isConvex_smul cA x) y)) k.cast_nonneg, large_mono lU (ℓ.up_mono (le_add_of_nonneg_right (smul_nonneg y0 (smul_nonneg x0.le lA.nonneg))) le_rfl)⟩,
    fun s s0 j N Γ ρ M _ L _ free => ?_⟩
  obtain ⟨u, fits⟩ := fits (s * w + (k + (x * k + (1 + lv j) * k))) (by positivity)
  have ca := ℓ.up_convex (isConvex_smul cA (c₁ + 2)) (by positivity : 0 ≤ s * w)
  obtain ⟨B, row, eq⟩ := rows j (b := ℓ.up A k) (u := u) M L free ca (large_mono lU (ℓ.up_mono (le_smul_of_one_le_left lA.nonneg (by linarith [c₁.cast_nonneg (α := ℝ)]))
      (by simp only [w]; norm_cast; nlinarith [Nat.mul_le_mul s0 (Nat.le_mul_of_pos_left (k + C₀ + 1) (c₁ + 1).succ_pos)])))
    (by simpa using Second.hasRoom (H := ℓ.up A k) one_pos) (trades.finite (hasHulls M free ca le_rfl) cU)
    (by simpa only [ℓ.up_add, add_smul _ (1 : ℝ), one_smul, add_zero, add_assoc (s * w)] using fits)
  refine ⟨B, ?_, fun D => (congrFun row D).trans (congrArg _ ?_)⟩; swap
  · rw [← scale, ℓ.up_add]; exact congrArg₂ (ℓ.up · · + _) (by module) (by ring)
  have ch := isConvex_add₂ cv (isConvex_nsmul (𝓑.convex mem) s); have := free.pos
  have bound := ((Free.vol_mono (X := X) (isConvex_add₂ (ℓ.up_convex (isConvex_smul cA (c₁ + 2 + 1)) (by positivity : 0 ≤ s * w + (k + (x * k + (1 + lv j) * k)))) (π.convex (isConvex_nsmul cO s)))
    (isConvex_smul ch (n j + o)) (by
      grw [less j s _ (times s0 (by positivity)), map_nsmul, over']; exact (le_add_of_nonneg_right (nsmul_nonneg H0 o)).trans_eq (by module)))).trans_eq (X.vol_smul ch (by positivity))
  rw [eq]; exact le_of_eq_of_le (show (s : ℝ) ^ 2 * (rank j * (ρ * u)) = rank j * ρ * (s ^ 2 * u) by ring)
    ((mul_le_mul_of_nonneg_left ((area_le fits cO area s).trans (mul_le_mul_of_nonneg_left bound (by positivity))) (by positivity)).trans_eq (by simp only [NNReal.toReal]; ring))

end

set_option maxHeartbeats 400000 in
theorem exists_hasBundles {T : Steady.Strip (linearExponents atlas small)} {F : Steady.Foot T (torusOf atlas)} (flat : Boxes.Flattens F.A) (mul : R.along.Multiplies) (slow : IsConvex H ∧ IsLarge H)
    (mem : Z ∈ R.map.base.cone) (big : ∀ D ∈ R.map.base.cone, ∃ n : ℕ, D ≤ n • Z) (size : ∃ x : ℝ, R.size ≤ x • Z) (c₁ c₃ : ℕ) {δ} (narrow : δ ∈ Set.Ioc 0 1) {j : ℕ → ℕ} (deep : ∀ n, F.K ≤ j n) :
    ∃ p : LevelParameters₂ F (S.link ⊤) (torus S) R.map.base H Z (R.along.up 0 1) c₁ c₃ δ j, ∀ {V} (K : R.Thin V) {t : ℚ} (pos : 0 < t), HasBundles (S.link ⊤) H Z (K.flowed pos) p.a p.b := by
  obtain ⟨ν, C₀, ground⟩ := exists_ground S flat slow mem size
  refine (ground.exists_bundles (ℓ := R.along.toLined) (Second.lines_mem zero_le_one)
    ⟨_, atlas.model.isBig_first.1, (div_pos_iff_of_pos_right two_pos).1 (atlas.model.isBig_first.3.trans_eq (Wild.Base.volume_eq _))⟩
    (fun g big => (S.exists_fits ⊤ mul fun _ : Unit => big).imp fun _ h => h ()) big c₁ c₃ narrow deep).imp fun p h _ K t pos => h _ (exchange_hypotheses K pos) fun cv large room each => ?_
  obtain ⟨y, rows, y0⟩ := ((Second.frequently_rows S K pos cv large room each).and_eventually (eventually_ge_atTop 0)).exists
  exact ⟨y, y0, fun D₀ => (rows D₀).imp fun _ h => ⟨fun _ => ENNReal.toNNReal _, h.2⟩⟩

end FormsAsCovers.Summit.Far.Supply
