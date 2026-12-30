import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.SlopeInduction

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (Close)
open Submodule (span subset_span span_le mem_sup mem_sup_left mem_sup_right)
open scoped Pointwise ENNReal

namespace Seeds

theorem exists_saturate {α : Type} [Nonempty α] {p : ℕ → ℕ → α → Prop} (h : ∀ n, ∀ᶠ m in late, ∃ x, ∀ k ≤ n, p k m x) : ∃ x : ℕ → α, ∀ k, ∀ᶠ m in late, p k m (x m) := by
  obtain ⟨J, top, h⟩ := Tests.Tower.exists_slow (F := fun m n => ∃ x, ∀ k < n, p k m x) (by simp) fun n => (h n).mono fun _ h => h.imp fun _ h k l => h k l.le
  choose x h using h
  exact ⟨x, fun k => (top.eventually_gt_atTop k).mono (h · k)⟩

variable {K L F : Type} [OpField K] [OpField L] [OpField F] [Consts K F] [Consts L F] [Serves K F] {V : Set F} {δ θ r r' Λ : ℝ}

theorem HasFewFunctions.exists_part (le : range (emb K F) ⊆ range (emb L F)) (h : HasFewFunctions L θ r V) (f : V.Finite) (no : ¬HasFewFunctions L δ r' V) (Λ0 : 0 < Λ) (p : 0 < θ) (l : r / Λ + 2 * θ ≤ δ) :
    ∃ T : Set F, T.Finite ∧ T ⊆ span Kᵐᵒᵖ V ∧ HasFewFunctions K 0 (r + Λ * (θ + θ)) T ∧ ¬HasFewFunctions L θ (r' - Λ * (θ + θ)) T := by
  obtain ⟨j, e⟩ := exists_lift (emb L F) (emb K F) fun a => le ⟨a, rfl⟩
  let _ : Consts K L := ⟨j⟩
  have : Serves K L := ⟨fun g T x c k => (Serves.out (K := K) g T (emb L F <| x ·) c k).imp fun _ h =>
    ⟨h.1, h.2.1, fun n => (emb L F).injective (by simpa [show emb K L = j from rfl, e, map_smul] using h.2.2 n)⟩⟩
  obtain ⟨y, s, s0, rank, lt⟩ := exists_of_excess_lt (lt_add_of_pos_right (excess L Λ V ∅) p)
  have best : cost L Λ V y ≤ excess L Λ V ∅ + θ := by
    grw [cost, (div_le_iff₀' Λ0).2 (ENNReal.toReal_le_of_le_ofReal (by positivity) (by simpa using rank : _ ≤ ENNReal.ofReal (Λ * s))), lt]
  have up := cost_Rk_span_ideal_le_of_few Λ0 f le_rfl best h
  lift V to Finset F using f
  obtain ⟨c, sum, low⟩ := exists_complement (K := K) (F := L) (ideal L y).mkQ V
  have quot (A : Set F) : Rk (span Lᵐᵒᵖ ((ideal L y).mkQ '' A)) ⊥ = Rk (span Lᵐᵒᵖ A) (ideal L y) := by rw [← Submodule.map_span, Rk.map_bot, Submodule.ker_mkQ]
  rw [quot] at sum
  replace low := low.trans_eq (.trans (by simp only [image_image, ← e]; rfl) (quot ((fun a => a * emb K F (c a)) '' V)))
  have sub : (fun a => a * emb K F (c a)) '' V ⊆ span Kᵐᵒᵖ (V : Set F) := image_subset_iff.2 fun a m => Submodule.smul_mem _ (MulOpposite.op (c a)) (subset_span m)
  have pos : 0 ≤ ∑ a ∈ V, ‖c a‖ := by positivity
  refine ⟨_, V.finite_toSet.image _, sub, ⟨by have := h.1; positivity, 0, by simp, le_trans ?_ up⟩, fun few => no (.weaken ⟨pos, y, le_rfl, sum.le⟩ ?_ ?_)⟩
  · obtain ⟨-, w, n, k⟩ := (HasFewFunctions.biUnion (K := K) (δ := 0) V fun a _ => ⟨norm_nonneg _, 0, norm_zero.le, Rk_smul_le (c a) a _⟩)
    obtain rfl : w = 0 := by simpa using n
    rwa [sum, image_eq_iUnion]
  · linarith [h.excess_le Λ0, show ‖y‖ ≤ cost L Λ V y from le_add_of_nonneg_left (by positivity)]
  have same : span Lᵐᵒᵖ ((fun a => a * emb K F (c a)) '' V ∪ V) = span _ V := (Submodule.span_union ..).trans (sup_eq_right.2 (span_le.2 fun _ m => span_tower le (sub m)))
  have := low.trans (cost_Rk_span_ideal_le_of_few (W := _ ∪ V) Λ0 (toFinite _) subset_union_left (by simpa only [cost, excess, same] using best) few)
  linarith [(ENNReal.ofReal_le_ofReal_iff (by have := few.1; positivity)).1 this]

end Seeds

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {D R : P → ℝ} {T : ∀ n, Val (X.E n) → ℝ} {ε δ θ γ C : ℝ} {N A : ℕ → Set X.F} {κ : ℕ → ℕ}

theorem _root_.FormsAsCovers.Summit.Model.isSystem_one (p : 0 < ε) : X.IsSystem ε 0 1 :=
  (X.chart 0).variety.one_mem_sections (sections_le_systems (X := X) (n := 0) .zero (eventually_isSystem _ p))

theorem _root_.FormsAsCovers.Summit.Model.IsSystem.narrow {N} (h : X.IsSystem ε (δ • X.first) N) (p : 0 ≤ δ) : X.IsSystem (ε + δ) 0 N :=
  ⟨h.1, h.2.weaken (by linarith) (smul_le_smul_of_nonneg_right (by linarith) X.first_nonneg) (le_of_eq (by module))⟩

namespace Fibration

variable (B : Fibration X)

theorem exists_dom (t : X.Near R T) (big : 0 < X.vol R) (c : IsConvex D) : ∃ C, ∀ ε > 0, ∀ᶠ V in X.systems D, ∀ᶠ i in iteratedPairUltrafilter,
    ∀ ⦃A δ r⦄, HasFewFunctions B.L δ r (tens (X.tailChartSectionSet T i) A) → HasFewFunctions B.L (2 * δ + ε) (C * r) (tens V A) := by
  obtain ⟨Q, q⟩ := X.exists_near c
  obtain ⟨s, large⟩ := exists_gt (4 * (X.vol (D + R) + 2) / (X.vol R / 2))
  rw [div_lt_iff₀ (half_pos big)] at large
  refine ⟨2 * s, fun ε p => ?_⟩
  obtain ⟨θ, z, l⟩ := exists_between (lt_min (by positivity : 0 < ε / 5) one_pos)
  rw [lt_min_iff] at l
  filter_upwards [systems_defect q t big z, systems_finite D] with V h f
  filter_upwards [h, (q.add t).eventually_few_tailChartSectionSet z, t.eventually_le_excess_tailChartSectionSet (half_pos big) (half_lt_self big) (ε := 1 / 4) (by simp)] with i h few rich A δ r k
  have κ0 := tailChartUnit_pos (X := X) i
  have fin (Q) : (X.tailChartSectionSet Q i).Finite := (X.chart i.1).variety.finite_pad ..
  obtain ⟨pos, y, ny, rank⟩ := ((few.of (.move odd (fin _))).close (.of_excess κ0.le h)).of (.comm (fin _) f)
  obtain ⟨u, fu, -, size, c, σ, -, unit, w, nw, cover⟩ := exists_unit_cover (s := s) (fin T) f finite_empty pos ((Rk.anti_right le_sup_right).trans rank)
    (mul_pos κ0 (half_pos big)) (by linarith) (by nlinarith) z
  obtain ⟨w₁, l₁, l₂, n₁⟩ := exists_ideal_sup X.k y (ev (emb X.k X.F c) * y)
  obtain ⟨w₂, l₃, l₄, n₂⟩ := exists_ideal_sup X.k w₁ w
  have under := (((Under.unit f unit).left (.comm f (finite_singleton σ))).left (.of_share (K := X.k) (y := w₂)
    (tens_subset.2 fun _ (e : _ = σ) x m => mem_of_eq_of_mem (congrArg (ev · * od x) e) <|
    sup_le (sup_le_sup_left ((sup_le l₁ l₂).trans l₃) _) (le_sup_of_le_right l₄) (cover x m)))).right (.comm ((fin T).union ((fin T).image _)) (fu.union finite_empty))
  rw [union_empty] at under
  refine (((size.up B.ground_le).tens ((k.union (k.of (.lmul (ev (emb X.k X.F c)) _))).of (.of_subset ?_))).under
    (((under.tens_right A).right (.assoc' ..)).up B.ground_le)).weaken (by linarith [rank_mul_le_right (ev (emb X.k X.F c)) y]) (by linarith)
  rw [← tens_lmul, tens, image_union, union_mul]; rfl

def _root_.FormsAsCovers.Summit.Diagonal.Seeds.Shapes (D : P → ℝ) (A : ℕ → Set X.F) : Prop := ∀ η > 0, ∀ᶠ m in late, Shaped η D (A m)

def _root_.FormsAsCovers.Summit.Diagonal.Seeds.Trims (δ : ℝ) (A' A : ℕ → Set X.F) : Prop := ∀ᶠ m in late, Under X.k 0 (A' m) (A m) ∧ Under X.k δ (A m) (A' m)

theorem _root_.FormsAsCovers.Summit.Diagonal.Seeds.Trims.trans {A'} (h : Trims ε A' A) (k : Trims δ A N) (l : δ + ε ≤ θ) : Trims θ A' N :=
  (h.and k).mono fun _ h => ⟨h.1.1.left h.2.1, (h.2.2.trans h.1.2).weaken l⟩

def Bounds (b : ℕ) (s : ℝ) (κ : ℕ → ℕ) (N A : ℕ → Set X.F) : Prop :=
  ∀ η > 0, ∀ W ∈ B.chart.variety.sections ((b : ℝ) • B.cube), ∀ᶠ m in late, B.Bounded W η (s * κ m) (tens (N m) (A m))

variable {B} in
theorem Bounded.under {W W' s V V'} (h : B.Bounded W ε s V) (u : Under X.k δ V' V) (l : δ + ε ≤ θ) (k : W ⊆ W' := by exact le_rfl) : B.Bounded W' θ s V' :=
  let ⟨N, m, t, f, a, b⟩ := h; ⟨N, k m, t, f, a, (u.trans b).weaken l⟩

variable {B} in
theorem Bounded.hasFewFunctions_of_bounded {W s V} : B.Bounded W ε s V → HasFewFunctions B.L ε s V := fun ⟨N, _, t, f, a, b⟩ => zero_add ε ▸ (((a.up B.ground_le).of (.move odd f)).of
  (.of_span (tens_subset.2 (forall_mem_image.2 fun x _ v m => let ⟨c, e⟩ := B.le ⟨ev x, rfl⟩
    mem_of_eq_of_mem (by simp [e, (commute_evenEmbedding_oddEmbedding _ v).eq]) (Submodule.smul_mem _ (.op c) (subset_span (mem_image_of_mem od m))))))).under (b.up B.ground_le)

theorem steps (c : IsConvex D) (z : 0 ≤ D) (p : 0 < θ) (one : θ ≤ 1) : ∃ δ > 0, ∀ ⦃N A κ C r ρ ρ'⦄, (∀ m, 0 < κ m) → Tendsto N late (X.systems D) → Shapes D A →
    0 < r → r ≤ C → (∀ J, ∀ᶠ m in late, HasFewFunctions B.L δ (C * (κ m : ℕ)) (tens (copies (N m) J) (A m))) → (∀ᶠ m in late, HasFewFunctions B.L δ (r * κ m) (tens (N m) (A m)) ∧
      ∃ T : Set X.F, T.Finite ∧ T ⊆ span X.kᵐᵒᵖ (tens (N m) (A m)) ∧ HasFewFunctions X.k 0 (ρ * κ m) T ∧ ¬HasFewFunctions B.L θ (ρ' * κ m) T) →
    ∃ A', (∃ D, IsConvex D ∧ Shapes D A') ∧ Trims θ A' A ∧ ∃ b, B.Bounds b (4 * (r - ρ') + θ * C + ρ) κ N A' := by
  obtain ⟨δ, δ0, b, h⟩ := B.step c z p one
  refine ⟨δ, δ0, fun N A κ C r ρ ρ' pos n a r0 le all part => ?_⟩
  have (C : Pads X.k B.V) (D) : (C.sections D).IsCountablyGenerated := inferInstance
  have := this B.chart.variety.toPads ((b : ℝ) • B.cube)
  obtain ⟨W, basis⟩ := @exists_antitone_basis _ _ this
  obtain ⟨A', h⟩ := exists_saturate (p := fun k m A' => Shaped (1 / (k + 1)) (D + ((b : ℝ) • B.Z + D)) A' ∧ (Under X.k 0 A' (A m) ∧ Under X.k θ (A m) A') ∧
      B.Bounded (W k) (1 / (k + 1)) ((4 * (r - ρ') + θ * C + ρ) * κ m) (tens (N m) A')) fun j => by
    obtain ⟨J, η, η0, h⟩ := h _ (Nat.one_div_pos_of_nat (n := j))
    filter_upwards [tendsto_systems.1 n η η0, a η η0, all J, part] with m n a all ⟨few, T, f, sub, size, low⟩
    obtain ⟨A', s, u, v, w⟩ := h _ (basis.mem j) n a (by have := pos m; positivity) (by gcongr) all few f sub size low
    exact ⟨A', fun k l => ⟨s.mono (by gcongr) le_rfl, ⟨u, v⟩, by
      convert w.under (.of_subset le_rfl) ((zero_add _).trans_le (Nat.one_div_le_one_div l)) (basis.2 l) using 1; ring⟩⟩
  refine ⟨A', ⟨_, Divisors.add_mem c (Divisors.add_mem (B.isConvex_Z b) c), fun η z => ?_⟩, (h 0).mono fun _ h => h.2.1, b, fun η z U m => ?_⟩
  · obtain ⟨k, l⟩ := exists_nat_one_div_lt z
    exact (h k).mono fun _ h => h.1.mono l.le le_rfl
  · obtain ⟨k, l, sub⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z).and (basis.eventually_subset m)).exists
    exact (h k).mono fun _ h => h.2.2.under (.of_subset le_rfl) ((zero_add _).trans_le l) sub

def Absorbs (C : ℝ) (κ : ℕ → ℕ) (N A : ℕ → Set X.F) : Prop := ∀ η > 0, ∀ J, ∀ᶠ m in late, HasFewFunctions B.L η (C * κ m) (tens (copies (N m) J) (A m))

def Sharp (ε : ℝ) (κ : ℕ → ℕ) (N A : ℕ → Set X.F) : Prop := ∃ b s, B.Bounds b s κ N A ∧ ∃ δ > 0, ∀ᶠ m in late, ¬HasFewFunctions B.L δ ((s - ε) * κ m) (tens (N m) (A m))

theorem few_tens_of_few_tens_copies {N A : Set X.F} {r} (f : N.Finite) (h : HasFewFunctions B.L δ r (tens (copies N 1) A)) : HasFewFunctions B.L δ r (tens N A) :=
  h.of (((Under.under_move_image even f).left (.of_subset subset_union_right)).tens_right A)

theorem exists_trims_sharp (pos : ∀ m, 0 < κ m) (c : IsConvex D) (z : 0 ≤ D) (n : Tendsto N late (X.systems D)) (a : Shapes D A) (h : B.Absorbs C κ N A) (p : 0 < ε) (q : 0 < δ) :
    ∃ A', (∃ D, IsConvex D ∧ Shapes D A') ∧ Trims δ A' A ∧ ∃ θ ∈ Ioc 0 δ, ∀ A'', Trims θ A'' A' → B.Sharp ε κ N A'' := by
  obtain ⟨ε, rfl⟩ : ∃ x, ε = 15 * x := ⟨ε / 15, by ring⟩
  replace p : 0 < ε := by linarith
  let Le (r : ℝ) := ∀ η > 0, ∀ᶠ m in late, HasFewFunctions B.L η (r * κ m) (tens (N m) (A m))
  have nonneg {r} (h : Le r) : 0 ≤ r := let ⟨m, h⟩ := (h 1 one_pos).exists; nonneg_of_mul_nonneg_left h.1 (mod_cast pos m)
  obtain ⟨r, le, up, low⟩ : ∃ r ≤ C, Le r ∧ ¬Le (r - ε) := by
    by_contra! no
    obtain ⟨k, l⟩ := exists_lt_nsmul p C
    suffices ∀ k : ℕ, Le (C - k • ε) by linarith [nonneg (this k)]
    intro k
    induction k with
    | zero => exact fun η z => ((h η z 1).and (n (systems_finite D))).mono fun _ h => by simpa using B.few_tens_of_few_tens_copies h.2 h.1
    | succ k ih => rw [succ_nsmul, ← sub_sub]; exact no _ (sub_le_self _ (by positivity)) ih
  simp only [Le, not_forall, ← Ultrafilter.eventually_not] at low
  obtain ⟨⟨β, β0, low⟩, r0⟩ := And.intro low (nonneg up)
  obtain ⟨Λ, Λ0, price⟩ := ((eventually_gt_atTop (0 : ℝ)).and (((tendsto_const_nhds (x := r)).div_atTop tendsto_id).eventually_le_const (half_pos β0))).exists
  have small {c} (k : ℝ) (z : 0 < c) : ∀ᶠ θ : ℝ in 𝓝[>] 0, k * θ < c := nhdsWithin_le_nhds (((continuous_const_mul k).tendsto' 0 0 (mul_zero k)).eventually_lt_const z)
  obtain ⟨θ, θ0 : 0 < θ, s₁, s₂, s₃, s₄, s₅⟩ := (eventually_mem_nhdsWithin.and <| (small (2 * Λ) p).and <| (small (C + ε) p).and <| (small 4 β0).and <|
    (small 1 q).and (small 1 one_pos)).exists
  obtain ⟨η, η0, step⟩ := B.steps c z θ0 (by linarith)
  obtain ⟨A', shape, trim, b, bound⟩ := step (C := C + ε) (r := r + ε) (ρ := r + ε + (ε - θ * (C + ε))) (ρ' := r - 2 * ε) pos n a (by linarith) (by linarith)
    (fun J => (h η η0 J).mono fun _ h => h.weaken le_rfl (by gcongr; linarith)) <| by
    filter_upwards [up η η0, up θ θ0, low, n (systems_finite D), a 1 one_pos] with m u v low f a
    have κ0 : (0 : ℝ) < κ m := mod_cast pos m
    obtain ⟨T, f, sub, size, no⟩ := v.exists_part (Λ := Λ * κ m) B.ground_le (finite_tens f a.finite) low (by positivity) θ0
      (by rw [mul_div_mul_right _ _ κ0.ne']; dsimp at price; linarith)
    exact ⟨u.weaken le_rfl (by gcongr; linarith), T, f, sub, size.weaken le_rfl (by nlinarith), mt (·.weaken le_rfl (by nlinarith)) no⟩
  refine ⟨A', shape, trim.mono fun _ h => ⟨h.1, h.2.weaken (by linarith)⟩, θ, ⟨θ0, by linarith⟩, fun A'' t =>
    ⟨b, _, fun η z W w => ((bound η z W w).and t).mono fun _ h => h.1.under (h.2.1.tens_left _) (zero_add _).le, θ, θ0, ?_⟩⟩
  exact (low.and (t.trans trim le_rfl)).mono fun _ h k => h.1 ((k.under ((h.2.2.tens_left _).up B.ground_le)).weaken (by linarith) (le_of_eq (by ring)))

variable (X) in
def Like (Q : Set X.F → ℝ → Prop) (U : Set (Set X.F)) (γ C : ℝ) (κ : ℕ) (A : Set X.F) : Prop :=
  ∃ R ∈ U, R.Finite ∧ ∃ μ, Q R μ ∧ κ ≤ C * μ ∧ 1 - γ ≤ excess B.L μ R ∅ ∧ Under X.k γ R A ∧ Under X.k γ A R

variable {B} {Q : Set X.F → ℝ → Prop} {U : Set (Set X.F)}

theorem like_of_trims {A'} (t : Trims δ A' A) (h : ∀ᶠ m in late, B.Like X Q U ε C (κ m) (A m)) (p : 0 ≤ δ) (l : ε + δ ≤ γ) : ∀ᶠ m in late, B.Like X Q U γ C (κ m) (A' m) :=
  (t.and h).mono fun _ ⟨t, R, m, f, μ, q, k, r, a, b⟩ => ⟨R, m, f, μ, q, k, by linarith, (a.trans t.2).weaken l, (t.1.left b).weaken (by linarith)⟩

theorem Grows.exists_exact (G : B.Grows Q) (u : U ∈ X.systems 0) (p : 0 < γ) : ∃ C > 0, ∀ᶠ N in X.systems 0, ∀ η > 0, ∃ (A : Set X.F) (κ : ℕ), 0 < κ ∧
    B.Like X Q U γ C κ A ∧ Shaped η X.first A ∧ HasFewFunctions B.L γ (C * κ) (tens N A) := by
  obtain ⟨⟨δ, z, l⟩, T, t⟩ := And.intro (exists_between (lt_min (by positivity : 0 < γ / 3) (by norm_num : (0 : ℝ) < 1 / 8))) (X.exists_near X.isConvex_first)
  rw [lt_min_iff] at l
  obtain ⟨C₀, h⟩ := G δ z _ (inter_mem u ((systems_finite 0).and (systems_frac .zero t X.vol_first z)))
  obtain ⟨C, big⟩ := exists_gt (max C₀ 0)
  obtain ⟨big, C0⟩ := max_lt_iff.1 big
  refine ⟨2 * C + 1, by positivity, ?_⟩
  filter_upwards [(systems_union tendsto_id (tendsto_systems.2 fun _ p => .of_forall fun _ => isSystem_one p)).eventually h] with N ⟨R, ⟨u, f, frac⟩, μ, μ0, q, rich, few⟩ η η0
  obtain ⟨i, frac, pad⟩ := (frac.and (tendsto_systems.1 t.tendsto_pad η η0)).exists
  obtain ⟨A, fA, sub, a, b⟩ := frac.exists_part f
  replace few := HasFewFunctions.of_excess (ε := 2 * δ) (mul_pos C0 μ0).le (((excess_mono (by gcongr) le_rfl le_rfl).trans few).trans_lt (by linarith))
  replace few := few.weaken le_rfl (mul_le_of_le_one_right (by positivity) (by linarith))
  have one : 1 / 2 ≤ C * μ := not_lt.1 fun no => by
    obtain ⟨-, y, ny, k⟩ := few.of ((Under.under_move_image odd f).left (.of_subset (one_tens.ge.trans (tens_mono subset_union_right le_rfl))))
    obtain ⟨w, nw, k⟩ := exists_absorb f (k.trans_lt ((ENNReal.ofReal_lt_ofReal_iff one_half_pos).2 no))
    obtain ⟨v, i, j, n⟩ := exists_ideal_sup B.L y w
    linarith [rich.trans (excess_le_norm (subset_span.trans (k.trans (le_sup_of_le_right (sup_le i j)))))]
  rw [zero_add] at sub
  exact ⟨A, ⌈μ⌉₊, by positivity, ⟨R, u, f, μ, q, by linarith [Nat.ceil_lt_add_one μ0.le], by linarith, a.weaken (by linarith), b.weaken (by linarith)⟩,
    ⟨A, 1, 0, ⟨mul_zero 1, 1, 0, by simp⟩, pad.of_span fA sub, pad.of_span (finite_singleton 0) (by simp), by simp⟩,
    (few.under (((Under.of_subset subset_union_left).tens b).up B.ground_le)).weaken (by linarith) (mul_le_mul (by linarith) (Nat.le_ceil μ) μ0.le (by positivity))⟩

theorem Grows.exists_absorbs (G : B.Grows Q) (u : U ∈ X.systems 0) (p : 0 < γ) (one : γ ≤ 1) {D : ℕ → P → ℝ} {N : ℕ → ℕ → Set X.F} (c : ∀ k, IsConvex (D k))
    (n : ∀ k, Tendsto (N k) late (X.systems (D k))) : ∃ (A : ℕ → Set X.F) (κ : ℕ → ℕ), (∀ m, 0 < κ m) ∧ (∃ D, IsConvex D ∧ Shapes D A) ∧
      (∃ C > 0, ∀ᶠ m in late, B.Like X Q U (γ + γ) C (κ m) (A m)) ∧ ∀ k, ∃ C, B.Absorbs C κ (N k) A := by
  obtain ⟨δ, δ0, step⟩ := B.steps X.isConvex_first X.first_nonneg p one
  obtain ⟨C, C0, grow⟩ := G.exists_exact u (lt_min δ0 p)
  obtain ⟨ν, ν0, grow⟩ := (hasBasis_systems 0).eventually_iff.1 grow
  obtain ⟨w, w0, small⟩ := exists_between (lt_min (half_pos ν0) one_pos)
  rw [lt_min_iff] at small
  have big := X.isBig_first.smul w0
  obtain ⟨T, t⟩ := X.exists_near big.1
  have many {α : Type} {l : Filter α} {N : α → Set X.F} {D} (h : Tendsto N l (X.systems D)) (J : ℕ) : Tendsto (fun a => copies (N a) J) l (X.systems D) :=
    tendsto_systems.2 fun ε p => (tendsto_systems.1 h (ε / (J + 1)) (by positivity)).mono fun _ h => (h.copies J).mono (mul_div_cancel₀ _ (by positivity)).le
  choose K dom using fun k => B.exists_dom t big.3 (c k)
  obtain ⟨x, h⟩ := exists_diagonal (l := fun _ => iteratedPairUltrafilter) fun (a : ℕ × ℕ × ℕ) m i => X.IsSystem (1 / (a.1 + 1)) (w • X.first) (X.tailChartSectionSet T i) ∧
    X.IsSystem (ν / 2) (w • X.first) (copies (X.tailChartSectionSet T i) m) ∧
    ∀ ⦃A δ r⦄, HasFewFunctions B.L δ r (tens (X.tailChartSectionSet T i) A) → HasFewFunctions B.L (2 * δ + 1 / (a.1 + 1)) (K a.2.1 * r) (tens (copies (N a.2.1 m) a.2.2) A)
  replace h (j k J : ℕ) := (((many (n k) J).eventually (dom k _ (Nat.one_div_pos_of_nat (n := j)))).and (Nat.hyperfilter_le_atTop (h (j, k, J)))).mono fun m h =>
    h.2 ((tendsto_systems.1 t.tendsto_pad _ Nat.one_div_pos_of_nat).and ((tendsto_systems.1 (many t.tendsto_pad m) _ (half_pos ν0)).and h.1))
  have fin (m) : (X.tailChartSectionSet T (x m)).Finite := (X.chart _).variety.finite_pad ..
  obtain ⟨a, ray⟩ := Eventually.choice (r := fun m (a : Set X.F × ℕ+) => _) ((h 0 0 0).mono fun m h =>
    let ⟨A, κ, z, k⟩ := grow ((h.2.1.narrow w0.le).mono (by linarith)) _ (Nat.one_div_pos_of_nat (n := m))
    show ∃ a : Set X.F × ℕ+, B.Like X Q U (min δ γ) C a.2 a.1 ∧ Shaped (1 / (m + 1)) X.first a.1 ∧
      HasFewFunctions B.L (min δ γ) (C * (a.2 : ℕ)) (tens (copies (X.tailChartSectionSet T (x m)) m) a.1) from ⟨(A, ⟨κ, z⟩), k⟩)
  have all (J) : ∀ᶠ m in late, HasFewFunctions B.L δ (C * ((a m).2 : ℕ)) (tens (copies (X.tailChartSectionSet T (x m)) J) (a m).1) := (ray.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop J))).mono
    fun m h => (h.1.2.2.of ((under_copies (fin m) h.2).tens_right _)).weaken (min_le_left ..) le_rfl
  obtain ⟨A, shape, trim, b, bound⟩ := step (ρ := 0) (ρ' := -1) (fun m => (a m).2.pos) (tendsto_systems.2 fun ε z => let ⟨j, l⟩ := exists_nat_one_div_lt z
      (h j 0 0).mono fun _ h => h.1.mono l.le (smul_le_of_le_one_left X.first_nonneg small.2.le))
    (fun η z => (ray.and (Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z))).mono fun _ h => h.1.2.1.mono h.2 le_rfl) C0 le_rfl all
    ((all 1).mono fun m h => ⟨B.few_tens_of_few_tens_copies (fin m) h, ∅, by simp [HasFewFunctions]⟩)
  refine ⟨A, _, fun m => (a m).2.pos, shape, ⟨C, C0, like_of_trims trim (ray.mono fun _ h => h.1) p.le (by simp)⟩, fun k => ⟨K k * (4 * (C - -1) + γ * C + 0), fun η z J => ?_⟩⟩
  obtain ⟨j, l⟩ := exists_nat_one_div_lt (half_pos z)
  exact ((h j k J).and (bound (η / 4) (by positivity) _ univ_mem)).mono fun _ h => (h.1.2.2 h.2.hasFewFunctions_of_bounded).weaken (by linarith) (mul_assoc ..).ge

variable (B) in
structure Seed where
  A : ℕ → Set X.F
  κ : ℕ → ℕ
  finite : ∀ m, (A m).Finite
  pos : ∀ m, 0 < κ m
  sharp {D : P → ℝ} {ε : ℝ} : IsConvex D → 0 < ε → ∃ (b : ℕ) (s : ℝ), ∃ δ > 0, ∀ η > 0, ∀ᶠ V in X.systems D, ∀ W ∈ B.chart.variety.sections ((b : ℝ) • B.cube), ∀ᶠ m in late,
    ∃ N ⊇ V, N.Finite ∧ B.Bounded W η (s * κ m) (tens N (A m)) ∧ ¬HasFewFunctions B.L δ ((s - ε) * κ m) (tens N (A m))

theorem Grows.exists_seed (G : B.Grows Q) (u : U ∈ X.systems 0) (p : 0 < γ) : ∃ (Z : B.Seed) (C : ℝ), 0 < C ∧ ∀ᶠ m in late, B.Like X Q U γ C (Z.κ m) (Z.A m) := by
  obtain ⟨θ, θ0, small⟩ := exists_between (lt_min (by positivity : 0 < γ / 3) one_pos)
  rw [lt_min_iff] at small
  have c (k : ℕ) : IsConvex ((k : ℝ) • majorant (P := P)) := Divisors.smul_mem k.cast_nonneg Divisors.majorant_mem
  choose N fin n univ using fun k => X.exists_universal (c k)
  replace n (k) := (n k).mono_left Nat.hyperfilter_le_atTop
  replace c (k) := Divisors.add_mem (Divisors.add_mem (c k) X.isConvex_first) X.isConvex_first
  obtain ⟨A₀, κ, pos, shape, ⟨C, C0, like⟩, absorbs⟩ := G.exists_absorbs u θ0 small.2.le c n
  let S := {a : (ℕ → Set X.F) × ℝ // 0 < a.2 ∧ (∃ D, IsConvex D ∧ Shapes D a.1) ∧ ∀ᶠ m in late, Under X.k 0 (a.1 m) (A₀ m)}
  have this (k : ℕ) (a : S) : ∃ b : S, Trims (a.1.2 / 2) b.1.1 a.1.1 ∧ b.1.2 ≤ a.1.2 / 2 ∧ ∀ A, Trims b.1.2 A b.1.1 → B.Sharp (1 / (k + 1)) κ (N k) A := by
    obtain ⟨⟨z, ⟨D, cD, s⟩, under⟩, C, h⟩ := And.intro a.2 (absorbs k)
    obtain ⟨A, s, t, θ, m, h⟩ := B.exists_trims_sharp (C := C) pos (Divisors.sup_mem (Divisors.sup_mem (c k) cD) (convex P).Convex.zero_mem) le_sup_right
      ((n k).mono_right (systems_mono (le_sup_of_le_left le_sup_left))) (fun η z => (s η z).mono fun _ h => h.mono le_rfl (le_sup_of_le_left le_sup_right))
      (fun η z J => ((h η z J).and under).mono fun _ h => h.1.of ((h.2.tens_left _).up B.ground_le)) (Nat.one_div_pos_of_nat (n := k)) (half_pos z)
    exact ⟨⟨(A, θ), m.1, s, (t.and under).mono fun _ h => h.1.1.left h.2⟩, t, m.2, h⟩
  choose next trim half sharp using this
  let a (k : ℕ) : S := k.rec ⟨(A₀, θ), θ0, shape, .of_forall fun _ => .of_subset le_rfl⟩ next
  have chain {k j : ℕ} (l : k ≤ j) : Trims ((a k).1.2 - (a j).1.2) (a j).1.1 (a k).1.1 := Nat.le_induction (P := fun j _ => Trims ((a k).1.2 - (a j).1.2) (a j).1.1 _)
    (.of_forall fun _ => ⟨.of_subset le_rfl, (Under.of_subset le_rfl).weaken (sub_self _).ge⟩) (fun j _ h => (trim j (a j)).trans h (by linarith [show (a (j + 1)).1.2 ≤ _ from half j (a j)])) j l
  have : Nonempty {A : Set X.F // A.Finite} := ⟨∅, finite_empty⟩
  obtain ⟨A, h⟩ := exists_saturate (p := fun k m (A : {A : Set X.F // A.Finite}) => Under X.k 0 A ((a k).1.1 m) ∧ Under X.k (a k).1.2 ((a k).1.1 m) A) fun j => by
    obtain ⟨z, ⟨D, -, s⟩, -⟩ := (a j).2
    filter_upwards [(finite_le_nat j).eventually_all.2 fun _ => chain, s 1 one_pos] with m h s
    exact ⟨⟨_, s.finite⟩, fun k l => ⟨(h k l).1, (h k l).2.weaken (by linarith)⟩⟩
  refine ⟨⟨(A ·), κ, (A · |>.2), pos, fun {D ε} cD z => ?_⟩, C, C0, like_of_trims (δ := θ) (h 0) like θ0.le (by linarith)⟩
  obtain ⟨M, le⟩ := Divisors.exists_le cD
  obtain ⟨k, large, tiny⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop M).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z)).exists
  obtain ⟨b, s, bound, δ, δ0, low⟩ := sharp k (a k) _ (h (k + 1))
  refine ⟨b, s, δ, δ0, fun η η0 => ?_⟩
  filter_upwards [systems_mono (fun p => (le_abs_self _).trans ((le p).trans (mul_le_mul_of_nonneg_right large (majorant_pos p).le))) (univ k _ (half_pos η0)),
    systems_finite D] with V frac f W w
  filter_upwards [Nat.hyperfilter_le_atTop frac, bound _ (half_pos η0) W w, low] with m frac bound low
  obtain ⟨V', f', sub, u, v⟩ := Frac.exists_whole f (fin k m) frac
  exact ⟨V', sub, f', bound.under (u.tens_right _) (add_halves η).le, fun h => low ((h.of ((v.tens_right _).up B.ground_le)).weaken le_rfl (by gcongr))⟩

end Fibration

end FormsAsCovers.Summit.Diagonal
