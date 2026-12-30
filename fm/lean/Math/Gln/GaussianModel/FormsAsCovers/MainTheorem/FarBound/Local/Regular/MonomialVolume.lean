import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.Ruzsa

noncomputable section

namespace FormsAsCovers.Summit.Far.Regular

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal.Seeds Model
open GaussianFoundations.TestsBoundedBy (even odd)
open Toric (points)
open Submodule (span subset_span)
open scoped Pointwise

section
variable {F ι : Type} [OpField F] {A N V M M' : Set F}

def shifts (M M' : Set F) : Set F := {x | ev x = x ∧ od x = x ∧ ∀ z ∈ M, x * z ∈ M'}

theorem shifts_copies (h : A ⊆ shifts M M' * N) : ∀ J, copies A J ⊆ shifts M M' * copies N J
  | 0 => empty_subset _
  | J + 1 => union_subset (image_subset_iff.2 fun _ m => let ⟨x, k, _, n, e⟩ := shifts_copies h J m; ⟨x, k, _, .inl ⟨_, n, rfl⟩, by simp [← e, k.2.1]⟩)
    (image_subset_iff.2 fun _ m => let ⟨x, k, _, n, e⟩ := h m; ⟨x, k, _, .inr ⟨_, n, rfl⟩, by simp [← e, k.1]⟩)

theorem shifts_tens (h : A ⊆ shifts M M' * N) : tens A V ⊆ shifts M M' * tens N V :=
  tens_subset.2 fun _ m _ v => let ⟨x, k, _, n, e⟩ := h m; ⟨x, k, _, mul_mem_tens n v, by simp [← e, k.1, mul_assoc]⟩

theorem shifts_comm {x : F} (h : x ∈ shifts M M') (a b : F) : ev a * od (x * b) = x * (ev a * od b) := by rw [map_mul, ev_left_comm, h.2.1]

theorem shifts_comb {a : ι → F} {A N : ι → Set F} (h : ∀ i, A i ⊆ shifts M M' * N i) : comb a A ⊆ shifts M M' * comb a N := iUnion_subset fun i =>
  tens_subset.2 fun _ v _ m => let ⟨x, k, _, n, e⟩ := h i m; ⟨x, k, _, mem_iUnion_of_mem i (mul_mem_tens v n), e ▸ (shifts_comm k ..).symm⟩

theorem tens_of_shifts (h : A ⊆ shifts M M' * N) : tens A M ⊆ tens N M' := tens_subset.2 fun _ m z v => by
  obtain ⟨x, k, _, n, rfl⟩ := h m
  rw [map_mul, k.1, mul_assoc, ← shifts_comm k]; exact mul_mem_tens n (k.2.2 z v)

end

section
variable {K E E' : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] {Q : Val E → ℝ}

theorem scalars_mem (X : Pads K E) {S : Set E} (f : S.Finite) (sub : S ⊆ points Q) {U} (m : U ∈ X.sections Q) : X.x '' S ∈ U := by
  obtain ⟨t, p, ε, z, h⟩ := X.exists_basis m
  refine h _ (f.image _) ((f.eventually_all.2 fun φ _ => X.mem_grid φ).mono fun i g => (excess_eq_zero (tens_subset.2 ?_)).trans_le z.le)
  rintro _ ⟨φ, m, rfl⟩ a n
  exact subset_span ⟨_, X.x_mul_mem (g φ m) n fun G => by dsimp; linarith [show G φ ≤ _ from sub m G, mul_nonneg p.le (X.H_nonneg G)], by simp⟩

theorem points_comp (q : IsPolytope Q) (f : E →+ E') : points (fun G : Val E' => Q (G.comp f)) ⊆ f '' points Q := fun ψ m => by
  obtain ⟨s, le, eq⟩ := isPolytope_iff.1 q
  obtain ⟨c, p, e, one⟩ := Toric.exists_mean (s := s) (a := f) (ψ := ψ) fun G => (eq (G.comp f)).imp fun _ h => ⟨h.1, (m G).trans h.2.ge⟩
  exact ⟨∑ φ ∈ s, c φ • φ, (Toric.convex_points Q).sum_mem (fun _ _ => p _) one le, by simpa [map_rat_smul] using e⟩

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {D E : P → ℝ} {Q : ∀ n, Val (X.E n) → ℝ} {δ r : ℝ}

theorem eventually_eventually_of_eventually {p : ℕ × ℕ → Prop} (h : ∀ᶠ i in iteratedPairUltrafilter, p i) : ∀ᶠ i : ℕ × ℕ in iteratedPairUltrafilter, ∀ᶠ m in late, p (i.1, m) := tendsto_fst_pairFilter.eventually (eventually_pair_iff_eventually_eventually.1 h)

theorem systems_copies {α : Type} {l : Filter α} {N : α → Set X.F} (h : Tendsto N l (X.systems D)) (J : ℕ) : Tendsto (fun a => copies (N a) J) l (X.systems D) :=
  tendsto_systems.2 fun ε p => (tendsto_systems.1 h (ε / (J + 1)) (by positivity)).mono fun _ h => (h.copies J).mono (mul_div_cancel₀ _ (by positivity)).le

theorem isSystem_scalars {n Q} {S : Set (X.E n)} (q : IsPolytope Q) (f : S.Finite) (sub : S ⊆ points Q) (p : 0 < δ) : X.IsSystem δ (Q ∘ X.val n) ((X.chart n).x '' S) :=
  scalars_mem (X.chart n).variety.toPads f sub (sections_le_systems q (eventually_isSystem _ p))

theorem pad_absorbs (q : X.Near E Q) (big : 0 < X.vol E) (c : IsConvex D) (lt : X.vol (D + E) < r) (p : 0 < δ) :
    ∀ᶠ N in X.systems D, ∀ᶠ i in iteratedPairUltrafilter, HasFewFunctions X.k δ (r * X.tailChartUnit i) (tens N (X.tailChartSectionSet Q i)) := by
  obtain ⟨⟨ε, z, l⟩, R, near⟩ := And.intro (exists_between (lt_min (half_pos p) (half_pos (sub_pos.2 lt)))) (X.exists_near c)
  rw [lt_min_iff] at l
  refine (systems_defect near q big z).mono fun N h => (h.and ((near.add q).eventually_few_tailChartSectionSet z)).mono fun i h => ?_
  have := tailChartUnit_pos (X := X) i
  exact ((h.2.of (.move odd ((X.chart _).variety.finite_pad ..))).close (.of_excess this.le h.1)).weaken (by linarith) (by nlinarith)

theorem pad_low (q : X.Near D Q) (lt : r < (1 - δ) * X.vol D) : ∀ᶠ i in iteratedPairUltrafilter, ¬HasFewFunctions X.k δ (r * X.tailChartUnit i) (X.tailChartSectionSet Q i) := by
  obtain neg | r0 := lt_or_ge r 0
  · exact .of_forall fun i h => h.1.not_gt (mul_neg_of_neg_of_pos neg (tailChartUnit_pos i))
  have pos := pos_of_mul_pos_left (r0.trans_lt lt) (Free.vol_nonneg X q.1)
  obtain ⟨v, l, k⟩ := exists_between ((div_lt_iff₀' pos).2 lt)
  have v0 : 0 < v := l.trans_le' (by positivity)
  rw [div_lt_comm₀ pos v0] at l
  refine (q.eventually_le_excess_tailChartSectionSet v0 k (half_pos (sub_pos.2 l))).mono fun i h few => ?_
  have := h.trans (few.excess_le (mul_pos (tailChartUnit_pos i) v0))
  rw [mul_comm r, mul_div_mul_left _ _ (tailChartUnit_pos i).ne'] at this
  linarith

variable (X) in
theorem exists_pushes (n : ℕ) : ∃ f : ∀ m, X.E n →+ X.E m, (∀ᶠ m in late, ∀ φ, (X.chart m).x (f m φ) = (X.chart n).x φ) ∧
    ∀ ⦃Q⦄, IsPolytope Q → X.Near (Q ∘ X.val n) fun m G => Q (G.comp (f m)) := by
  choose! f maps val using fun m => X.mono (m := n) (n := m)
  have e : ∀ᶠ m in late, n ≤ m := Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
  exact ⟨f, e.mono fun m l φ => ((maps m l).x φ).symm, fun Q q => .of_eq (fun m => q.comp _) (e.mono fun m l => funext fun p => congrArg Q (val m l p))⟩

variable (X) in
theorem isBig_chart (n : ℕ) : X.IsBig ((X.chart n).H ∘ X.val n) :=
  ⟨X.isConvex (X.chart n).polytope, fun _ => (X.chart n).variety.H_nonneg _, X.vol_eq (X.chart n).polytope ▸ (X.chart n).variety.vol_pos⟩

theorem exists_generated {n Q R} {S : Set (X.E n)} (q : IsPolytope Q) (p : IsPolytope R) (fin : S.Finite) (h : ∀ ψ ∈ points Q, ∃ φ ∈ S, ψ - φ ∈ points R) :
    ∃ T, X.Near (R ∘ X.val n) T ∧ ∀ ⦃δ r⦄, r < (1 - δ) * X.vol (Q ∘ X.val n) → ∀ᶠ i in iteratedPairUltrafilter, ¬HasFewFunctions X.k δ (r * X.tailChartUnit i) (tens ((X.chart n).x '' S) (X.tailChartSectionSet T i)) := by
  obtain ⟨f, same, near⟩ := exists_pushes X n
  have grid : ∀ᶠ i : ℕ × ℕ in iteratedPairUltrafilter, ∀ φ ∈ S, f i.1 φ ∈ (X.chart i.1).grid i.2 :=
    eventually_pair_iff_eventually_eventually.2 (.of_forall fun m => fin.eventually_all.2 fun φ _ => (X.chart m).mem_grid (f m φ))
  refine ⟨_, near p, fun δ r lt => ?_⟩
  filter_upwards [pad_low (near q) lt, tendsto_fst_pairFilter.eventually same, grid] with i no same grid few
  refine no (few.of ((Under.under_move_image odd ((X.chart _).variety.finite_pad ..)).left (.of_subset ?_)))
  rintro _ ⟨_, ⟨_, ⟨_, ⟨g, m⟩, rfl⟩, b, base, rfl⟩, rfl⟩
  obtain ⟨ψ, k, rfl⟩ := points_comp q (f i.1) m
  obtain ⟨φ, m, l⟩ := h ψ k
  refine mem_tens.2 ⟨_, ⟨φ, m, (same φ).symm⟩, _, ⟨_, ⟨f i.1 (ψ - φ), ⟨map_sub (f i.1) .. ▸ sub_mem g (grid φ m), fun G => l (G.comp _)⟩, rfl⟩, b, base, rfl⟩, ?_⟩
  let Y := (X.chart i.1).variety
  change ev (Y.x _) * od (Y.x _ * b) = od (Y.x _ * b)
  rw [map_mul, map_mul, Y.ev_x, Y.oddEmbedding_variety_scalar, Y.oddEmbedding_variety_scalar, ← mul_assoc, ← AddChar.map_add_eq_mul, map_sub, add_sub_cancel]

theorem vol_le_add (c : IsConvex D) (e : IsConvex E) : X.vol D ≤ X.vol (E + D) := by
  obtain ⟨z, m, u, -⟩ := Free.exists_scalar X.self e
  have := Rk.mono_left (Y := ⊥) (Free.map_Γ_le m D)
  rwa [Rk.map_bot, LinearMap.ker_eq_bot.2 ((Module.End.isUnit_iff _).1 (u.map _)).1, Free.Rk_Γ _ c, Free.Rk_Γ _ (Divisors.add_mem e c),
    ENNReal.ofReal_le_ofReal_iff (Free.vol_nonneg X (Divisors.add_mem e c))] at this

theorem vol_shrink {U} (c : IsConvex D) (e : IsConvex E) (u : IsConvex U) (p : 0 ≤ r) (one : r ≤ 1) (l : r • E ≤ U) : r ^ d * X.vol (D + E) ≤ X.vol (D + U) := by
  have a := Divisors.smul_mem p (Divisors.add_mem c e); have b := Divisors.smul_mem (sub_nonneg.2 one) c
  exact (Free.vol_smul X (Divisors.add_mem c e) p).ge.trans <| (vol_le_add a b).trans <|
    Free.vol_mono X (Divisors.add_mem b a) (Divisors.add_mem c u) fun x => by have := l x; dsimp at this ⊢; linarith

end FormsAsCovers.Summit.Far.Regular
