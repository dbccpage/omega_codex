import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.CoveringValueBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.DeepModuleScaling
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Covers
open Grand.Variety (late)
open Summit.Transport (cost cost_twist_constant_pos AreSmall)
open scoped Grand.Volume NNReal

variable {P : Type} [Divisors P] {d n N : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} {D : Data X c} {H : (convex P).Convex} {slack : ℝ} {p : PolarisationChoice D H}

def Data.HasRanks (D : Data X c) (slack : ℝ) : Prop := ∃ (l R N K : ℕ) (C : ℝ), 0 < l ∧ (l ≤ R ∧ 2 * (R + 1) + d + 1 ≤ N) ∧ N + 3 ≤ K ∧ 0 < C ∧
  ∀ m a : ℝ, ∃ B > (0 : ℝ), ∀ ε > 0, ∃ δ ∈ Ioc (0 : ℝ) 8⁻¹, ∃ u > 0, ∃ ε₀ ∈ Ioc (0 : ℝ) 1,
  ∀ β ∈ (D.slowFactor slack).moves, ∃ cell ∈ 𝓝 1, ∀ o ∈ Ioc (0 : ℝ) (1 / 2), ∀ x > (0 : ℝ), ∃ ξ > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ H in Summit.Fibres.polars P,
  majorant ≤ H.1 → (∀ ρ ∈ β, SameDegrees H H ρ) → ∀ ⦃h : Deg H⦄, Summit.Transport.IsAmple (X.self.all.rich H) h → h.1 ∈ Icc majorant (m • majorant) →
  ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᶠ Δ in 𝓝[>] 0, ∀ p : PolarisationChoice D H, p.j = j ∧ p.κ = κ ∧ p.r = r ∧ p.h = y • h ∧ D.footed.IsInner p.Z →
  ∀ ⦃I : Type⦄ (S : Robustness.Scale I H), (D.slowFactor slack).IsGood S h p.Z β a Δ ε₀ → D.IsFinite S p.Z → ∀ z : I → Deg H, (∀ i, S.𝒵 i = {(z i).1}) → ∀ᶠ η in 𝓝[>] 0,
  ∀ b : Numbers, b.K = K + d + 5 → b.T ≤ ξ → b.η = η → b.s ≤ 1 → cost d 1 * b.s ≤ 1 → cost d 1 * (cost d 1 * b.s) ≤ 1 → ∀ k, ∃ Φ : ℚ → Tolerance n L → Prop,
  (∀ a₀ : ℚ, 8 * (K * x) ≤ a₀ → ReachesTolerance N (Φ a₀)) ∧ ∀ 𝓑 : Heights N D b,
  ∀ ⦃scales T⦄ (W : Covering p scales b T k) (s : Level → I) ⦃Y : Level → X.Over⦄ (E : ∀ q, (Y q).Cx H), (∀ i, Tendsto (s ⟨i, ·⟩) late S.l) → (∃ o, ∀ q, W.z o q = z (s q)) →
    (∀ q, scales.N q = S.N (s q) ∧ ∀ j g, In (b.range d) ((p.geometry scales W.half W.two).p q) g → Summit.Model.dim (W.M q j) g = (E q).obj.chi g) →
    (∀ q, Summit.Transport.IsThick (E q) ∧ Summit.Transport.size ((p.geometry scales W.half W.two).p q) (E q) ≤ b.s) →
    (∀ q g, Cvx g → Cvx (b.K • (p.geometry scales W.half W.two).p q - (g + o • p.R)) →
      Summit.Model.dim ((W.covers q).N true) g ≤ Summit.Model.reach ((W.covers q).N true) g (g + o • p.R) 1 + δ) →
    ∃ v, Tendsto (fun q => S.t (s q) (E q).obj.chi) levels (𝓝 (B * v)) ∧ W.HasRank 𝓑 ∅ (fun _ => ∅) l R K C (S.𝒵 <| s ·) (fun q => B⁻¹ • S.t (s q)) Φ cell u ε δ v

theorem PolarisationChoice.StepScaleParameters.exists_heights (s : p.StepScaleParameters) {b : Numbers} {𝓛 : Finset ℚ} (pos : 0 < N) (sub : ↑𝓛 ⊆ Icc (1 / 16 : ℚ) N) (hi : N ≤ b.K) :
    ∃ B : Heights N D b, (∀ x ∈ 𝓛, ∀ y ∈ 𝓛, D.other ≠ 0 ∨ x = y → ((x : ℝ), (y : ℝ)) ∈ B.𝓑) ∧ ∀ i ∈ Finset.Icc 1 N, s.back i ∈ B.𝓑 := by
  classical
  have one {x} (m : x ∈ 𝓛) : (x : ℝ) ∈ Icc 0 b.K := ⟨Rat.cast_nonneg.2 (le_trans (by simp) (sub m).1), le_trans (mod_cast (sub m).2) hi⟩
  have two {i} (m : i ∈ Finset.Icc 1 N) {y} (k : y ∈ Icc (0 : ℝ) 1) : i - 4 * s.θ * y ∈ Icc 0 b.K := by
    obtain ⟨l, u⟩ := Finset.mem_Icc.1 m
    rify at l u; constructor <;> nlinarith only [l, u, hi, k.1, k.2, s.pos.2.2, s.small.2.1]
  refine ⟨⟨{t ∈ (𝓛 ×ˢ 𝓛).image (fun x => ((x.1 : ℝ), (x.2 : ℝ))) ∪ (Finset.Icc 1 N).biUnion fun i => {((i : ℝ), (i : ℝ)), s.back i} | (t.1 ∈ Icc 0 b.K ∧ t.2 ∈ Icc 0 b.K) ∧ (D.other ≠ 0 ∨ t.1 = t.2)},
    pos, fun i m => Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, m, by simp⟩), by simpa using two m (y := 0) (by simp), .inr rfl⟩,
    fun _ m => (Finset.mem_filter.1 m).2.1, or_iff_not_imp_left.2 fun no _ m => (Finset.mem_filter.1 m).2.2.resolve_left no⟩,
    fun x m y k e => Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product m k)), ⟨one m, one k⟩, e.imp_right (congrArg (Rat.cast (K := ℝ)))⟩,
    fun i m => Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, m, by simp⟩), ⟨two m ⟨s.pos.1.le.trans s.le.1, s.le.2⟩, two m ⟨s.pos.1.le, s.le.1.trans s.le.2⟩⟩,
      s.alone.imp_right fun e => by rw [back, e.2]⟩⟩

variable (D) in
theorem Data.exists_uniform_degree_choice : ∀ᶠ κ : ℚ in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ᶠ r : ℚ in 𝓝[>] 0, ∀ᶠ H in Summit.Fibres.polars P, ∀ ⦃h : Deg H⦄ ⦃a : ℝ⦄, X.IsBig H →
    Summit.Transport.IsAmple (X.self.all.rich H) h → 0 ≤ h.1 → 0 < a → ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ ⦃Z : Deg H⦄, D.footed.Comes Z → a • D.footed.size ≤ Z.1 →
      ∃ p : PolarisationChoice D H, p.j = j ∧ p.κ = κ ∧ p.r = r ∧ p.h = x • h ∧ p.Z = Z := D.exists_degree_choice.mono fun _ k => k.mono fun _ k => k.mono fun _ k => by
  have mem {u} (k : IsConvex u) := Summit.Fibres.polars_mem (P := P) (u := u) (Submodule.subset_span k)
  filter_upwards [D.eventually_wide, mem (D.half.convex D.rest_mem), mem D.footed.comes_size.convex] with H wide rest size h a big am pos a0
  refine (k (R := ⟨_, rest⟩) (Z := a • ⟨_, size⟩) rfl wide big am pos ⟨D.footed.comes_size.smul a0.le, a⁻¹, by positivity, (inv_smul_smul₀ a0.ne' _).ge⟩).mono ?_
  rintro x ⟨p, e₁, e₂, e₃, e₄, e⟩ Z comes le
  exact ⟨{ p with Z, base := ⟨comes, a⁻¹, by positivity, (le_inv_smul_iff_of_pos a0).2 le⟩, le := ⟨p.le.1, p.le.2.trans (add_le_add le_rfl (add_le_add le_rfl (by rwa [e.2])))⟩ },
    e₁, e₂, e₃, e₄, rfl⟩

theorem exists_list {𝒵 : Set (P → ℝ)} {z : Deg H} {k : ℕ} (few : 𝒵.encard ≤ k) (sub : ∀ u ∈ 𝒵, u ∈ Deg H) (mem : z.1 ∈ 𝒵) : ∃ f : Fin (k + 1) → Deg H, f 0 = z ∧ range (f · |>.1) = 𝒵 := by
  have := (finite_of_encard_le_coe few).fintype
  have : Nonempty 𝒵 := ⟨⟨_, mem⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := 𝒵) (β := Fin k) ((Nat.cast_le.1 ((coe_fintypeCard 𝒵).trans_le few)).trans (Fintype.card_fin k).ge)
  exact ⟨Fin.cons z fun i => ⟨_, sub _ (Function.invFun e i).2⟩, rfl, (range_subset_iff.2 (Fin.cases mem fun i => (Function.invFun e i).2)).antisymm fun u m =>
    ⟨(e ⟨u, m⟩).succ, congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨u, m⟩)⟩⟩

theorem PolarisationChoice.StepScaleParameters.large (s : p.StepScaleParameters) {N y : ℝ} (two : 2 ≤ N) (pos : 0 < y) (le : y • majorant ≤ p.h.1) : ∃ x > (0 : ℝ), x • H.1 ≤ (s.degree N).1 := by
  obtain ⟨⟨M, l⟩, x0, e0, -⟩ := And.intro (Divisors.exists_le (u := H.1) H.2) s.pos
  refine ⟨s.e * s.x * y / (|M| + 1), by positivity, fun v => ?_⟩
  obtain ⟨A, R, Z, -⟩ := p.signs v
  have y0 := x0.trans_le s.le.1; have := majorant_pos v
  change _ * H.1 v ≤ s.e * (p.A.1 v + s.x * p.h.1 v + s.y * p.R.1 v + s.x * N * p.Z.1 v)
  grw [(le_of_abs_le (l v)).trans (mul_le_mul_of_nonneg_right ((le_abs_self M).trans (lt_add_one _).le) this.le), ← A, ← R, ← Z, ← show y * majorant v ≤ _ from le v]
  exact le_of_eq (by field_simp; ring)

theorem PolarisationChoice.StepScaleParameters.caps (s : p.StepScaleParameters) {N k a B : ℝ} {t 𝒵} (two : 2 ≤ N) (large : 1 ≤ k * s.e) (pos : 0 < B) {l : ℝ} (le : l ≤ k)
    (bound : Far.WingBlurStep.Bound D.slow t 𝒵 ((2⁻¹ : ℝ) • (p.Q + p.h + p.R + N • p.Z)) (p.A.1 + (s.y • p.R.1 + (s.x * N) • p.Z.1)) Far.WingBlurStep.root k a) :
    Far.Long.Caps D.slow (B⁻¹ • t) 𝒵 (p.plain N) (s.degree N) (l * √·) (B⁻¹ * (cost d 1 * a)) := fun Y E m fine firm _ => by
  have key := (bound (s.degree N) ⟨s.ample two, (s.under_half two).1⟩ fun v => by
    obtain ⟨⟨A, R, Z, -, h, -⟩, x0, -⟩ := And.intro (p.signs v) s.pos
    have y0 := x0.trans_le s.le.1
    change p.A.1 v + (s.y * p.R.1 v + s.x * N * p.Z.1 v) ≤ k * (s.e * (p.A.1 v + s.x * p.h.1 v + s.y * p.R.1 v + s.x * N * p.Z.1 v))
    grw [← mul_assoc k, ← large]; linarith only [mul_nonneg x0.le h]).more (((s.under_half two).1.add (cvx (s.ample two))).congr (sub_add_cancel ..)) (s.under_half two).2 fine
    ⟨firm.1, firm.2, fun θ i => (firm.3 θ i).trans (by have := firm.1; change _ ≤ m * (k * √θ); gcongr)⟩ trivial
  change |B⁻¹ * Summit.Transport.value t E| ≤ _
  grw [abs_mul, key, abs_of_pos (inv_pos.2 pos), mul_assoc B⁻¹]

set_option maxHeartbeats 1600000 in
theorem Data.HasRanks.step (reads : D.HasRanks slack) (alone : D.other ≠ 0 ∨ D.rest = 0) :
    Far.WingBlurStep.Step X (D.slowFactor slack) ((𝓝 1 ⊓ 𝓟 (D.footed.labels univ)).map D.turns) (D.π majorant) D.rest D.footed.size := by
  classical
  let := D.hosts.consts
  obtain ⟨l, R, N, K, C, l0, long, wide, C0, reads⟩ := reads
  obtain ⟨C', C1, Λ, Λ1, blurs⟩ := D.exists_blur (by omega) wide
  obtain ⟨s, blurs, ⟨s0, s₁⟩, ⟨-, s₂⟩, -, s₃⟩ := (blurs.and ((eventually_mul 1 one_pos).and
    ((eventually_mul (cost d 1) one_pos).and (eventually_mul (cost d 1 * cost d 1) one_pos)))).exists
  have d0 := d.cast_nonneg (α := ℝ); have K0 := K.cast_nonneg (α := ℝ); have c₁ := cost_twist_constant_pos d 1
  obtain ⟨K₁, covers, lo, hi⟩ := ((exists_thinly X (K := K + d + 5) (by positivity)).and
    ((eventually_ge_atTop (K + d + 5 + 3 : ℝ)).and (eventually_ge_atTop ((d + 2) * (K + d + 5 + 8) : ℝ)))).exists
  obtain ⟨k, modules, k1⟩ := ((Far.Fine.exists_module X (K := K₁) (by linarith only [lo, d0, K0])).and (eventually_ge_atTop 1)).exists
  obtain ⟨w, w0, C₂, p₂, modules⟩ := modules s s0
  have kill : 0 < Join.torsionSplittingConstantCost d (R + 1) := by unfold Join.torsionSplittingConstantCost Ranks.weight; positivity
  refine fun m => ⟨1 ⊔ (C * ((cost d 1 + 1) * Λ + 1) + 2) / w, le_sup_left, k * (2 * (K + d + 5)), one_le_mul_of_one_le_of_one_le k1 (by linarith only [d0, K0]), fun b₀ _ => ?_⟩
  obtain ⟨B, B0, reads⟩ := reads m b₀
  obtain ⟨ε, ⟨ε0, ε₁⟩, ⟨-, ε₂⟩, ⟨-, ε₃⟩, -, ε₄⟩ := ((eventually_mul C' one_pos).and ((eventually_mul (B * C * C') one_pos).and
    ((eventually_mul (Join.torsionSplittingConstantCost d (R + 1) * 2 * C * C') one_pos).and (eventually_mul (B * Join.torsionSplittingConstantCost d (R + 1) * 2 * C * C') one_pos)))).exists
  obtain ⟨δ, ⟨-, δ₁⟩, δ₂⟩ := ((eventually_mul B one_pos).and (Ioc_mem_nhdsGT (show (0 : ℝ) < (l : ℝ)⁻¹ by positivity))).exists
  obtain ⟨δ₀, mem, u, u0, ε₀, ⟨ε₀0, ε₀1⟩, reads⟩ := reads ε ε0
  obtain ⟨ζ, ⟨ζ0, ζ₁⟩, -, ζ₂⟩ := ((eventually_mul (2 * C₂) mem.1).and (Ioc_mem_nhdsGT one_half_pos)).exists
  refine ⟨ε₀, ε₀0, ζ, ζ0, fun β near edge ⟨edge0, edge1⟩ => Eventually.frequently ?_⟩
  obtain ⟨cell, near, reads⟩ := reads β near
  obtain ⟨μ, blurs⟩ := blurs near u0 ε0 ε₁ mem
  obtain ⟨z, ⟨x₀, x0, blurs⟩, z0 : 0 < z, z₁⟩ := (blurs.and (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ((Finset.Icc 1 N).eventually_all.2 fun (i : ℕ) _ =>
    ((continuous_const_mul (μ * (i : ℝ) ^ (2 * frank n - 2) * 7)).tendsto 0).eventually_lt_const (u := Join.torsionSplittingConstantCost d (R + 1) * (2 * (C * (C' * ε))))
      (by rw [mul_zero]; positivity))))).exists
  obtain ⟨ξ, ξ0, reads⟩ := reads edge ⟨edge0, edge1.trans ζ₂⟩ x₀ x0
  obtain ⟨T, ⟨T0, Tξ⟩, Tz, short, blurs⟩ := blurs ξ ξ0
  obtain ⟨κ, reads, plan, -, half⟩ := (reads.and (D.exists_uniform_degree_choice.and (eventually_rat_mul 1 one_half_pos))).exists
  filter_upwards [reads, plan, blurs] with j reads plan blurs
  obtain ⟨r, reads, plan, r0 : 0 < r⟩ := (reads.and (plan.and self_mem_nhdsWithin)).exists
  obtain ⟨J, own⟩ := Divisors.exists_le (D.hosts.convex j)
  filter_upwards [reads, plan] with H reads plan tall same big h am size more a₀ pos
  obtain ⟨y, reads, plan, y₀⟩ := ((reads tall same am size).and ((plan big am (le_trans (majorant_pos · |>.le) size.1) pos).and (Ioc_mem_nhdsGT one_pos))).exists
  refine ⟨y, y₀, fun V eV => ?_⟩
  filter_upwards [reads, Ioc_mem_nhdsGT T0, eventually_mul 2 (y := (l : ℝ)⁻¹)] with Δ reads Δ₀ ⟨_, Δ₁⟩ ρ k₀ k₀1
  obtain ⟨M, eM⟩ : ∃ M, M = |J| + 2 * (K + d + 5) + 1 := ⟨_, rfl⟩
  have M1 : 1 ≤ M := eM ▸ le_add_of_nonneg_left (by positivity)
  have cast : Tendsto ((↑) : ℚ → ℝ) (𝓝[>] 0) (𝓝 0) := (Rat.continuous_coe_real.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have fast : Tendsto (fun θ : ℚ => 2 * (8 + 2 * M) * k₀ * θ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using cast.const_mul (2 * (8 + 2 * M) * k₀), (eventually_rat_mul 1 one_pos).mono fun θ ⟨_, _⟩ => mem_Ioi.2 (by positivity)⟩
  have slim := (ρ.6.comp fast).const_mul (2 * C₂ * k₀)
  obtain ⟨θ, ⟨θ0, θ₁⟩, ⟨-, θ₂⟩, θ₃⟩ := ((eventually_rat_mul 4 one_pos).and ((eventually_rat_mul (2 * (8 + 2 * M) * k₀) one_pos).and ((Finset.Icc 1 N).eventually_all.2 fun (i : ℕ) m =>
    (((((((cast.const_mul 3).const_sub (i : ℝ)).pow (2 * frank n - 2)).const_sub ((i : ℝ) ^ (2 * frank n - 2))).mul_const C₂).add
      ((slim.add_const (7 * z)).const_mul ((i : ℝ) ^ (2 * frank n - 2)))).const_mul (μ : ℝ)).eventually_lt_const (lt_of_eq_of_lt (by ring) (z₁ i m))))).exists
  have y0 := y₀.1
  refine ⟨1 ⊔ ((θ * r * y / 4)⁻¹ ⊔ (δ ^ 2 / 2)⁻¹), le_sup_left, fun Z ⟨_, inner⟩ base I S good finite ⟨e, among, single⟩ small x x0 x' ⟨x₁, x₂⟩ a a1 bound => ?_⟩
  obtain ⟨p, rfl, rfl, rfl, eh, rfl⟩ := plan inner.1 base
  obtain rfl : V = p.Q + p.h + p.R := Subtype.ext (eV.trans (by rw [eh, ← p.rest]; rfl))
  obtain ⟨x'', x'le, ex, lone⟩ : ∃ t, (x ≤ t ∧ t ≤ 1) ∧ x' • D.rest = t • p.R.1 ∧ (D.other ≠ 0 ∨ p.R = 0 ∧ t = x) := alone.symm.elim
    (fun e => ⟨x, ⟨le_rfl, x₁.trans x₂⟩, by simp [p.rest, e], .inr ⟨Subtype.ext (p.rest.trans e), rfl⟩⟩) fun e => ⟨x', ⟨x₁, x₂⟩, by rw [p.rest], .inl e⟩
  simp only [ex] at bound ⊢
  obtain ⟨t, rfl, rfl, et, rfl⟩ : ∃ t : p.StepScaleParameters, t.x = x ∧ t.y = x'' ∧ t.e = θ * p.r * y / 4 ∧ t.θ = θ :=
    ⟨⟨x, x'', _, θ, ⟨x0, by positivity, by positivity⟩, x'le, ⟨by linarith only [mul_le_of_le_one_right (show (0 : ℝ) ≤ θ * p.r by positivity) y₀.2], by linarith only [θ₁], by linarith only [half]⟩,
      ((((Cvx.of (a := h - (p.A + p.R)) (by rwa [← p.rest] at more)).add p.cR).add ((Cvx.of (a := p.A) (D.half.pull Divisors.majorant_mem)).smul (x := 1 - θ * p.r)
        (by nlinarith only [θ₁, p.slack.1, p.slack.2]))).smul y0.le).congr (b := p.h - (4 * (θ * p.r * y / 4)) • p.A) (by rw [eh]; module), lone⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨count, few⟩ := good.few
  have := S.countable
  by_contra bad
  obtain ⟨ν, top, all⟩ := exists_seq_forall_of_frequently ((not_eventually.1 bad).and_eventually (bound.and (small.and (few.and ((S.top.eventually_ge_atTop 2).and
    ((S.top.const_mul_atTop x0).eventually_ge_atTop 1))))))
  clear bad bound small few
  choose bad bound small few two deep using all
  simp only [Far.WingBlurStep.BoundOn, Far.Long.Caps, not_forall, not_le] at bad
  choose v under above Y E weight fine firm even large using bad
  have cZ i := p.cZ.smul (zero_le_two.trans (two i))
  have less i {g} (cv : Cvx (g - Δ • S.N (ν i) • p.Z)) : AreSmall X.self (S.𝒵 (ν i)) g := fun u m => (small i u m).imp_right <| .imp fun u => .imp_right fun dom =>
    ⟨(cv.add (.of (a := (Δ * S.N (ν i)) • p.Z + u) dom.1)).congr (b := g + u), (cv.add (.of (a := (Δ * S.N (ν i)) • p.Z - u) dom.2)).congr (b := g - u)⟩
  have polar i := t.polar_le (K := K + d + 5) (two i) (by positivity) (abs_nonneg J)
    (fun v => (le_of_abs_le (own (D.pr v))).trans (mul_le_mul_of_nonneg_right (le_abs_self J) (majorant_pos _).le)) (above i)
  rw [← eM] at polar
  have ray i {y} (le : y ≤ 2 * (K + d + 5 : ℝ)) := (p.cQ.add (cvx p.ample)).add ((p.cR.add (cZ i)).smul (sub_nonneg.2 le))
  obtain ⟨ω, lim, modules⟩ := modules ρ k₀ k₀1 ((M * k₀)⁻¹ * t.x) ⟨by positivity, (mul_le_of_le_one_left x0.le
    (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le M1 k₀1))).trans (x₁.trans x₂)⟩
  choose F G chi sized isDeep evenly dims thin using fun i => modules (p := p.Q + p.h + (2 * (K + d + 5 : ℝ)) • (p.R + S.N (ν i) • p.Z)) big
    (ample_of p.ample one_pos (p.cQ.add ((p.cR.add (cZ i)).smul (x := 2 * (K + d + 5)) (by positivity))).congr _)
    (less i (((ray i (y := 1) (by linarith only [K0, d0])).add p.cR).add ((cZ i).smul (x := 1 - Δ) (by linarith only [Δ₀.2, short]))).congr)
    ((p.cQ.add (cvx p.ample)).smul (x := k * (2 * (K + d) + 9)) (by positivity)).congr (fine i) (under i) (firm i)
    (by rw [mul_smul, inv_smul_le_iff_of_pos (by positivity), mul_smul M]; exact (polar i).2)
  obtain ⟨η, reads, η0, ηT⟩ := ((reads p ⟨rfl, rfl, rfl, eh, inner⟩ _ single (finite D.slow) e fun _ => rfl).and (Ioc_mem_nhdsGT T0)).exists
  obtain ⟨b, eK, eT, eη, es, covers⟩ := covers s lim ⟨T0, by linarith only [short]⟩ η0
  obtain ⟨Φ, tolerates, reads⟩ := reads b eK (eT ▸ Tξ) eη (by linarith only [es, s₁]) (es ▸ s₂) (by rwa [es, ← mul_assoc]) (count + 1)
  obtain ⟨𝓛, heights, blurs⟩ := blurs b eK eT (eη ▸ ηT) es (count + 1) Φ tolerates
  obtain ⟨𝓑, has, backs⟩ := t.exists_heights (b := b) (by omega) heights (by linarith only [eK, d0, show (N + 3 : ℝ) ≤ K from mod_cast wide])
  choose list first whole using fun i => exists_list (few i).1 (fun u m => let ⟨_, g, e, _⟩ := small i u m; e ▸ g.2) (among (ν i))
  have K2 : 2 ≤ b.K := by linarith only [eK, K0, d0]
  rw [← eK] at even sized isDeep evenly dims thin polar lo hi
  simp only [← eK] at ray
  let scales : Scales := ⟨(S.N <| ν ·.2), (two ·.2), fun _ => S.top.comp (top.mono_left Nat.hyperfilter_le_atTop)⟩
  have third : b.T ≤ 1 / 3 := by linarith only [eT, short]
  choose cover thinly keeps using fun q : Level => covers ((p.geometry scales third K2).degrees q) (𝒵 := range (list q.2 · |>.1)) (M := fun _ => G q.2) (fun _ => ⊥) (b.step_spec d).1
    fun _ => (whole q.2).symm ▸ isDeep q.2
  let W : Covering p scales b T (count + 1) := ⟨eT.symm, third, K2, _, fun o q => list q.2 o, fun o q => by
    obtain ⟨pos, g, e, dom⟩ := less q.2 (g := b.T • S.N (ν q.2) • p.Z) ((cZ _).smul (sub_nonneg.2 (Δ₀.2.trans eT.ge))).congr _ ((whole _).le ⟨o, rfl⟩)
    exact ⟨pos, Subtype.ext e ▸ dom⟩, _, _, cover⟩
  have equal (i g) (m : In (b.range d) (p.Q + p.h + (2 * b.K) • (p.R + S.N (ν i) • p.Z)) g) : Summit.Model.dim (G i) g = (F i).obj.chi g :=
    (dims i g (m.mono ((p.geometry scales third K2).degrees (0, i)).cp hi)).1
  have level (q : Level) (g) (cv : Cvx g) (le : Cvx (b.K • (p.Q + p.h + (2 * b.K) • (p.R + S.N (ν q.2) • p.Z)) - (g + edge • p.R))) :
      Summit.Model.dim ((cover q).N true) g ≤ Summit.Model.reach ((cover q).N true) g (g + edge • p.R) 1 + δ₀ := by
    have cR := p.cR.smul edge0.le
    have pos := smul_nonneg edge0.le p.R0
    rw [(cover q).dim true g, (keeps q true).1 g (g + edge • p.R) (by rw [add_sub_cancel_left]; exact pos)]
    refine (evenly q.2 (a := g) (g := edge • p.R) ζ ⟨ζ0.le, by linarith only [ζ₂]⟩ (In.mono (K := b.K) (.of cv ?_) ((p.geometry scales third K2).degrees q).cp (by linarith only [lo]))
      pos (.of cR ?_) (even q.2 (edge • p.R) (congrArg (edge • ·) p.rest))).trans (add_le_add le_rfl ζ₁)
    exacts [(le.add cR).congr, ((((ray q.2 (y := 1) (by linarith only [K2])).add (cZ q.2)).smul ζ0.le).add (p.cR.smul (sub_nonneg.2 edge1))).congr]
  obtain ⟨value, lim, rank⟩ := reads 𝓑 W (ν ·.2) (Y := fun q => (Y q.2).flat) (F ·.2) (fun _ => top.mono_left Nat.hyperfilter_le_atTop) ⟨0, (first ·.2)⟩
    (fun q => ⟨rfl, fun _ => equal q.2⟩) (fun q => (sized q.2).imp_right (·.trans es.ge)) level
  have Θ : 2 * (8 + 2 * M) * k₀ * t.θ ∈ Ioc 0 1 := ⟨by positivity, θ₂⟩
  have ρ0 := Θ.1.trans_le (ρ.3 Θ.1.le Θ.2)
  have cone (o) (i) : (p.R + S.N (ν i) • p.Z - list i o).1 ∈ D.half.cone := mem_of_eq_of_mem (s := (D.half.cone : Set (P → ℝ))) (by rw [← p.rest]; push_cast; module)
    (add_mem (add_mem D.rest_mem (D.mem_cone ((few i).2 _ ((whole _).le ⟨o, rfl⟩)).1.1))
      (D.half.cone.smul_mem (mul_nonneg (sub_nonneg.2 ε₀1) (zero_le_two.trans (two i))) (D.mem_cone inner.1)))
  have obeys (i) : p.Obeys (S.N (ν i)) l {(e (ν i)).1} (range fun o => (list i o).1) (B⁻¹ • S.t (ν i)) (t.degree (S.N (ν i))) δ (B⁻¹ * (cost d 1 * a)) := by
    rw [whole i]
    obtain ⟨x, y⟩ := t.under_half (two i)
    exact ⟨less i (((y.add (((p.cQ.add (cvx p.ample)).add p.cR).smul (x := 2⁻¹) (by simp))).smul (x := (l : ℝ)⁻¹) (by positivity)).add
      ((cZ i).smul (x := (l : ℝ)⁻¹ / 2 - Δ) (by linarith only [Δ₁]))).congr, singleton_subset_iff.2 (among _),
      ⟨t.ample (two _), t.large (two _) y0 (eh ▸ smul_le_smul_of_nonneg_left size.1 y0.le), (y.add x).congr (sub_add_sub_cancel ..)⟩,
      t.caps (two _) ((inv_le_iff_one_le_mul₀ t.pos.2.1).1 (et ▸ le_sup_of_le_right le_sup_left)) B0 (le_sup_of_le_right le_sup_right) (bound i)⟩
  have bears (q) : t.Bears (scales.N q) (b.K + 3) ((p.geometry scales third K2).degrees q) (G q.2) (C₂ * (k₀ * ρ.f (2 * (8 + 2 * M) * k₀ * t.θ))) C₂ := fun g inside => by
    let γ := (p.geometry scales third K2).degrees q
    refine ⟨(dims q.2 g (inside.mono γ.cp lo)).2, fun y m => ?_⟩
    obtain ⟨cv, dom, le⟩ := t.step_le (u := γ.u) (g := γ.p) (Θ := 2 * (8 + 2 * M) * k₀ * t.θ / 2) (two q.2) (deep q.2) γ.cu
      ⟨γ.le, (add_le_add le_rfl (smul_le_of_le_one_left p.le.1 (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (q.1.2.cast_nonneg (α := ℝ)))))).trans (add_right_comm ..).le⟩
      ((ray q.2 (y := 4) (by linarith only [K2])).congr (b := p.Q + p.h + (2 * b.K) • (p.R + S.N (ν q.2) • p.Z) - (4 : ℝ) • (p.R + S.N (ν q.2) • p.Z))) m (above q.2) (polar q.2)
      (zero_le_one.trans M1) (by linarith only [mul_le_mul_of_nonneg_right (show 3 ≤ (8 + 2 * M) * k₀ by nlinarith only [k₀1, M1]) t.pos.2.2.le])
    exact (thin q.2 _ Θ (inside.mono γ.cp lo) cv dom (le.trans_eq (by module))).imp_right fun k m => k (m.mono γ.cp lo)
  have high := rank.value_le t thinly (z := ⟨z, z0.le⟩) (y := ⟨C₂ * (k₀ * ρ.f (2 * (8 + 2 * M) * k₀ * t.θ)), by positivity⟩) (s₀ := ⟨C₂, p₂.le⟩) (κ := μ) (Λ := Λ)
    (a := B⁻¹ * (cost d 1 * a)) long (le_mul_of_one_le_left ε0.le C1) (by positivity) δ₂ (by positivity) (by linarith only [ε₃, Λ1]) has backs
    (blurs (W.isRun 𝓑 ∅ fun _ => ∅) freeCoverPerm rfl) (cone · ·.2) (obeys ·.2) bears fun i m => lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (show z + 2 * (C₂ * (k₀ * ρ.f (2 * (8 + 2 * M) * k₀ * t.θ))) + 5 * b.η + z ≤
        2 * C₂ * k₀ * ρ.f (2 * (8 + 2 * M) * k₀ * t.θ) + 7 * z by linarith only [eη, ηT, Tz]) (by positivity))) μ.2) (θ₃ i m)
  have low : (C * ((cost d 1 + 1) * Λ + 1) + 2) * a ≤ |B * value| := ge_of_tendsto' lim.abs fun q => by
    have := (firm q.2).1
    change _ ≤ |S.t (ν q.2) (F q.2).obj.chi|
    grw [chi, map_smul, smul_eq_mul, abs_mul, abs_of_pos (div_pos w0 this), ← show _ ≤ |S.t (ν q.2) (E q.2).obj.chi| from (large q.2).le, ← le_sup_right]
    exact le_of_eq (by field_simp)
  rw [abs_mul, abs_of_pos B0] at low
  linarith only [low, mul_le_mul_of_nonneg_left high B0.le, ε₂, a1, mul_le_mul_of_nonneg_left (ε₄.trans a1) C0.le,
    mul_le_mul_of_nonneg_left (δ₁.trans a1) (show 0 ≤ C * Λ by positivity), mul_inv_cancel_left₀ B0.ne' (C * cost d 1 * a * Λ)]

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
