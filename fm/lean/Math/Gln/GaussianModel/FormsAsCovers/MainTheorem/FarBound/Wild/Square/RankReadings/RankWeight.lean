import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SheetRank

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Summit.Robustness.Join
open Grand.Variety (late ev od emb)
open Diagonal.Seeds (twice)
open Set (Icc)
open scoped ENNReal NNReal Grand.Volume

variable {P I : Type} [Divisors P] {d n r k N : ℕ} [NeZero d] {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready Ω n} {D : Data X c} {H : (convex P).Convex}

theorem exists_heights {𝓠 : Finset ℚ} {ζ : ℚ} {θ : ℝ} (sub : ∀ ⦃x⦄, x ∈ 𝓠 → (x : ℝ) ∈ Icc (1 / 8 : ℝ) (r + 1)) (mem : ζ ∈ Icc 0 1) (pos : 0 < θ) : ∃ 𝓛 : Finset ℚ,
    (∀ x ∈ 𝓛, (x : ℝ) ∈ Icc (1 / 16 : ℝ) (2 * r + 3)) ∧ (∀ x ∈ Icc (1 / 16 : ℝ) (2 * r + 5 / 2), ∃ y ∈ 𝓛, (y : ℝ) ∈ Icc x (x + θ)) ∧ ∀ x ∈ 𝓠, x ∈ 𝓛 ∧ x + ζ ∈ 𝓛 := by
  obtain ⟨𝓛, inside, dense⟩ := exists_mesh (a := 1 / 16) (b := 2 * r + 3) (by linarith [r.cast_nonneg (α := ℚ)]) pos
  push_cast at inside dense
  have z : (0 : ℝ) ≤ ζ ∧ (ζ : ℝ) ≤ 1 := mod_cast mem
  have := r.cast_nonneg (α := ℝ)
  refine ⟨𝓛 ∪ (𝓠 ∪ 𝓠.image (· + ζ)), Finset.forall_mem_union.2 ⟨inside, Finset.forall_mem_union.2 ⟨fun x m => by have := sub m; grind,
    Finset.forall_mem_image.2 fun x m => by have := sub m; push_cast; grind⟩⟩, fun x m => ?_, by simp +contextual⟩
  obtain ⟨a, -, b, i, k, l⟩ := dense x ⟨m.1, by linarith [m.2]⟩
  exact ⟨b, Finset.mem_union_left _ i, k.2, by linarith [k.1]⟩

variable (p : PolarisationChoice D H) (S : Robustness.Scale I H)

variable {p} in
theorem big_fibre (large : Diagonal.IsLarge p.h.1) : D.slow.IsBig (fibre p).1 := (large_fibre large).isBig (ample_fibre p).nef le_rfl

theorem eventually_deep (N : ℝ) : ∀ᶠ i in S.l, (fibre p).1 + N • D.footed.size ≤ (slowLevel p S i).p := by
  obtain ⟨a, z, l⟩ := p.base.2
  refine (S.top.eventually_ge_atTop (2 * (|N| * a))).mono fun i k => add_le_add le_rfl ((smul_le_smul_of_nonneg_right (le_abs_self N) (Data.nonneg D.size_mem)).trans
    ((smul_le_smul_of_nonneg_left l (abs_nonneg N)).trans ((smul_smul ..).trans_le (smul_le_smul_of_nonneg_right (b := p.Z.1) ?_ (Data.nonneg p.base)))))
  linarith only [k, le_height S i]

variable (D) in
set_option maxHeartbeats 1000000 in
theorem exists_weighs (K : ℕ) : ∃ k R r : ℕ, (k + 2 * D.footed.e + 3 + 2 * (D.d₀ + 2) ≤ R ∧ R < r ∧ K ≤ R) ∧ ∃ C₀ > (0 : ℝ), ∃ C : ℝ,
    ∀ {H I} (p : PolarisationChoice D H) (S : Robustness.Scale I H) {t} {z : I → Deg H} {cell} {η : ℝ≥0} {ξ : ℝ},
    Diagonal.IsLarge p.h.1 → (∀ i, S.𝒵 i = {(z i).1}) → D.HasMargin (fibre p) D.rest p.κ → (∀ ε ≥ 0, Compare.HasNearQuotientTests D.footed.map S.l (slowLevel p S) t (lag d) 1 ε) →
    (∀ᶠ i in S.l, Summit.Transport.AreSmall D.slow.self (S.𝒵 i) ((k + 1 : ℝ)⁻¹ • (slowLevel p S i).p)) → IsCompact (cell : Set (Blur.Diagonal.Label n)) → 0 < η → 0 < ξ →
    ∃ δ > (0 : ℝ≥0), ∀ (m K₂ Λ s : ℝ≥0) (b : ℝ) (bound), ∀ η₂ > 0, ∀ a ≥ (0 : ℚ), ∀ w ∈ Set.Ioc (0 : ℚ) (1 / 32), ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ (𝓐 : _) (𝓛 : Finset ℚ),
    (∀ x ∈ 𝓛, (x : ℝ) ∈ Icc (1 / 16 : ℝ) (2 * r + 3)) ∧ (∀ x ∈ Icc (1 / 16 : ℝ) (2 * r + 5 / 2), ∃ y ∈ 𝓛, (y : ℝ) ∈ Icc x (x + 5 * θ)) ∧
    ∀ {T} (Γ : Course (2 * r + d + 3) p S) {σ} (υ : c.𝔾 → Whole.Level → Deg H), Join.Reads levels Γ.level Γ.copier (fun q => t (Γ.s q)) σ → (∀ i, Ranks.IsRank levels (L := Γ.stage) K (σ i)) →
    (∀ g q, (υ g q).1 = D.tilt p.κ q.1.1 g) → letI := D.hosts.consts; ∀ {U : Middle.Input Γ.scene T m} {𝓑 level place} {Good : Bool → Prop} {v : Bool → ℝ}, Γ.Suits k R z U →
    U.IsRuled r Λ Γ.toOver 𝓑 level (5 * θ) r Γ.polar → U.IsPlanar Λ 𝓑 level D.rest (fun q => (Γ.level q).Z) 𝓛 place →
    ∀ u ≤ (1 / 16 : ℚ), (∀ j, Good j → ∀ g : c.𝔾, g.1 ∈ Subtype.val '' cell → ∀ e ∈ Icc 0 u,
      U.HasSide 𝓑 level r j a e η (X₁ := D.slow) (twice (D.label (D.lift g⁻¹))).toRingHom (origins D g · |>.2) (fun x q => (x : ℝ) • Γ.polar q + (x : ℝ) • υ g q)
        (Γ.IsTrue σ k (R + 1) r (5 * θ) ξ b s (v j) (δ / 2) η bound)) →
    WeighsForRank U (fun M => σ true fun q => (slower H D.same).res (M q)) (fun j M => Ranks.irr (L := Γ.stage) levels j fun q => (slower H D.same).res (M q)) K Good v
      {g | g.1 ∈ Subtype.val '' cell} u a (C₀ * η) C ⟨w, r + 1 + a, ↑(δ / 100), K₂, η₂, 𝓐, 𝓛⟩ := by
  obtain ⟨⟨k₁, letters⟩, k₂, k0, cancel⟩ := And.intro (exists_letters D) (exists_cancel d)
  obtain ⟨R, ⟨C₁, letters⟩, high⟩ := (((tendsto_add_atTop_nat 1).eventually letters).and (eventually_ge_atTop (K + k₁ + k₂ + d + 2 * D.footed.e + 3 + 2 * (D.d₀ + 2)))).exists
  obtain ⟨C₂, cancel⟩ := cancel (R + 1) (by omega)
  obtain ⟨r, letters, long, power⟩ := ((letters (2 * (R + 1))).and ((eventually_gt_atTop (2 * (R + 1) + d)).and (eventually_ge_atTop (2 ^ (d + 1))))).exists
  refine ⟨k₁ + k₂, R, r, by omega, |C₁| * 24 + 1 + r * r * 24, by positivity, 1 + 2 * (C₂ * torsionSplittingConstantCost d (R + 1)), ?_⟩
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ : K ≤ r ∧ r ≤ 2 * r + d + 3 ∧ K ≤ 2 * (R + 1) ∧ R < 2 * r + d + 3 ∧ k₂ ≤ 2 * r + d + 3 ∧ 2 * (R + 1) + d + 1 ≤ 2 * r + d + 3 := by omega
  intro H I p S t z cell η ξ large eq margin settles small compact η0 ξ0
  obtain ⟨δ, ⟨δ0, δη⟩, grids⟩ := exists_grid (r := r) (η := 12 * (2 * η)) (by omega) (by positivity) ξ0
  refine ⟨δ, δ0, fun m K₂ Λ s b bound η₂ η₂0 a a0 w mw => ?_⟩
  obtain ⟨B, step⟩ := Middle.Input.Sheet.eventually_isStep c.toSetup (r + 1 + a) m K₂ (δ := δ / 100) mw.1 (by positivity)
  obtain ⟨e₀, step, tiny⟩ := (step.and (((Rat.continuous_coe_real.tendsto 0).eventually_le_const (u := η₂) (by simpa)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨ζ, ζ0, ζ1, next⟩ := ((eventually_le_nhds (one_pos (α := ℚ))).and
    (((Rat.continuous_coe_real.tendsto 0).const_mul (Λ : ℝ)).eventually_le_const (u := (e₀ : ℝ)) (by simpa using step.pos.1))).exists_gt
  filter_upwards [grids, (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul 5).const_mul (Short.slope (2 * frank n - 2) r K₂ m Λ : ℝ)).eventually_lt_const
    (u := ((δ / 2 : ℝ≥0) : ℝ)) (by simpa), Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 160 by norm_num)] with θ ⟨𝓠, θ0, g₂, g₃, g₄, g₅, sparse⟩ slope mesh
  obtain ⟨𝓛, inside, dense, contains⟩ := exists_heights (Finset.forall_mem_image.1 g₄) ⟨ζ0.le, ζ1⟩ (by positivity : 0 < 5 * θ)
  let size := Short.bound d (2 * frank n - 2) (2 * r + d + 3) K₂ m
  let Z : Budget r := ⟨⟨_, θ, ξ, δ, _, θ0, g₂, g₃, g₄, g₅⟩, 𝓠, rfl, sparse, p.κ, e₀, step.pos.1, k₁, R + 1, max b (size (d + 2)), s, B, bound ⊔ size⟩
  have less {j : ℝ} (pos : 0 < j) (le : j ≤ (k₁ + k₂ : ℕ) + 1) := small.mono fun i h => Values.small_of_le h (slowLevel p S i).ample.nef (inv_anti₀ pos le)
  obtain ⟨𝓐, main⟩ := letters (l := S.l) (t := t) Z (slowFrame S large) rfl rfl rfl rfl compact (big_fibre large) margin (Rat.cast_pos.2 ζ0) (eventually_deep p S)
    (less (by positivity) (by simp [Z])) (settles 0 le_rfl) ⟨le_rfl, zero_le_one⟩ s.2 ((zero_mul _).trans_le Z.η.2)
  have more : η ≤ 12 * (2 * η) := (le_mul_of_one_le_left' one_le_two).trans (le_mul_of_one_le_left' (by norm_num))
  have little : 8 * (δ / 100) < δ / 9 ∧ δ / 100 < 2 * η := by
    clear * - δ0 δη; simp only [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe] at δ0 δη ⊢; push_cast at δ0 δη ⊢; constructor <;> linarith
  have total : (r * (r * (δ / 100 : ℝ≥0)) + (C₁ * (12 * (2 * η) : ℝ≥0) + η) : ℝ) ≤ (|C₁| * 24 + 1 + r * r * 24) * η := by
    clear * - δη; grw [div_le_self (zero_le (a := δ)) (by norm_num), δη]
    push_cast; linarith only [mul_le_mul_of_nonneg_right (le_abs_self C₁) η.coe_nonneg]
  replace mesh : 5 * θ ∈ Icc 0 (1 / 32) := ⟨by linarith only [mesh.1], by linarith only [mesh.2]⟩
  replace less := less (j := k₂) (Nat.cast_pos.2 k0) (by push_cast; linarith only [k₁.cast_nonneg (α := ℝ)])
  have cost : 0 < (|C₁| * 24 + 1 + r * r * 24) * η ∧ 0 < torsionSplittingConstantCost d (R + 1) := by clear * - η0; unfold torsionSplittingConstantCost Ranks.weight; constructor <;> positivity
  refine ⟨𝓐, 𝓛, inside, dense, ?_⟩
  let := D.hosts.consts
  intro T Γ σ υ reads rank tilt
  have poised : Γ.RanksReadTest (2 * (R + 1)) Z t cell 𝓐 𝓛 Λ C₁ σ ζ := ⟨main, ⟨ζ0, next⟩, contains, rfl, reads, (rank · |>.mono n₁), long, power⟩
  have lim := Whole.tendsto_levels Γ.deep
  have pos (q) : 0 ≤ (Γ.polar q).1 := ((slowFrame S large).base.mem (Γ.s q)).1.trans ((slowFrame S large).base.mem _).2
  have up := (lim.eventually small).mono fun q h => And.intro (pos q) fun g m => (h g m).1
  intro U 𝓑 level place Good v suits ruled plane u u1 sides
  refine reweighted_of (E := Γ.scene) (fun i => (Γ.isRank (poised.rank i)).mono n₂) (fun j i => (Γ.isRank (Γ.isRank_irr poised.long j i)).mono n₂) cost.1
    (Finset.Icc_subset_Icc_right n₃) (fun j good F built ν g mem M alike e twist => ?_) fun F built M good src x x0 reg => ?_
  · have key := poised.sheet (k := k₁ + k₂) (b := b) (bound := bound) (η := η) (R := R) (tilt g) mem ⟨le_self_add, le_sup_left, le_sup_left, more⟩ eq up step a0 tiny
      ⟨twist.1, twist.2.trans u1⟩ mw.2 little rfl rfl n₄ mesh slope ⟨le_sup_right, le_sup_right⟩ suits ruled plane built alike (sides j good g mem e twist)
    exact ⟨fun i => (key.1 i).trans total, fun j i => (key.2 j i).trans total⟩
  have killed := Γ.eventually_killed (k := k₂) (R := R) eq n₅ x0 up ⟨suits.1, fun j i => suits.2 j ⟨i.1, le_add_left i.2⟩⟩ built good src reg
  exact killed.2.elim fun B near => (cancel (L := Γ.level) (𝕋 := Γ.copier) reads (fun i => (rank i).mono (by clear * - high; omega)) (killed.1.anti (by clear * - long; omega))
    (mul_pos cost.2 x0) ((lim.eventually less).mono fun _ => .intro ((slowFrame S large).proper _)) near).trans_eq (mul_assoc ..).symm

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
