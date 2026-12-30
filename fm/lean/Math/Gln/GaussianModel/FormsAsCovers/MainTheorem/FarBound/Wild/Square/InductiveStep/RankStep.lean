import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.Defs

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set
open scoped Grand.Volume

variable {P : Type} [Divisors P] {d n : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} {D : Data X c} {H : (convex P).Convex} {slack : ℝ}

omit [NeZero d] in
theorem irr_congr {𝕋 : Level → Summit.Near.EvenSiteBaseChange X.self} {g h : Level → Deg H} (e : g = h) (a : ∀ q, Summit.Transport.IsAmple (X.self.all.rich H) (g q))
    (b : ∀ q, Summit.Transport.IsAmple (X.self.all.rich H) (h q)) (j) (M : Values.Ground (fun _ => H) 𝕋) :
    Ranks.irr (L := fun q => Values.stage (𝕋 q) (b q) (Values.kind _ H ∅)) levels j M = Ranks.irr (L := fun q => Values.stage (𝕋 q) (a q) (Values.kind _ H ∅)) levels j M := by
  subst e; rfl

variable (d) in
theorem eventually_ranks : ∀ᶠ N : ℕ in atTop, ∀ {P P₀ ι : Type} [Divisors P] [Divisors P₀] {X : Summit.Model P d} {pull : (P₀ → ℝ) → P → ℝ} {U} {𝒰 : Ultrafilter ι}
    {L : ι → Compare.Level X pull U} {𝕋 t σ}, Join.Reads 𝒰 L 𝕋 t σ → ∀ b, Ranks.IsRank 𝒰 (L := fun i => Values.stage (𝕋 i) (L i).ample (Values.kind _ _ ∅)) N (σ b) := by
  let K := (Join.dial d).K
  refine (eventually_ge_atTop (Values.last d K + (3 * K ^ 2 + 4 * Values.reward d K) + 1 + (d + 1))).mono ?_
  rintro N le P P₀ ι _ _ X pull U 𝒰 L 𝕋 t _ ⟨μ, rfl⟩ b
  exact (Join.evenly X).turn.isRank ((μ.meter b).isRank_final (𝕋 := 𝕋) (L · |>.ample) (fun _ => Values.kind _ _ ∅) le) fun _ => rfl

set_option maxHeartbeats 1600000 in
theorem Data.HasReads.hasRanks (reads : D.HasReads slack) : D.HasRanks slack := by
  let := D.hosts.consts
  obtain ⟨l, l0, capped⟩ := Join.exists_capped d
  obtain ⟨R, ranks, more⟩ := (((tendsto_add_atTop_nat 1).eventually (eventually_ranks d)).and (eventually_ge_atTop (l + d))).exists
  obtain ⟨C', C0, capped⟩ := capped (R + 1) (by omega)
  obtain ⟨N, K, C, long, wide, reads⟩ := reads (2 * (R + 1))
  refine ⟨l, R, N, K, C' ⊔ (C ⊔ 1), l0, by omega, wide, lt_sup_of_lt_left C0, fun m a => (reads m a).imp fun B => .imp_right fun reads ε pos => ?_⟩
  obtain ⟨δ, mem, u, u0, reads⟩ := reads ε pos
  obtain ⟨ε₀, reads, small⟩ := (reads.and (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨δ, mem, u, u0, ε₀, small, fun β near => (reads β near).imp fun cell => .imp_right fun reads o mo x x0 => (reads o mo x x0).imp fun ξ => .imp_right fun reads => ?_⟩
  iterate 4 refine reads.mono fun _ reads => ?_
  refine fun tall same h am size => (reads tall same am size).mono fun y reads => reads.mono fun Δ reads p spec I S good finite z ez => ?_
  obtain ⟨deep, proper, reads⟩ := reads p spec S good finite z ez
  refine reads.mono fun η reads b e₁ e₂ e₃ e₄ e₅ e₆ k => (reads b e₁ e₂ e₃ e₄ e₅ e₆ k).imp fun Φ => .imp_right fun reads 𝓑 scales T W s Y E top among spec sized even => ?_
  let Γ := W.course (S := S) 𝓑 ∅ (fun _ => ∅) s top (spec · |>.1)
  have eq (q) : Γ.polar q = p.plain (scales.N q) := congrArg (fibre p + · • p.Z) (Γ.height_eq q)
  obtain ⟨v, σ, lim, read, -, weighs⟩ := reads 𝓑 ∅ (fun _ => ∅) W s top (spec · |>.1) E among (spec · |>.2 true) ⟨_, _, fun q => ⟨by
    change Covers.Cvx (p.Q + p.h + (2 * b.K) • (p.R + scales.N q • p.Z) - Γ.polar q)
    rw [eq]
    exact ((((p.cQ.add (Covers.cvx p.ample)).smul p.mem.1.1.le).add ((p.cR.smul p.mem.2).add p.cZ)).add
      ((p.cR.add (p.cZ.smul (zero_le_two.trans (scales.two q)))).smul (x := 2 * b.K - 1) (by linarith only [W.two]))).congr, sized q⟩⟩ even
  have key := capped (L := Γ.level) (𝕋 := Γ.copier) read (ranks read) (.of_forall fun _ => proper _) fun ω zero e pos =>
    let ⟨κ, _, b, θ, x, y, k⟩ := deep zero e pos; ⟨κ, _, b, θ, x, y, (tendsto_levels top).eventually k⟩
  rw [show (Γ.level · |>.p) = _ from funext eq] at key
  refine ⟨v, lim, σ true, fun am M 𝒵 v B η δ a s fit η0 small killed mδ a0 le good => (key am fit η0 small killed mδ a0 le good).trans
    (mul_le_mul_of_nonneg_right le_sup_left (add_nonneg (mul_nonneg (add_nonneg a0 mδ.1.le) (η0.le.trans le)) η0.le)), fun a t ok rows inner F M e le r r0 spreads => ?_⟩
  obtain ⟨near, reg⟩ := weighs a t ok rows true ⟨rfl, inner⟩ F M e le r r0 spreads
  have e0 := pos.le.trans le
  exact ⟨near.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by simp) e0) r0.le), fun j i =>
    (irr_congr (𝕋 := W.values) (funext eq) (Γ.level · |>.ample) (p.plain_ample scales) j _).trans_le ((reg j i).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left e0 (by simp)) r0.le))⟩

theorem Data.HasReads.step (reads : D.HasReads slack) (alone : D.other ≠ 0 ∨ D.rest = 0) :
    Far.WingBlurStep.Step X (D.slowFactor slack) ((𝓝 1 ⊓ 𝓟 (D.footed.labels univ)).map D.turns) (D.π majorant) D.rest D.footed.size := reads.hasRanks.step alone

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
