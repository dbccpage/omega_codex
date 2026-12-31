import Gln.GaussianModel.AllRanks.Values.Rank.GapExponent
import Gln.GaussianModel.AllRanks.Values.Rank.Forms
import Gln.GaussianModel.AllRanks.Chain.Valuation.Main
import Gln.GaussianModel.AllRanks.Chain.Field.InfinitePlace

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set Real Blocks
open Matrix hiding vec

variable {n j j' : ℕ} {c c' : Chain n} {b : BlurredBall n j} {b' : BlurredBall n j'}

variable (c) in
def IsHalfPlanar : Prop := ∀ ⦃j⦄ ⦃b : BlurredBall n j⦄, c.IsSmoothedChain b → b.q.rank ≤ 2

variable (c) in
structure IsPlanar : Prop where
  rank_q : c.IsHalfPlanar
  rank_q' {j : ℕ} {b : BlurredBall n j} : c.IsSmoothedChain b → c.InTube → b.q'.rank ≤ 2

theorem isPlanar_of_sharp (s : c.z = 0) : c.IsPlanar := ⟨fun _ _ h => absurd s h.z_pos.ne', fun h => absurd s h.z_pos.ne'⟩

theorem SmoothedBallAction.rank_le_of_measure (e : b.measure = b'.measure) : b.q.rank ≤ b'.q.rank := by
  choose f fin _ quad using (SmoothedBallAction.exists_atom_eq e).2
  let l : _ →ₗ[ℚ] _ := ⟨⟨f, fun _ _ => b'.injective_fin (by simp [fin])⟩, fun _ _ => b'.injective_fin (by simp [fin])⟩
  let M := (LinearMap.toMatrix' l).map (algebraMap ℚ ℝ)
  have cast (t) : (fun i => (f t i : ℝ)) = M *ᵥ fun i => t i := funext fun i =>
    .trans (by rw [LinearMap.toMatrix'_mulVec]; rfl) ((algebraMap ℚ ℝ).map_mulVec (LinearMap.toMatrix' l) t i)
  rw [BallForms.eq_of_form_eq (B := Mᵀ * b'.q * M) b.q_nonneg.1 (b'.q_nonneg.conjTranspose_mul_mul_same M).1 fun t => ?_]
  · exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ Mᵀ, vecMul_transpose]
  simpa only [cast, Rat.cast_intCast, BallForms.quad] using (quad fun i => t i).symm

theorem SmoothedBallAction.rank_flow (a) : (b.flow a).q.rank = b.q.rank := by
  change (exp (-2 * a) • b.q).rank = _
  rw [← one_mul b.q, ← smul_mul, rank_mul_eq_right_of_isUnit_det _ _ (by simp), one_mul]

theorem IsSmoothedChain.isHalfPlanar (h : c.IsSmoothedChain b) (r : b.q.rank ≤ 2) : c.IsHalfPlanar := fun _ _ k =>
  (SmoothedBallAction.rank_le_of_measure (by simpa using k.flow_measure_eq h 0)).trans r

theorem isHalfPlanar_of_radii {R : Ball.Radii n} (e : c.fwd.toRadii = Blocks.fwd R) : c.IsHalfPlanar := by
  have cov := covered R
  have cover := cover_exponent R
  rw [← e] at cov cover
  by_cases! thin : ∀ g : Gap c.fwd.toRadii, g.m = g.ℓ - 2 → ¬g.Thin
  · exact (isPlanar_of_sharp (Radii.BeginsSharp.z_eq_zero fun s => (cover s).symm.imp_left fun ⟨g, m, t, e⟩ p pp =>
      (g.hasLineAt (thin g m) pp).mono (e ▸ iInf_le _ t))).1
  obtain ⟨g, two, h⟩ := thin
  obtain ⟨j, b, rank, z, p, e⟩ := Graph.First.exists_rank (γ := g.toGraph) ⟨h.1, h.injective cov⟩
  suffices c.Blurs b z fun t => g.ρ (t / z) from this.exists_centred.choose_spec.isBlurred.isHalfPlanar (by rw [SmoothedBallAction.rank_flow]; rify; linarith)
  have r : range (fun t => g.ρ (t / z)) = range g.ρ := (Equiv.divRight₀ z p.ne').surjective.range_comp g.ρ
  refine ⟨p, h.q'_ne_zero cov c.dim_ne_zero p e, g.mono.comp (strictMono_id.div_const p), r ▸ ?_, fun t t' φ => ?_, r ▸ fun s m t t' => ?_⟩
  · rintro _ s l ⟨t, rfl⟩
    exact not_not.1 fun m => have ⟨_, _, x, y⟩ := h.above m; (g.mono (lt_add_one t)).not_ge ((y _).trans (x.trans l))
  · wlog l : t ≤ t' generalizing t t'
    · rw [← neg_sub, this _ _ (le_of_not_ge l), ← intervalIntegral.integral_symm]
    rw [c.upto_sub (g.mono.monotone (by gcongr)), g.green_eq (by gcongr), g.integral_shell φ.continuous (by gcongr) (g.integrates_shell ..),
      intervalIntegral.integral_comp_div (fun r => ∫ x, φ x ∂(b.flow r).measure) p.ne']
    simp [e, p.le]
  obtain ⟨a, ball, x, y⟩ := h.above m
  filter_upwards [ae_mono (c.fwd.green_mono le_rfl (y _)) (ball.1 _)] with u i a b l using i a b (x.trans l)

theorem IsHalfPlanar.of_val (h : c.IsHalfPlanar) (e : c'.val = c.val) : c'.IsHalfPlanar := fun _ _ k => h (Same.isBlurred ⟨G_eq_of_val e⟩ k)

theorem IsPlanar.of_val (h : c.IsPlanar) (e : c'.val = c.val) : c'.IsPlanar :=
  have s : Same c' c := ⟨G_eq_of_val e⟩
  ⟨h.1.of_val e, fun k t => h.2 (s.isBlurred k) (by simpa only [InTube, fullTimes, s.times 1, s.ball] using t)⟩

variable [HasField n]

private theorem join_twist : join (twistIn n ℝ) (twistIn n Zhat) = twist n := by
  rw [join, map_twistIn, ← realGL_twist, ← finiteGL_twist]; rfl

theorem IsHalfPlanar.isPlanar (h : c.IsHalfPlanar) (m : c.fieldMirror.IsHalfPlanar) : c.IsPlanar := by
  refine ⟨h, fun k tube => ?_⟩
  obtain ⟨s, inner⟩ := c.inTube_iff_inner.1 tube
  obtain ⟨b, full⟩ := inner.cases.resolve_left k.z_pos.ne'
  obtain ⟨-, a, b', dual, -, blur, -⟩ := full.exists_flip
  rw [fmirror_eq, ← join_twist] at m
  rw [(SmoothedBallAction.exists_atom_eq (full.measure_eq_of_G k rfl)).1]
  replace m := m (blur.smul _ _)
  exact (Value.Rank.rank_q'_le dual).trans (((SmoothedBallAction.rank_flow _).trans (SmoothedBallAction.rank_flow _)).ge.trans m)

theorem IsPlanar.exists_forms (h : c.IsPlanar) (fixed : c.IsFixed) (k : c.IsSmoothedChain b) (tube : c.InTube) :
    ∃ (ρ : _) (l : (Fin j → ℝ) →ₗ[ℝ] ℂ) (l' : (Fin n → ℝ) →ₗ[ℝ] ℂ), b.IsLinear ρ c.place ∧
      ((∀ a t, l ((ρ a).map (algebraMap ℚ ℝ) *ᵥ t) = c.place.embedding a * l t) ∧ ∀ t, b.quad t = ‖l t‖ ^ 2) ∧
      (∀ a ξ, l' ((multIn n ℝ a)ᵀ *ᵥ ξ) = c.place.embedding a * l' ξ) ∧ ∀ ξ, ξ ⬝ᵥ b.q' *ᵥ ξ = ‖l' ξ‖ ^ 2 :=
  have ⟨ρ, lin⟩ := fixed.exists_isLinear k
  have ⟨l, e⟩ := lin.forms.exists_form_q (h.1 k)
  have ⟨l', e'⟩ := lin.forms.exists_form_q' (h.2 k tube)
  ⟨ρ, l, l', lin, e, e'⟩

end Grand.Chain
