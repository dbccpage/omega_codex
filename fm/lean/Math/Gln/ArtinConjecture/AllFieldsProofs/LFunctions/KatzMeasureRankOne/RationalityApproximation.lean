import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsLemmas.KatzRationalityApproximation
open ArtinSoluble ArtinSoluble.Z Polynomial Filter Topology

variable {p : ℕ} [Fact p.Prime] {G : Subgroup GQ} {S : Set QPlace} {f k χ : GQ → ℂ_[p]}

theorem norm_char {K : IntermediateField ℚ Qb} [NumberField K] (h : IsChar K.fixingSubgroup S χ) {g : GQ}
    (hg : g ∈ K.fixingSubgroup) : ‖χ g‖ = 1 := by
  obtain ⟨C, hC⟩ := ((IntermediateField.fixingSubgroup_isClosed K).isCompact.image_of_continuousOn h.cont).isBounded.exists_norm_le
  have hp : ∀ n : ℕ, χ (g ^ n) = χ g ^ n := PartialLFunctionIdentity.char_pow h hg
  have le : ∀ x ∈ K.fixingSubgroup, ‖χ x‖ ≤ 1 := fun x hx => le_of_not_gt fun lt => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C lt
    have := hC _ ⟨x ^ n, pow_mem hx n, rfl⟩
    rw [PartialLFunctionIdentity.char_pow h hx, norm_pow] at this
    exact this.not_gt hn
  refine le_antisymm (le g hg) ?_
  have e : ‖χ g‖ * ‖χ g⁻¹‖ = 1 := by
    rw [← norm_mul, ← h.mul _ hg _ (inv_mem hg), mul_inv_cancel, h.one, norm_one]
  exact e.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (le _ (inv_mem hg)))

theorem isFn_comp (h : IsFn G S f) {φ : ℂ_[p] → ℂ_[p]} (hφ : Continuous φ) : IsFn G S fun g => φ (f g) :=
  ⟨hφ.comp_continuousOn h.cont, fun g hg a ha b hb => congrArg φ (h.comm g hg a ha b hb),
    fun v hv g hg i hi hI => congrArg φ (h.unr v hv g hg i hi hI)⟩

theorem isFn_sub (h : IsFn G S f) (h' : IsFn G S k) : IsFn G S fun g => f g - k g :=
  ⟨h.cont.sub h'.cont, fun g hg a ha b hb => by rw [h.comm g hg a ha b hb, h'.comm g hg a ha b hb],
    fun v hv g hg i hi hI => by rw [h.unr v hv g hg i hi hI, h'.unr v hv g hg i hi hI]⟩

theorem isFn_mul (c : IsChar G S χ) (h : IsFn G S f) : IsFn G S fun g => χ g * f g :=
  ⟨c.cont.mul h.cont, fun g hg a ha b hb => by
      rw [h.comm g hg a ha b hb, c.mul _ hg _ (mul_mem ha hb), c.mul _ hg _ (mul_mem hb ha), c.mul _ ha _ hb,
        c.mul _ hb _ ha, mul_comm (χ a)],
    fun v hv g hg i hi hI => by rw [h.unr v hv g hg i hi hI, c.mul _ hg _ hi, c.unr v hv i hi hI, mul_one]⟩

theorem isFn_congr (h : IsFn G S f) (e : ∀ g ∈ G, k g = f g) : IsFn G S k :=
  ⟨h.cont.congr e, fun g hg a ha b hb => by
      rw [e _ (mul_mem hg (mul_mem ha hb)), e _ (mul_mem hg (mul_mem hb ha)), h.comm g hg a ha b hb],
    fun v hv g hg i hi hI => by rw [e _ (mul_mem hg hi), e _ hg, h.unr v hv g hg i hi hI]⟩

theorem eq_of_eqOn (θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
    (hb : ∀ u, IsFn G S u → ∀ r : ℝ, (∀ g ∈ G, ‖u g‖ ≤ r) → ‖θ u‖ ≤ r)
    (h : IsFn G S f) (e : ∀ g ∈ G, k g = f g) : θ k = θ f := by
  have := hb _ (isFn_sub (isFn_congr h e) h) 0 fun g hg => by simp [e g hg]
  rw [show (fun g => k g - f g) = k - f from rfl, map_sub, norm_le_zero_iff, sub_eq_zero] at this
  exact this

theorem value_mem (θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
    (hb : ∀ u, IsFn G S u → ∀ r : ℝ, (∀ g ∈ G, ‖u g‖ ≤ r) → ‖θ u‖ ≤ r)
    {F : Subfield ℂ_[p]} (hF : IsClosed (F : Set ℂ_[p]))
    (hW : ∀ u, IsFn G S u → (∀ g ∈ G, u g ∈ WittSubring p) → θ u ∈ F)
    (hG : IsCompact (G : Set GQ)) (h : IsFn G S f) (hv : ∀ g ∈ G, f g ∈ F) : θ f ∈ F := by
  classical
  refine hF.closure_subset (Metric.mem_closure_iff.2 fun ε ε0 => ?_)
  set r := ε / 2 with hr
  have r0 : 0 < r := half_pos ε0
  obtain ⟨t, tsub, tfin, cov⟩ := (hG.image_of_continuousOn h.cont).finite_cover_balls r0
  let rep : Set ℂ_[p] → ℂ_[p] := fun b => Classical.epsilon fun z => z ∈ b ∧ z ∈ f '' (G : Set GQ)
  let s : Finset ℂ_[p] := tfin.toFinset.image fun c => rep (Metric.ball c r)
  have hrep : ∀ c ∈ t, rep (Metric.ball c r) ∈ Metric.ball c r ∧ rep (Metric.ball c r) ∈ f '' (G : Set GQ) :=
    fun c hc => Classical.epsilon_spec (p := fun z => z ∈ Metric.ball c r ∧ z ∈ f '' (G : Set GQ))
      ⟨c, Metric.mem_ball_self r0, tsub hc⟩
  have key : ∀ c ∈ s, c = rep (Metric.ball c r) ∧ c ∈ f '' (G : Set GQ) := fun c hc => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    rw [Set.Finite.mem_toFinset] at hd
    exact ⟨congrArg rep (IsUltrametricDist.ball_eq_of_mem (hrep d hd).1), (hrep d hd).2⟩
  let ind : ℂ_[p] → GQ → ℂ_[p] := fun c g => (Metric.ball c r).indicator 1 (f g)
  have hind : ∀ c, IsFn G S (ind c) := fun c => isFn_comp h
    (continuous_one.indicator fun x hx => absurd hx (by simp [(IsUltrametricDist.isClopen_ball c r).frontier_eq]))
  let a : GQ → ℂ_[p] := ∑ c ∈ s, c • ind c
  have ha : a = fun g => ∑ c ∈ s, c * ind c g := by funext g; simp [a]
  have hafn : IsFn G S a := by
    rw [ha]
    exact isFn_comp (φ := fun z => ∑ c ∈ s, c * (Metric.ball c r).indicator 1 z) h
      (continuous_finsetSum _ fun c _ => continuous_const.mul
        (continuous_one.indicator fun x hx => absurd hx (by simp [(IsUltrametricDist.isClopen_ball c r).frontier_eq])))
  refine ⟨θ a, ?_, ?_⟩
  · rw [show θ a = ∑ c ∈ s, c * θ (ind c) by simp [a]]
    refine sum_mem fun c hc => mul_mem ?_ (hW _ (hind c) fun g _ => ?_)
    · obtain ⟨g, hg, e⟩ := (key c hc).2
      exact e ▸ hv g hg
    · by_cases m : f g ∈ Metric.ball c r <;> simp [ind, m, zero_mem, one_mem]
  · have hle : ‖θ fun g => f g - a g‖ ≤ r := by
      refine hb _ (isFn_sub h hafn) r fun g hg => ?_
      obtain ⟨d, hd, hgd⟩ := Set.mem_iUnion₂.1 (cov ⟨g, hg, rfl⟩)
      set c := rep (Metric.ball d r)
      have hc : c ∈ s := Finset.mem_image.2 ⟨d, tfin.mem_toFinset.2 hd, rfl⟩
      have hball : Metric.ball d r = Metric.ball c r := IsUltrametricDist.ball_eq_of_mem (hrep d hd).1
      have hgc : f g ∈ Metric.ball c r := hball ▸ hgd
      have : a g = c := by
        rw [ha]
        refine (Finset.sum_eq_single c (fun b hb' ne => ?_) (fun n => absurd hc n)).trans (by simp [ind, hgc])
        have : f g ∉ Metric.ball b r := fun m => ne (by
          rw [(key b hb').1, (key c hc).1, IsUltrametricDist.ball_eq_of_mem m, IsUltrametricDist.ball_eq_of_mem hgc])
        simp [ind, this]
      rw [this, ← dist_eq_norm]
      exact (Metric.mem_ball.1 hgc).le
    rw [show (fun g => f g - a g) = f - a from rfl, map_sub, ← dist_eq_norm] at hle
    exact hle.trans_lt (half_lt_self ε0)

theorem char_mem {K : IntermediateField ℚ Qb} [NumberField K] {F : Subfield ℂ_[p]} (hF : IsClosed (F : Set ℂ_[p]))
    (hc : ContinuousOn χ K.fixingSubgroup)
    (e : ∀ᶠ v in almostAll, ∀ φ, IsFrob K.fixingSubgroup v φ → χ φ ∈ F) : ∀ g ∈ K.fixingSubgroup, χ g ∈ F := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_comap.1 e)
  intro g hg
  have ne : (F : Set ℂ_[p]).Nonempty := ⟨0, zero_mem F⟩
  refine (hF.mem_iff_infDist_zero ne).2 ?_
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob LocalCoefficients.wlf.cheb (X := ℝ) (f := fun g => Metric.infDist (χ g) F) (f' := fun _ => 0) inferInstance
    ((Metric.continuous_infDist_pt _).comp_continuousOn hc) continuousOn_const ⟨.range N, fun P hP o φ fr => ?_⟩ hg
  let v : QPlace := ⟨P, hP⟩
  exact Metric.infDist_zero_of_mem (hN _ (le_of_not_gt fun l => o _ (Finset.mem_range.2 l) v.char_prime v.char_mem) v rfl _
    (PadicHeckeCharacter.isFrob_iff.2 fr))

end ArtinAllFieldsLemmas.KatzRationalityApproximation
