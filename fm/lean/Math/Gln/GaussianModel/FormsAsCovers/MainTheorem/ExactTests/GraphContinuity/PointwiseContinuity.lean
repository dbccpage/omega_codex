import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.BandForm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphCorrection

namespace FormsAsCovers.Summit.Exact.Steady
open Finset Filter Topology FormsAsCovers.Infinity FormsAsCovers.Infinity.Norm.Setup FormsAsCovers.Near.Arch
open FormsAsCovers.Infinity.Norm (Setup Same Size Jet jet poly poly_mem)
open FormsAsCovers.Infinity.True hiding Fit Pulls HasNormsOnClassAndDivisor
open FormsAsCovers.Infinity.True.Single
open Polar (move)
open Grand.Limit (Divisors)
open FormsAsCovers.Near.Copy (whole)
open MvPolynomial (X)
variable {P ι : Type} [Divisors P] [Fintype ι] {m q : ℕ} {F : Setup (whole P)} {Z H : (whole P).Convex} {A : ι → Norm.Atlas (m + 2) F.toFibre} {τ V W D : P → ℝ} {y₀ η ε R K : ℝ}
  {f : ι → Capelli.Mat (m + 2) → ℂ} {ω : ι → Point (m + 2) → Jet (m + 2)} {Δ : ι → ℂ → Point (m + 2) → Jet (m + 2)} {π : Patches P} {b : ℂ} {g : F.coords}
  {G : ℕ → ι → List (Norm.Term F (m + 1))} {ζ : ℕ → Tests.Poly P} {Good : Norm.Term F (m + 1) → Prop}

variable (A τ V W D b g) in
structure IsInner (l : ℕ) (U : Ultrafilter P) : Prop where
  fin : IsFinite F τ U
  level : Level F W l U
  on : ∀ᶠ p in U, p ∈ along A b (‖b‖ / 8) ∧ F.z p < V p
  here : F.z * g.1 =ᶠ[F.near F.z U] D

omit [Fintype ι] in
theorem IsInner.level_and_eventually_pos {l U} (h : IsInner A τ V W D b g l U) : Level F W l U ∧ ∀ᶠ p in U, 0 < V p := ⟨h.level, h.on.mono fun p h => (F.nonneg p).trans_lt h.2⟩

variable (charted : Charted Z τ V W y₀ η A) (shape : ∀ k, ∃ e, IsShape y₀ (A k) (f k) (ω k) e) (sound : Sound q F Z τ V W D π K) (built : IsBuilt Good Z W D π ζ)
  (computes : Computes m A τ V W D ω ζ) (polys : ∀ j, ζ j ∈ F.polys) (sized : Sized g R) (parts : ∀ k, ∀ c ∈ roots b, IsPart (A k) V (ω k) (Δ k c) c)
  (correct : IsCorrection V A b Δ G)
include charted shape sound built computes polys sized parts correct

theorem eventually_link (pε : 0 < ε) : ∀ᶠ j in atTop, ∀ {l U}, IsInner A τ V W D b g l U →
    ((∀ k, (A k).Escapes F.z U) → ‖(long 0 F Z).cls (F.near F.z U) (ζ j + ∑ k, poly g (G j k))‖ ≤ 4 * ε) ∧
    ∀ k, ∀ x ∈ (A k).Ω, (A k).Converges U x → ∃ c ∈ roots b, ‖detAt x - c‖ ≤ ‖b‖ / 8 ∧ ∃ θ ∈ F.polys, ∃ ξ ∈ F.polys, Has (m + 1) (A k) θ (ω k · |>.1) ε U ∧
      Has (m + 1) (A k) ξ (Δ k c · |>.1) ε U ∧
      ‖(long 0 F Z).cls (F.near F.z U) (ζ j + ∑ k, poly g (G j k) - X (F.z * g.1) * (θ + ξ))‖ ≤ 4 * ε + (ε + ε) * (R * linearApproxConst m F) := by
  obtain ⟨I, L, tail⟩ := (hasDecayingNorms_tail sound built pε).exists
  filter_upwards [tail.le 0 ε pε, computes L ε pε, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pε] with j deep shallow late l U inner
  obtain ⟨i, near, value⟩ : ∃ i, ‖(long 0 F Z).cls (F.near F.z U) (ζ j - ζ i)‖ ≤ 4 * ε ∧ ((∀ k, (A k).Escapes F.z U) → F.cls (F.near F.z U) (ζ i) = 0) ∧
      ∀ k, ∀ x ∈ (A k).Ω, (A k).Converges U x → ∃ (G : List (Norm.Term F (m + 1))) (w : _), (A k).Presents x G w ∧ (A k).JetLE x (m + 1) (ω k x - jet w x) ε ∧
        ∀ d : F.coords, F.z * d.1 =ᶠ[F.near F.z U] D → F.cls (F.near F.z U) (ζ i) = F.cls (F.near F.z U) (poly d G) := by
    have on {L : ℕ} (lt : l < L) : ∀ᶠ p in U, F.z p ≤ V p ∧ W p ≤ L * F.z p :=
      (inner.on.and inner.level).mono fun p h => ⟨h.1.2.le, h.2.2.trans (mul_le_mul_of_nonneg_right (mod_cast lt) (F.nonneg p))⟩
    obtain lt | le := lt_or_ge l L
    · exact ⟨j, Twin.norm_self.trans (by positivity), shallow U inner.fin (on lt)⟩
    obtain ⟨i, far, value⟩ := ((tail.le 0 ε pε).and (computes (l + 1) ε pε)).exists
    have below : ∀ᶠ p in U, L * F.z p < W p := inner.level.mono fun p h => h.1.trans_le' (mul_le_mul_of_nonneg_right (mod_cast le) (F.nonneg p))
    refine ⟨i, ?_, value U inner.fin (on l.lt_succ_self)⟩
    grw [← sub_sub_sub_cancel_right _ _ (π.upto D I), map_sub, norm_sub_le, deep U l inner.fin inner.level below, far U l inner.fin inner.level below, zero_div]; linarith
  have sum := sum_cases charted.slender charted.fit charted.one charted.apart (correct.dies j) inner.level inner.level_and_eventually_pos.2 g
  have mem : ζ i + ∑ k, poly g (G j k) ∈ F.polys := add_mem (polys i) (sum_mem fun _ _ => poly_mem _ _)
  rw [show ζ j + ∑ k, poly g (G j k) = ζ j - ζ i + (ζ i + ∑ k, poly g (G j k)) by abel]
  refine ⟨fun e => ?_, fun k x i conv => ?_⟩
  · grw [map_add, norm_add_le, near, norm_long mem, map_add, value.1 e, sum.1 e, add_zero, norm_zero, add_zero]
  obtain ⟨c, root, dist⟩ := near_of_converges conv i (inner.on.mono fun _ h => h.1 k)
  have shift {y} (j' : y ∈ (A k).Ω) (to' : (A k).Converges U y) : ∃ w, (A k).Presents y (G j k) w ∧ (A k).JetLE y (m + 1) (Δ k c y - jet w y) ε := by
    have same : detAt y = detAt x := eq_of_forall_dist_le fun δ p => by
      obtain ⟨_, ⟨u, a, b⟩, v, c, d⟩ := ((to' _ (Polar.continuous_det.continuousAt (Metric.closedBall_mem_nhds _ (half_pos p)))).and
        (conv _ (Polar.continuous_det.continuousAt (Metric.closedBall_mem_nhds _ (half_pos p))))).exists
      exact (dist_triangle_left _ _ (detAt u)).trans ((add_le_add a (charted.unique b d ▸ c)).trans_eq (add_halves δ))
    exact (correct.close j k y (to'.mem_points j' ((inner.on.and inner.level_and_eventually_pos.2).mono fun p h => h.2.trans_eq (Set.indicator_of_mem h.1.1 _).symm)) c root (same ▸ dist)).imp
      fun _ => .imp_right (·.congr rfl late)
  obtain ⟨u, piece, close⟩ := exists_piece (charted.slender k) (charted.fit k) charted.one (shape k).choose_spec (l + 1) pε
  replace close {y} := close (x := y) l.lt_succ_self inner.level inner.level_and_eventually_pos.2
  obtain ⟨E, -, presents⟩ := piece.exists_green
  refine ⟨c, root, dist, frozen U E, frozen_mem, frozen U (G j k), frozen_mem, fun y i conv => ⟨_, hasForm_frozen conv i inner.fin.1 (presents y), (close i conv).1⟩,
    fun y i conv => let ⟨w, a, b⟩ := shift i conv; ⟨_, hasForm_frozen conv i inner.fin.1 a, b.1⟩, ?_⟩
  grw [add_sub_assoc, map_add, norm_add_le, near, norm_long (sub_mem mem (mul_mem (X_mem g.2.one) (add_mem frozen_mem frozen_mem))), add_le_add_iff_left]
  obtain ⟨⟨_, v, p₁, l₁, e⟩, w, p₂, l₂⟩ := And.intro (value.2 k x i conv) (shift i conv)
  obtain ⟨Λ, norm, prod, eq⟩ := sized.exists_linear conv i inner.fin.1 m
  replace prod := prod (f := 1) (h := 1) ((hasForm_frozen conv i inner.fin.1 (presents x)).add (hasForm_frozen conv i inner.fin.1 p₂)) (.of_forall fun _ _ _ => rfl)
  rw [one_times, mul_one] at prod
  have both := (Norm.Atlas.jetLE_zero.sub (l₁.add l₂)).congr rfl (zero_add _).le
  rw [map_sub, map_add, map_mul, co_apply, ← prod, sum.2 k x i conv, e g inner.here, eq p₁, eq p₂, ← Λ.map_add, ← Λ.map_sub,
    show jet v x + jet w x - (u x + w x, 0) = ((ω k x - jet u x).1 - (ω k x - jet v x).1, (0 - (ω k x - jet v x + (Δ k c x - jet w x))).2) from
      Prod.ext (by simp [jet]) (by simp only [Prod.snd_add, Prod.snd_sub, Prod.snd_zero, (parts k c root).closed x i]; abel)]
  exact norm (_, _) _ ⟨(close i conv).1.sub l₁.1, both.2, both.3, both.4⟩

theorem eventually_points {L} (tubed : IsFibreComponentAtlas A τ V W π f) (fixed : ∀ k {x y}, Same (A k).Γ x y → f k y.1 = f k x.1) (domain : ∀ k, (A k).Ω = Polar.domain _ y₀)
    (uniform : ∀ k, IsUniform (A k)) (cont : ∀ k, ContinuousOn (fun x : Point _ => f k x.1) (Newton.dom _))
    (round : ∀ i j, ∀ ε > 0, ∀ᶠ h in 𝓝 1, ∀ {Y} {U : Ultrafilter Y} {ρ σ} (B : Twin (big F Z H) U ρ σ),
      Turns (n := m + 2) L ρ σ h → F.z ≤ᶠ[U.map ρ] π.e i → F.z ≤ᶠ[U.map σ] π.e j → B.Close (π.Θ i) (π.Θ j) ε) (ne : b ≠ 0) (pε : 0 < ε) :
    ∀ᶠ h in 𝓝 1, ∀ᶠ j in atTop, ∀ {Y} {U : Ultrafilter Y} {ρ σ} (B : Twin (big F Z H) U ρ σ) {l}, (∀ k, Carries (A k) ρ σ h ∧ Carries (A k) σ ρ h⁻¹) → Turns L ρ σ h →
      (F.z * g.1) ∘ σ = (F.z * g.1) ∘ ρ → IsInner A τ V W D b g l (U.map ρ) → IsInner A τ V W D b g l (U.map σ) →
        B.Close (ζ j + ∑ k, poly g (G j k)) (ζ j + ∑ k, poly g (G j k)) ε := by
  have pb := norm_pos_iff.2 ne
  obtain ⟨δ, pδ, small⟩ := ((Continuous.tendsto' (f := fun δ => max (4 * δ + 4 * δ) (R * (big F Z H).K * (2 * δ * (4 * rate F ^ (m + 1) + 3) + 4 * δ * rate F ^ (m + 1)) +
    2 * (4 * δ + (δ + δ) * (R * linearApproxConst m F)))) (by fun_prop) 0 0 (by simp)).eventually_le_const pε).exists_gt
  choose! S decay using fun k c root => (parts k c root).decay δ pδ
  obtain ⟨C, covers⟩ := tubed.covers
  filter_upwards [eventually_slight, (continuous_id.matrix_det.tendsto' (1 : Matrix (Fin (m + 2)) _ ℂ) 1 Matrix.det_one).eventually (eventually_norm_sub_lt 1 (show 0 < ‖b‖ / 12 by positivity)),
    eventually_all.2 fun k => (eventually_bandForm_continuous (charted.slender k) (charted.fit k) charted.one (shape k).choose_spec sound.toRapid (fixed k) (covers k) (domain k) (uniform k) (cont k)
      round (mul_pos two_pos pδ)).and ((roots b).eventually_all.2 fun c root =>
        eventually_close (m := m + 1) (Z := Z) (H := H) (charted.fit k) (domain k) (uniform k) (parts k c root).continuous ((m + 2 : ℕ) * S k c) pδ)] with h slight det all
  filter_upwards [eventually_link charted shape sound built computes polys sized parts correct pδ] with j link Y U ρ σ B l carries turns same one two
  have mem : ζ j + ∑ k, poly g (G j k) ∈ F.polys := add_mem (polys j) (sum_mem fun _ _ => poly_mem _ _)
  by_cases! e : ∃ k, ∃ x ∈ (A k).Ω, (A k).Converges (U.map ρ) x
  swap
  · exact B.of_norm (polys_big mem) (polys_big mem) ((add_le_add ((norm_long (polys_long mem)).trans ((link one).1 (⟨B.pos, e ·⟩)))
      ((norm_long (polys_long mem)).trans ((link two).1 fun k => ⟨B.pos_two, fun x i conv =>
        e k _ (domain k ▸ move_mem (h.isUnit_nonsing_inv_det slight.unit) (domain k ▸ i)) ((carries k).2.converges conv)⟩))).trans (max_le_iff.1 small).1)
  obtain ⟨k, x, i, conv⟩ := e
  have j' : move h 1 x ∈ (A k).Ω := domain k ▸ move_mem slight.unit (domain k ▸ i)
  obtain ⟨⟨c, root, d₁, θ₁, a₁, ξ₁, b₁, f₁, g₁, n₁⟩, c', root', d₂, θ₂, a₂, ξ₂, b₂, f₂, g₂, n₂⟩ := And.intro ((link one).2 k x i conv) ((link two).2 k _ j' ((carries k).1.converges conv))
  obtain ⟨_, low⟩ := ((charted.slender k).exists_low (charted.fit k) charted.one).exists
  obtain ⟨⟨_, s₁, -⟩, _, s₂, -⟩ := And.intro (low conv i one.level one.level_and_eventually_pos.2) (low ((carries k).1.converges conv) j' two.level two.level_and_eventually_pos.2)
  obtain rfl := roots_apart c root c' root' (by
    grw [show c - c' = detAt (move h 1 x) - c' - (detAt x - c) - (h.det - 1) * detAt x by simp [detAt, Infinity.Exact.move_fst]; ring, norm_sub_le, norm_sub_le, d₁, d₂, norm_mul,
      show ‖h.det - 1‖ < _ from det, s₁.det_le.1]; linarith)
  have rest {θ ξ} (a : θ ∈ F.polys) (b : ξ ∈ F.polys) := polys_long (N := 0) (Z := Z) (sub_mem mem (mul_mem (X_mem g.2.one) (add_mem a b)))
  rw [← mul_div_cancel_left₀ δ two_ne_zero] at f₁ f₂
  refine B.near (B.mul sized.pos (dom_long (dom_long sized.one sized.pos.le) sized.pos.le) same (B.add ((all k).1 B (carries k).1 turns conv i one.level_and_eventually_pos two.level_and_eventually_pos f₁ f₂)
    ((all k).2 c root B (carries k).1 conv i g₁ g₂ ?_) le_rfl)) (polys_long (rest a₁ b₁)) (polys_long (rest a₂ b₂)) ((norm_long (rest a₁ b₁)).trans n₁)
    ((norm_long (rest a₂ b₂)).trans n₂) ((congrArg _ (two_mul _).symm).trans_le (max_le_iff.1 small).2)
  rintro _ (rfl | rfl) <;> exact (decay k c root ‹_›).imp fun _ => .imp_right (.imp_left within_of_modest)

end FormsAsCovers.Summit.Exact.Steady
