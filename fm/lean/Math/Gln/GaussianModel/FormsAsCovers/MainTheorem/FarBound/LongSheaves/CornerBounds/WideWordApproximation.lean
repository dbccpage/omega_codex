import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.StableFamilyData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.WordRays

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Far.End.Stairs
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Words
open Cone (steps)
open Wild.Base (surface Fn ConstantUltraPower)
open scoped NNReal ENNReal

variable {P Ω₀ J α V 𝔽 : Type} [Graph.Meets 1 P] [AddCommGroup Ω₀] [Module ℚ Ω₀] {Ω : Submodule ℚ Ω₀} {X : Summit.Model P 2} {T : Far.Steady.Strip Ω} {τ : Far.Torus Ω₀ X} {Y : X.Over}
  [Algebra ℚ (Fn Y)] {r n w e N : ℕ} {D₀ : (surface Y ⊤).Excess} {Q : Set Site} (s : Stairs T τ Y r) [Fintype V] [OpField 𝔽] {sec : V → V → AddSubgroup 𝔽} {Λ : Degrees (ConstantUltraPower Y) (Fn Y)}
  {F : Λ.Frame sec} {ht : V → ℕ} {U : Wide.Widths (Fn Y)} {m η : ℝ≥0}

variable (n e U) in
structure IsFast : Prop where
  le (k : ℕ) : ∃ c : ℕ, U.of k ⊆ (surface Y ⊤).sec ((k * e) • (-τ.ord T.ξ)⁺ + c • (s.foot.R (s.j n))⁺)
  pow (k : ℕ) : ∀ a ≤ k * e, (τ.fn Y T.ξ).1 ^ a ∈ U.of k

variable {s}

theorem IsFast.exists_le (h : s.IsFast n e U) (top : ∀ v, ht v ≤ N) : ∃ c : ℕ, (Wide.ring F ht U : Set (Fn Y)) ⊆ AddSubgroup.closure
    {z | ∃ a ≤ N * e, ∃ x ∈ F.ring, (∀ i ≤ a, x * (τ.fn Y T.ξ).1 ^ i ∈ Wide.ring F ht U) ∧ ∃ y ∈ (surface Y ⊤).sec (a • (-τ.ord T.ξ)⁺ + c • (s.foot.R (s.j n))⁺), x * y = z} := by
  choose c le using h.le
  refine ⟨(Finset.Iic N).sup c, fun _ m => (AddSubgroup.closure_le _).2 ?_ (Wide.mem_ring.1 m)⟩
  rintro _ ⟨k, x, a, b, y, m, rfl⟩
  obtain l | l := le_or_gt k N
  · exact AddSubgroup.subset_closure ⟨k * e, by gcongr, x, a, fun i l => Subring.subset_closure ⟨k, x, a, b, _, h.pow k i l, rfl⟩, y,
      (surface Y ⊤).mono (add_le_add le_rfl (nsmul_le_nsmul_left (posPart_nonneg _) (Finset.le_sup (Finset.mem_Iic.2 l)))) (le k m), rfl⟩
  have zero : (∑ w, F.act w w 1) * x * ∑ v, F.act v v 1 = 0 := by
    simp only [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => b v w (by have := top w; omega)
  rw [F.sum_one, one_mul, mul_one] at zero
  simp [zero]

theorem StableSubquotientData.isSpanned (x : s.StableSubquotientData J n w D₀ Q) (h : s.IsFast n e U) (top : ∀ v, ht v ≤ N) (tame : (s.stage D₀ n).ρ.cross.degrees.IsTame F.ring) (short : 2 * (N * e) ≤ s.G n * x.k * s.Λ n)
    (near : length x.B.V (times x.B.φ F.ring x.b') x.b ≤ η) {a} (l : a < steps n ^ 6) : Wide.IsSpanned x.B.φ η (Wide.ring F ht U) x.b (x.hi a) (x.lo a) := by
  obtain ⟨c, sub⟩ := h.exists_le (F := F) top
  obtain ⟨Z, spans, fin, le⟩ := x.β.exists_spanned (t := x.twist a) (s.foot.crosses Y).fast (s.fits n).mem.2.1 x.divides.2
    (fun _ _ => x.steady.spans _ (by have := x.twist_le l.le; omega)) (s.cross n).mem tame sub
  exact ⟨Z, Gauge.eq_zero _ spans, fin, (Long.gauge_trans _ (le.trans (sup_le_sup_left (le_sup_of_le_right (Gauge.le_closure ..)) _))).trans ((Gauge.anti_right _ le_sup_left).trans near)⟩

theorem StableSubquotientData.le_hi (x : s.StableSubquotientData J n w D₀ Q) (a) : x.b ≤ x.hi a := x.steady.le.trans (x.β.Y.le_piece 0 (add_nonneg (nsmul_nonneg (posPart_nonneg _) _) (zero_smul ..).ge))

theorem StableSubquotientData.word_le (x : s.StableSubquotientData J n w D₀ Q) (h : s.IsFast n e U) (top : ∀ v, ht v ≤ N) (short : 2 * (N * e) ≤ s.G n * x.k * s.Λ n) {a} (l : a < steps n ^ 6) :
    word (length x.B.V) x.B.φ (Wide.ring F ht U) (x.lo a) ≤
      (length x.B.V).closure (times (x.B.φ.comp (moveHom (.refl _))) F.ring (x.β.N.piece (s.foot.R (s.j n)) ((s.G n * x.k * s.Λ n) • (-τ.ord T.ξ)⁺))) := by
  obtain ⟨c, sub⟩ := h.le N
  rw [show x.B.φ.comp (moveHom (.refl _)) = x.B.φ from RingHom.ext fun _ => by simp]
  refine (Wide.word_le_times (Wide.ring_subset top)).trans (Gauge.closure_mono _ (times_mono subset_rfl (times_le.2 fun y m v k => ?_)))
  have key := x.β.N.map_piece (s.fits n).mem.2.1 (nsmul_mem (show (-τ.ord T.ξ)⁺ ∈ _ from (surface Y ⊤).sup_mem (s.fits n).mem.2.2 (zero_mem _)) (N * e)) (sub m) ⟨v, k, rfl⟩
  rw [← add_nsmul] at key
  exact x.β.N.piece_mono (nsmul_le_nsmul_left (posPart_nonneg _) (by have := x.twist_le l.le; omega)) key

theorem IsScaleLevelFamily.words {l : Filter α} {n w : α → ℕ} {x : ∀ i, s.StableSubquotientData J (n i) (w i) D₀ Q} (h : IsScaleLevelFamily l x m) (top : ∀ v, ht v ≤ N) (tame : ∀ n, (s.stage D₀ n).ρ.cross.degrees.IsTame F.ring)
    (near : Tendsto (fun i => length (x i).B.V (times (x i).B.φ F.ring (x i).b') (x i).b) l (𝓝 0)) (pos : 0 < η) : ∀ᶠ i in l, ∀ ⦃U U' e e'⦄, s.IsFast (n i) e U → s.IsFast (n i) e' U' →
      U'.of ≤ U.of → 2 * (N * max e e') ≤ s.G (n i) * (x i).k * s.Λ (n i) →
        ∀ a < steps (n i) ^ 6, Wide.Steady (x i).B.φ η (Wide.ring F ht U) (Wide.ring F ht U') (x i).b ((x i).hi a) ((x i).lo a) := by
  filter_upwards [near.eventually_le_const (ENNReal.coe_pos.2 pos), h.pure tame F.ring.one_mem pos] with i near pure U U' e e' wide narrow le short a l
  exact ⟨⟨Wide.ring_mono le, (x i).le_hi a⟩, (x i).isSpanned wide top (tame _) (le_trans (by gcongr; exact le_max_left ..) short) near l,
    (x i).isSpanned narrow top (tame _) (le_trans (by gcongr; exact le_max_right ..) short) near l,
    (Gauge.mono_left (length (x i).B.V) (inf_le_inf ((x i).le_hi a) ((x i).word_le (F := F) wide top (le_trans (by gcongr; exact le_max_left ..) short) l))).trans ((pure a l).1 (.refl _))⟩

end FormsAsCovers.Summit.Far.End.Stairs
