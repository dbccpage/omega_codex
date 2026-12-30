import Gln.ForMathlib.ValuedLattice.RealFiltration.LimitLattice
import Gln.GaussianModel.AbcAndZeta.Model.Adelic.SlopeInequalityForBoxes
import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Pencil.Evaluation
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Model.ConditionalProjection
import Gln.GaussianModel.AbcAndZeta.Lift.Adelic.Reduction
import Gln.GaussianModel.AbcAndZeta.Lift.FiltrationCone.LocalPairing
later_mathlib

open NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone EuclideanCone.Ultralimit ModP
  Filter FastGrowingBounds RankModule ValuedModule Topology ParabolicBundle
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

namespace FiltrationCone

variable {ξ η : A} {R c c' : ℝ}

def IsBoundedDefinableLimit (R c : ℝ) (ξ : A) : Prop :=
  ∃ y b, Represents y ξ ∧ Tendsto b (hyperfilter ℕ) (𝓝 c) ∧
    ∀ k, A.IsDefinableFiltration (y k) R (b k * dyadicScale k)

variable (A) in
def limitHeightBounds : Set (A × ℝ) :=
  {q | ∃ R, IsBoundedDefinableLimit R q.2 q.1}

theorem IsBoundedDefinableLimit.smul (h : IsBoundedDefinableLimit R c ξ) (t : ℝ≥0) :
    IsBoundedDefinableLimit (t * R) (t * c) (t • ξ) :=
  let ⟨_, _, hy, hb, word⟩ := h
  ⟨_, _, hy.smul t, hb.const_mul _, fun k => by simpa [mul_assoc] using (word k).smul t⟩

theorem IsBoundedDefinableLimit.norm_le {R : ℝ≥0} (h : IsBoundedDefinableLimit R c ξ) : ‖ξ‖ ≤ R :=
  let ⟨_, _, hy, _, word⟩ := h
  le_of_tendsto' hy.tendsto_norm fun k => by simpa using (word k).isBounded.norm_le R.2

theorem IsBoundedDefinableLimit.nonneg (h : IsBoundedDefinableLimit R c ξ) : 0 ≤ c :=
  let ⟨_, _, _, hb, word⟩ := h
  ge_of_tendsto' hb fun k => nonneg_of_mul_nonneg_left (word k).heightBound_nonneg (dyadicScale_pos k)

theorem eventually_isBoundedDefinableLimit (mem : (ξ, c) ∈ limitHeightBounds A) :
    ∀ᶠ R : ℝ≥0 in atTop, IsBoundedDefinableLimit R c ξ :=
  let ⟨r, y, b, hy, hb, word⟩ := mem
  (eventually_ge_atTop r.toNNReal).mono fun _ le =>
    ⟨y, b, hy, hb, fun k => (word k).mono (Real.toNNReal_le_iff_le_coe.1 le) le_rfl⟩

open Finset in
theorem isBoundedDefinableLimit_harderNarasimhanFibre {ι : Type} [Fintype ι] {μ : ι ↪ OnePoint F}
    {b} (integral : ∀ v, μ v = (b v).map (algebraMap _ F)) {s : F} (off : ↑s ∉ Set.range μ)
    {t Q : 𝓞 F} (coprime : IsCoprime t Q) (ne : Q ≠ 0) (eq : t / Q = s)
    {z : ι → A} {R : ι → ℝ≥0} {c : ι → ℝ} {e : ℝ}
    (hz : ∀ v, IsBoundedDefinableLimit (R v) (c v) (z v))
    (law : ∀ D, IsIntegralApproximation μ z D →
      (∀ k, (D k).HasIntegralMarkedPointsAvoiding A.definableSubspaces b t Q) →
      Tendsto (fun k => ((D k).totalJumpBound / dyadicScale k : ℝ)) (hyperfilter ℕ) (𝓝 (∑ v, R v)) →
      ∃ g, Tendsto g (hyperfilter ℕ) (𝓝 e) ∧ ∀ k, A.height ((D k).harderNarasimhanAt s) ≤
        ∑ v, A.height ((D k).weightedFlag v) + g k * dyadicScale k ^ 2) :
    IsBoundedDefinableLimit (∑ v, (R v + 2)) (∑ v, c v + e) (harderNarasimhanFibre μ z s) := by
  choose x a hx ha word using hz
  have rounding (v k) : ∃ w, w.HasIntegerJumps (⌈(dyadicScale k * R v : ℝ)⌉₊ + 1) ∧
      A.IsDefinableFiltration w (⌈(dyadicScale k * R v : ℝ)⌉₊ + 1 : ℕ)
        (dyadicScale k * (a v k * dyadicScale k)) ∧
      dist (dyadicScale k • x v k) w ≤ 1 :=
    ((word v k).smul (dyadicScale k)).exists_hasIntegerJumps
  choose w jumps low near using rounding
  let D (k) : ParabolicStructure A.M ι := ⟨μ, (w · k), _, (jumps · k)⟩
  have model : IsIntegralApproximation μ z D := ⟨fun _ => rfl, fun v =>
    (hx v).inv_smul_of_dist_smul_le tendsto_dyadicScale_hyperfilter (.of_forall (near v))⟩
  have total (k) : ((D k).totalJumpBound : ℝ) = ∑ v, (⌈(R v * dyadicScale k : ℝ)⌉₊ + 1 : ℝ) := by
    simp [D, ParabolicStructure.totalJumpBound, mul_comm]
  have ranges : Tendsto (fun k => ((D k).totalJumpBound / dyadicScale k : ℝ)) (hyperfilter ℕ)
      (𝓝 (∑ v, R v)) := by
    simpa only [total, sum_div, add_div, add_zero] using! tendsto_finsetSum univ fun v _ =>
      ((tendsto_nat_ceil_mul_div_atTop (R v).coe_nonneg).comp tendsto_dyadicScale_hyperfilter).add
        (tendsto_dyadicScale_hyperfilter.const_div_atTop 1)
  have range_le (k) : (D k).totalJumpBound ≤ dyadicScale k * ∑ v, (R v + 2 : ℝ) := by
    rw [total, mul_sum]
    gcongr with v
    grw [Nat.ceil_lt_add_one (by positivity), show (1 : ℝ) ≤ dyadicScale k from one_le_dyadicScale k]
    exact le_of_eq (by ring)
  obtain ⟨g, hg, le⟩ := law D model
    (fun k => ⟨(low · k |>.stepsIn), integral, coprime, ne, by rwa [eq]⟩) ranges
  let y (k) := (D k).harderNarasimhanAt s
  have height_le (k) := calc A.height (y k)
    _ ≤ ∑ v, dyadicScale k * (a v k * dyadicScale k) + g k * dyadicScale k ^ 2 := by
        grw [le, fun v => (low v k).height_le]
    _ = dyadicScale k * ((∑ v, a v k + g k) * dyadicScale k) := by
        rw [← mul_sum, ← sum_mul]
        ring
  have fibre (k) : A.IsDefinableFiltration (y k) (dyadicScale k * ∑ v, (R v + 2 : ℝ))
      (dyadicScale k * ((∑ v, a v k + g k) * dyadicScale k)) :=
    have jumps := (D k).hasIntegerJumps_harderNarasimhanAt s
    { isFinite := jumps.isFinite
      isBounded := jumps.isBounded.mono (range_le k)
      stepsIn := (D k).stepsIn_harderNarasimhanAt_of_notMem
        A.isClosedUnderMatrices_definableSubspaces A.degree.top_mem (low · k |>.stepsIn) off
      height_le := height_le k }
  have divided (k) : A.IsDefinableFiltration ((dyadicScale k)⁻¹ • y k) (∑ v, (R v + 2 : ℝ))
      ((∑ v, a v k + g k) * dyadicScale k) := by simpa [NeZero.ne] using (fibre k).smul (dyadicScale k)⁻¹
  exact ⟨_, _, model.represents_harderNarasimhanAt s,
    (tendsto_finsetSum _ fun v _ => ha v).add hg, divided⟩

class IsLocalSum (G : ℝ≥0) (T : A → ℝ) : Prop where
  exists_eq_sum : ∃ (s : Finset (HeightOneSpectrum (𝓞 F))) (x : _ → A),
    ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * ‖x 𝔭‖ ≤ G ∧
      T = (∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (limitLatticePairing 𝔭).pair · (x 𝔭))

variable {Λ G : ℝ≥0} {T : A → ℝ}

instance : IsLocalSum (A := A) G 0 := ⟨∅, 0, G.2, rfl⟩

instance [hT : IsLocalSum G T] : IsLocalSum (Λ + G) T :=
  let ⟨s, x, le, eq⟩ := hT
  ⟨s, x, le.trans (by simp), eq⟩

namespace IsLocalSum

variable (hT : IsLocalSum G T)
include hT

theorem sub_le (ξ η) : T ξ - T η ≤ G * dist ξ η := by
  obtain ⟨s, x, le, rfl⟩ := hT
  grw [← le, Finset.sum_mul, ← Finset.sum_sub_distrib]
  gcongr with 𝔭
  have pos := 𝔭.normalizedLogNorm_pos
  grw [← mul_sub, BusemannPairing.pair_sub_pair_le_mul_dist_left, one_mul, mul_assoc]

theorem map_smul (t : ℝ≥0) (ξ) : T (t • ξ) = t * T ξ := by
  obtain ⟨s, x, -, rfl⟩ := hT
  simp [BusemannPairing.smul_left, Finset.mul_sum, mul_left_comm]

theorem exists_tendsto : ∃ (s : Finset _) (x : ℕ → _), ∀ {v ζ}, Represents v ζ →
    Tendsto (fun k => A.lattices.pair s (v k) (x k) / dyadicScale k) (hyperfilter ℕ) (𝓝 (T ζ)) := by
  obtain ⟨s, x, -, rfl⟩ := hT
  refine ⟨s, fun k 𝔭 => dyadicScale k • (x 𝔭).out k, fun hv => ?_⟩
  simpa only [← mul_div_assoc, ← Finset.sum_div] using! tendsto_finsetSum s fun 𝔭 _ =>
    (BusemannPairing.tendsto_atScales _ dyadicScale_pos hv (x 𝔭).represents_out).const_mul _

theorem exists_height_inf_add_height_sup_eq (hξ : (ξ, c) ∈ limitHeightBounds A)
    (hη : (η, c') ∈ limitHeightBounds A) :
    ∃ a a', (ξ ⊓ η, a) ∈ limitHeightBounds A ∧ (ξ ⊔ η, a') ∈ limitHeightBounds A ∧
      a + a' + submodularGap T ξ η = c + c' := by
  obtain ⟨s, x, limit⟩ := hT.exists_tendsto
  obtain ⟨R, ⟨y, b, hy, hb, word⟩, y', b', hy', hb', word'⟩ :=
    ((eventually_isBoundedDefinableLimit hξ).and (eventually_isBoundedDefinableLimit hη)).exists
  let e (k) := b k + b' k +
    (16 * R - submodularGap (A.lattices.pair s · (x k)) (y k) (y' k)) / dyadicScale k
  have bound : Tendsto e (hyperfilter ℕ) (𝓝 (c + c' + (0 - submodularGap T ξ η))) := by
    simpa only [← add_div, ← sub_div] using! (hb.add hb').add <|
      (tendsto_dyadicScale_hyperfilter.const_div_atTop _).sub <|
        (((limit hy).add (limit hy')).sub (limit (hy.sup hy'))).sub (limit (hy.inf hy'))
  have sum_le (k) : A.height (y k ⊔ y' k) + A.height (y k ⊓ y' k) ≤ e k * dyadicScale k := by
    rw [add_mul, div_mul_cancel₀ _ (by simp [NeZero.ne])]
    linear_combination (word k).height_sup_add_height_inf_le (word' k) s (x k)
  let g (k) := A.height (y k ⊓ y' k) / dyadicScale k
  have g_le (k) : ‖g k‖ ≤ e k := by
    grw [Real.norm_of_nonneg (by positivity [A.height_nonneg (y k ⊓ y' k)]),
      div_le_iff₀ (NNReal.coe_pos.2 (dyadicScale_pos k)), ← sum_le, ← A.height_nonneg (_ ⊔ _), zero_add]
  obtain ⟨a, ha⟩ : ∃ a, Tendsto g (hyperfilter ℕ) (𝓝 a) :=
    ⟨_, Ultrafilter.tendsto_limUnder_of_norm_le _
      ((bound.eventually_le_const (lt_add_one _)).mono fun k => (g_le k).trans)⟩
  have meet (k) : A.IsDefinableFiltration (y k ⊓ y' k) R (g k * dyadicScale k) := by
    simpa [g, NeZero.ne] using ((word k).sup_and_inf (word' k)).2
  have join (k) : A.IsDefinableFiltration (y k ⊔ y' k) R ((e k - g k) * dyadicScale k) :=
    ((word k).sup_and_inf (word' k)).1.mono le_rfl
      (by simpa [g, sub_mul, NeZero.ne, le_sub_iff_add_le] using sum_le k)
  exact ⟨a, _, ⟨R, _, _, hy.inf hy', ha, meet⟩, ⟨R, _, _, hy.sup hy', bound.sub ha, join⟩, by ring⟩

end IsLocalSum

end FiltrationCone
