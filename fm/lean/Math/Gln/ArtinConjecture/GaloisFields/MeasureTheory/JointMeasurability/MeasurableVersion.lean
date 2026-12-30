import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Filter Topology
noncomputable section
namespace ArtinGaloisProofs.FastAeConvergence

theorem ae_tendsto_of_fast {X : Type} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (F : Lp ℂ 2 ν) (f : ℕ → Lp ℂ 2 ν) (hf : ∀ k, dist (f k) F < (1/2 : ℝ) ^ k) :
    ∀ᵐ x ∂ν, Tendsto (fun k => (f k : X → ℂ) x) atTop (𝓝 ((F : X → ℂ) x)) := by
  have hlim : Tendsto f atTop (𝓝 F) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k => dist_nonneg) (fun k => (hf k).le) ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : TendstoInMeasure ν (fun k => (f k : X → ℂ)) atTop (F : X → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp hlim
  have hcau : ∀ᵐ x ∂ν, ∃ l : ℂ, Tendsto (fun k => (f k : X → ℂ) x) atTop (𝓝 l) := by
    refine Lp.ae_tendsto_of_cauchy_eLpNorm (p := 2) (fun n => Lp.aestronglyMeasurable (f n)) (by norm_num)
      (B := fun N => ENNReal.ofReal (4 * (1/2 : ℝ) ^ N)) ?_ ?_
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity)]
      · exact ENNReal.ofReal_ne_top
      · exact summable_geometric_two.mul_left 4
    · intro N n m hn hm
      rw [← Lp.edist_def, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      have h0 : 0 < (1/2 : ℝ) ^ N := by positivity
      calc dist (f n) (f m) ≤ dist (f n) F + dist (f m) F := dist_triangle_right _ _ _
        _ < (1/2 : ℝ) ^ n + (1/2) ^ m := add_lt_add (hf n) (hf m)
        _ ≤ (1/2 : ℝ) ^ N + (1/2) ^ N :=
          add_le_add (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm)
        _ < 4 * (1/2 : ℝ) ^ N := by linarith
  set l : X → ℂ := fun x => limUnder atTop (fun k => (f k : X → ℂ) x) with hl_def
  have hl : ∀ᵐ x ∂ν, Tendsto (fun k => (f k : X → ℂ) x) atTop (𝓝 (l x)) :=
    hcau.mono fun x ⟨c, hc⟩ => by rw [hl_def]; simp only; rw [hc.limUnder_eq]; exact hc
  have h2 : TendstoInMeasure ν (fun k => (f k : X → ℂ)) atTop l :=
    tendstoInMeasure_of_tendsto_ae (fun n => Lp.aestronglyMeasurable (f n)) hl
  have heq : (F : X → ℂ) =ᵐ[ν] l := tendstoInMeasure_ae_unique h1 h2
  filter_upwards [hl, heq] with x hx hxe
  rw [hxe]; exact hx

theorem ge1 (X G : Type) [MeasurableSpace X] [TopologicalSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure X) [IsFiniteMeasure ν] (μ : Measure G)
    (κ : G → Lp ℂ 2 ν) (hκ : Continuous κ) :
    ∃ e : X × G → ℂ, Measurable e ∧ ∀ᵐ g ∂μ, (fun x => e (x, g)) =ᵐ[ν] κ g := by
  classical
  rcases isEmpty_or_nonempty G with hG | hG
  · exact ⟨fun _ => 0, measurable_const, Eventually.of_forall fun g => isEmptyElim g⟩
  set d := TopologicalSpace.denseSeq G
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq G
  have hopen : ∀ (k : ℕ) (i : G), IsOpen {g : G | dist (κ i) (κ g) < (1/2 : ℝ) ^ k} := fun k i =>
    isOpen_lt (continuous_const.dist hκ) continuous_const
  have hex : ∀ (k : ℕ) (g : G), ∃ i, dist (κ (d i)) (κ g) < (1/2 : ℝ) ^ k := by
    intro k g
    have hU : {h : G | dist (κ h) (κ g) < (1/2 : ℝ) ^ k} ∈ 𝓝 g :=
      (isOpen_lt (hκ.dist continuous_const) continuous_const).mem_nhds (by simp)
    exact hd.mem_nhds hU
  let idx : ℕ → G → ℕ := fun k g => Nat.find (hex k g)
  have hidx : ∀ k, Measurable (idx k) := fun k =>
    measurable_find (hex k) fun i => (hopen k (d i)).measurableSet
  let H : X × ℕ → ℂ := fun p => (κ (d p.2) : X → ℂ) p.1
  have hH : Measurable H :=
    measurable_from_prod_countable_left fun i => (Lp.stronglyMeasurable (κ (d i))).measurable
  let ek : ℕ → X × G → ℂ := fun k p => H (p.1, idx k p.2)
  have hek : ∀ k, Measurable (ek k) := fun k =>
    hH.comp (measurable_fst.prodMk ((hidx k).comp measurable_snd))
  refine ⟨fun p => limUnder atTop (fun k => ek k p),
    (StronglyMeasurable.limUnder fun k => (hek k).stronglyMeasurable).measurable,
    Eventually.of_forall fun g => ?_⟩
  have := ae_tendsto_of_fast ν (κ g) (fun k => κ (d (idx k g))) (fun k => Nat.find_spec (hex k g))
  filter_upwards [this] with x hx
  exact hx.limUnder_eq

end ArtinGaloisProofs.FastAeConvergence
