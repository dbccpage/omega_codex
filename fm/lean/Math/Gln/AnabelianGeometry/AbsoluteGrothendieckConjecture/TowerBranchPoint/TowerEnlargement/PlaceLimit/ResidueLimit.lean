import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.ScalingFactor
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.SumLimits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.LinearIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.OrderAtPlace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.ResidueExpansion

namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
  AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.W82.Ff Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Field F] [Algebra (RatFunc (Qb p)) F] [FiniteDimensional (RatFunc (Qb p)) F]
  [Algebra (Qb p) F] [IsScalarTower (Qb p) (RatFunc (Qb p)) F]
  {n : ℕ} (G : GaussField₂ p n) (b : Place (Qb p) F) (𝒰 : Ultrafilter ℕ) (io : ℕ → (F →+* G.CC))
  (hov : ∀ᶠ N in (𝒰 : Filter ℕ), ∀ s : Qb p, io N (algebraMap (Qb p) F s) = G.io (algebraMap (Qb p) ℂ_[p] s))
  (hlim : ∀ z, b.1.valuation z < 1 → Tendsto (fun N => io N z) 𝒰 (𝓝 0))
include hov hlim

theorem exists_residue_limit {z : F} (hz : z ∈ b.1) : ∃ L ∈ G.C', Tendsto (fun N => io N z) 𝒰 (𝓝 L) ∧
    (L = 0 → b.1.valuation z < 1) := by
  obtain ⟨c, hc⟩ := exists_value_thm b hz
  refine ⟨G.io (algebraMap (Qb p) ℂ_[p] c), (G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩, ?_, fun h0 => ?_⟩
  · have h1 := (hlim _ hc).add_const (G.io (algebraMap (Qb p) ℂ_[p] c))
    rw [zero_add] at h1
    refine h1.congr' (hov.mono fun N hN => ?_)
    simp only [map_sub, hN c, sub_add_cancel]
  · have : c = 0 := (algebraMap (Qb p) ℂ_[p]).injective (G.io.injective (by rw [h0, map_zero, map_zero]))
    rw [this, map_zero, sub_zero] at hc
    exact hc

open Classical in
theorem valuation_lt_one_of_eventually_sum_eq_zero {m : ℕ} (ι : Fin m ↪ Fin n) (hU : (𝒰 : Filter ℕ) ≤ atTop)
    (hbd : ∀ z ∈ b.1, ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖io N z‖ ≤ C) (f : Fin n → F) (hf : ∀ l, f l ∈ b.1)
    (hz : ∀ᶠ N in (𝒰 : Filter ℕ), ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (f l)) = 0) :
    ∀ j, b.1.valuation (f (ι j)) < 1 := by
  choose L hL ht h0 using fun l => exists_residue_limit G b 𝒰 io hov hlim (hf l)
  have hw : ∀ l, Tendsto (fun N => scalingFactorImage G (Set.range ι) N l) 𝒰 (𝓝 (if l ∈ Set.range ι then 1 else 0)) :=
    fun l => by convert (tendsto_scalingFactorImage G (Set.range ι) l).mono_left hU
  have hs := tendsto_weighted_sum_sub_sum_zero ι 𝒰 G.θ (fun N l => scalingFactorImage G (Set.range ι) N l) (fun N l => io N (f l)) hw
    fun l => hbd _ (hf l)
  have h1 : Tendsto (fun N => ∑ j, G.θ (ι j) * io N (f (ι j))) 𝒰 (𝓝 0) := by
    have := hs.neg
    rw [neg_zero] at this
    refine this.congr' (hz.mono fun N hN => ?_)
    simp only
    rw [hN]; ring
  have h2 : Tendsto (fun N => ∑ j, G.θ (ι j) * io N (f (ι j))) 𝒰 (𝓝 (∑ j, G.θ (ι j) * L (ι j))) :=
    tendsto_finsetSum _ fun j _ => (ht (ι j)).const_mul _
  have h3 := tendsto_nhds_unique h2 h1
  have h4 : ∑ l, G.θ l * (if l ∈ Set.range ι then L l else 0) = ∑ j, G.θ (ι j) * L (ι j) := by
    rw [← sum_ite_mem_range_eq ι (fun l => G.θ l * L l)]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_ite, mul_zero]
  rw [h3] at h4
  have h5 := eq_zero_of_sum_theta_mul_eq_zero G _ (fun l => by split_ifs; exacts [hL l, zero_mem _]) h4
  intro j
  have := h5 (ι j)
  rw [if_pos ⟨j, rfl⟩] at this
  exact h0 _ this

end
end
end AbsoluteGrothendieck.W82.En
