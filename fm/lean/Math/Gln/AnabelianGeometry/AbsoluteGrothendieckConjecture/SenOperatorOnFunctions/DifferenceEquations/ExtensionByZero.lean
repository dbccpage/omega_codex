import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DifferenceEquations.CocycleRule
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.DifferenceEquations
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

open Classical in
def int_ext (V : Subgroup F) (g : V → ℂ_[p]) : F → ℂ_[p] := fun y => if hy : y ∈ V then g ⟨y, hy⟩ else 0

theorem int_ext_mem (V : Subgroup F) (g : V → ℂ_[p]) (v : V) : int_ext p V g (v : F) = g v := by
  simp [int_ext]

theorem int_ext_cont {V : Subgroup F} (hVo : IsOpen (V : Set F)) (g : V → ℂ_[p]) (hg : Continuous g) :
    Continuous (int_ext p V g) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ V
  · have hon : ContinuousOn (int_ext p V g) (V : Set F) := by
      rw [continuousOn_iff_continuous_restrict]
      show Continuous fun y : (V : Set F) => int_ext p V g y
      have e : (fun y : (V : Set F) => int_ext p V g y) = fun y => g ⟨y.1, y.2⟩ := by
        funext y; simp [int_ext]
      rw [e]
      exact hg.comp (continuous_subtype_val.subtype_mk _)
    exact hon.continuousAt (hVo.mem_nhds hx)
  · refine (continuousAt_const (y := (0 : ℂ_[p]))).congr ?_
    exact Filter.mem_of_superset ((V.isClosed_of_isOpen hVo).isOpen_compl.mem_nhds hx)
      fun y hy => by show (0 : ℂ_[p]) = int_ext p V g y; have hy' : y ∉ V := hy; simp [int_ext, hy']

theorem int_ext_norm (V : Subgroup F) (g : V → ℂ_[p]) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ v, ‖g v‖ ≤ C)
    (y : F) : ‖int_ext p V g y‖ ≤ C := by
  unfold int_ext
  split_ifs
  · exact hg _
  · simpa using hC

theorem int_mk_eq {V : Subgroup F} (hN : V.Normal) {x y : F} (h : y * x⁻¹ ∈ V) :
    (QuotientGroup.mk y : F ⧸ V) = QuotientGroup.mk x := by
  rw [QuotientGroup.eq]
  have h2 := hN.conj_mem _ (V.inv_mem h) y⁻¹
  have e : y⁻¹ * (y * x⁻¹)⁻¹ * y⁻¹⁻¹ = y⁻¹ * x := by group
  rwa [e] at h2

open Classical in
def int_h (V : Subgroup F) (h0 : V → ℂ_[p]) (u' : F ⧸ V → V → ℂ_[p]) : F → ℂ_[p] := fun y =>
  if y ∈ V then int_ext p V h0 y else
    int_ext p V h0 (y * (QuotientGroup.mk y : F ⧸ V).out⁻¹) +
      int_ext p V (u' (QuotientGroup.mk y)) (y * (QuotientGroup.mk y : F ⧸ V).out⁻¹)

theorem int_h_cont {V : Subgroup F} (hN : V.Normal) (hVo : IsOpen (V : Set F)) (h0 : V → ℂ_[p])
    (u' : F ⧸ V → V → ℂ_[p]) (hc : Continuous h0) (hc' : ∀ q, Continuous (u' q)) :
    Continuous (int_h p V h0 u') := by
  rw [continuous_iff_continuousAt]
  intro x
  have hW : {y : F | y * x⁻¹ ∈ V} ∈ 𝓝 x :=
    (hVo.preimage (continuous_mul_right x⁻¹)).mem_nhds (by simp [V.one_mem])
  by_cases hx : x ∈ V
  · refine (int_ext_cont p hVo h0 hc).continuousAt.congr (Filter.mem_of_superset hW fun y hy => ?_)
    have hy : y ∈ V := by
      have := V.mul_mem hy hx
      simpa using this
    simp [int_h, hy]
  · set o := (QuotientGroup.mk x : F ⧸ V).out
    have hg : Continuous fun y => int_ext p V h0 (y * o⁻¹) +
        int_ext p V (u' (QuotientGroup.mk x)) (y * o⁻¹) :=
      ((int_ext_cont p hVo h0 hc).comp (continuous_mul_right _)).add
        ((int_ext_cont p hVo _ (hc' _)).comp (continuous_mul_right _))
    refine hg.continuousAt.congr (Filter.mem_of_superset hW fun y hyW => ?_)
    have hyW' : y * x⁻¹ ∈ V := hyW
    have hy : y ∉ V := fun h => hx (by
      have := V.mul_mem (V.inv_mem hyW') h
      simpa using this)
    show _ = int_h p V h0 u' y
    simp only [int_h, if_neg hy]
    rw [int_mk_eq hN hyW']

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.DifferenceEquations
