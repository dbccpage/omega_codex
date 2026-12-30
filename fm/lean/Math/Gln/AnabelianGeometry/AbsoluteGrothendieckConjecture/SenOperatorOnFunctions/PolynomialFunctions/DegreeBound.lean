import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.Restriction
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {H0 : Subgroup (padicInertiaSubgroup p)}
  (ρ : H0 →* MulAut F)

theorem continuous_extendByZero (V : Subgroup F) (hV : IsOpen (V : Set F)) (q : F) {h : V → ℂ_[p]} (hc : Continuous h) :
    Continuous (xt p V q h) := by
  let U : Set F := {y | y * q⁻¹ ∈ V}
  have hUo : IsOpen U := hV.preimage (continuous_mul_right q⁻¹)
  have hUc : IsOpen Uᶜ := ((Subgroup.isClosed_of_isOpen V hV).preimage (continuous_mul_right q⁻¹)).isOpen_compl
  have hon : ContinuousOn (xt p V q h) U := by
    rw [continuousOn_iff_continuous_restrict]
    convert hc.comp (((continuous_subtype_val (p := fun y : F => y ∈ U)).mul continuous_const).subtype_mk
      (fun y : U => (show (y : F) * q⁻¹ ∈ V from y.2))) using 1
    funext y; exact dif_pos (show (y : F) * q⁻¹ ∈ V from y.2)
  have hoff : ContinuousOn (xt p V q h) Uᶜ :=
    (continuousOn_const (c := (0 : ℂ_[p]))).congr (fun y hy => dif_neg (show ¬ (y * q⁻¹ ∈ V) from hy))
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ U
  · exact hon.continuousAt (hUo.mem_nhds hy)
  · exact hoff.continuousAt (hUc.mem_nhds hy)

theorem extendByZero_mem_Pol (V : Subgroup F) (hV : IsOpen (V : Set F)) (j : ℕ) {h : V → ℂ_[p]}
    (hh : h ∈ BidegreeProductSpan p ρ V (TotalDegreeBelow j)) (q : F) : xt p V q h ∈ Pol p V j := by
  refine ⟨continuous_extendByZero p V hV q (continuous_of_mem_bidegreeProductSpan p ρ V _ hh), fun l hl hlen y => ?_⟩
  obtain ⟨l', rfl⟩ := poly_lift V l hl
  have hlen' : l'.length = j := by simpa using hlen
  by_cases hy : y * q⁻¹ ∈ V
  · rw [poly_dif_congr V l' _ (fun w => h (w * ⟨y * q⁻¹, hy⟩)) ?_]
    · exact dif_eq_zero_of_mem_bidegreeProductSpan p ρ V j _ (translate_mem_bidegreeProductSpan p ρ V _ (isLowerSet_totalDegreeBelow j) hh _) l' hlen'
    · intro w
      have hw : (w : F) * y * q⁻¹ ∈ V := by simpa [mul_assoc] using V.mul_mem w.2 hy
      simp only [xt]; rw [dif_pos hw]; congr 1; ext; simp [mul_assoc]
  · rw [poly_dif_congr V l' _ (fun _ => (0 : ℂ_[p])) ?_]
    · exact poly_dif_zero l'
    · intro w; simp only [xt]; rw [dif_neg]; intro hw; apply hy
      have := V.mul_mem (V.inv_mem w.2) hw
      simpa [mul_assoc] using this

theorem SS_totalDegreeBelow_subset_Pol (V : Subgroup F) (j : ℕ) : BidegreeFunctionals p ρ V (TotalDegreeBelow j) ⊆ Pol p V (j + 1) := by
  intro f hf
  refine ⟨hf.1, fun l hl hlen y => ?_⟩
  rcases List.eq_nil_or_concat l with rfl | ⟨l0, v, rfl⟩
  · simp at hlen
  simp only [List.concat_eq_append] at hl hlen ⊢
  have hv : v ∈ V := hl v (by simp)
  rw [poly_dif_concat, ← poly_dif_sub]
  obtain ⟨l', rfl⟩ := poly_lift V l0 (fun w hw => hl w (by simp [hw]))
  have hlen' : l'.length = j := by simpa using hlen
  rw [poly_dif_congr V l' _ (dy p V f (v * y) - dy p V f y) ?_]
  · exact dif_eq_zero_of_mem_bidegreeProductSpan p ρ V j _ (sub_mem (hf.2.2 _) (hf.2.2 _)) l' hlen'
  · intro w; simp only [dy, Pi.sub_apply, mul_assoc]; ring

end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
