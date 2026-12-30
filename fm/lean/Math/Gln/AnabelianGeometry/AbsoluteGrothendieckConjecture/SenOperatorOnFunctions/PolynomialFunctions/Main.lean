import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.CommutationInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.NewtonExpansion
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem poly_jet (hM : MagnusExpansion p) (hFr : FrameExists p) (hQ : BidegreeSpaceBasicProperties p)
    (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (hC : Ctx p ρ) (V : Subgroup F)
    (hV : V.Normal) (hVo : IsOpen (V : Set F)) (j : ℕ) (f : F → ℂ_[p]) :
    IsJetFunctional p V j f ↔ f ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow j) := by
  constructor
  · rintro ⟨hc, h1, hab, hd⟩
    refine ⟨hc, h1, fun y => ?_⟩
    cases j with
    | zero =>
      have h0 : ∀ z, f z = 0 := fun z => by
        have := hd [] (by simp) rfl z; simpa [dif, h1] using this
      have e : dy p V f y = 0 := by funext v; simp [dy, h0]
      rw [e]; exact zero_mem _
    | succ j =>
      refine _root_.AbsoluteGrothendieck.SenOperatorOnFunctions.Top.mem_QQ_of_dif_eq_zero p hM hFr hQ H0 F ρ hC V hV hVo j (dy p V f y) ?_ ?_ ?_
      · exact (hc.comp ((continuous_subtype_val).mul continuous_const)).sub (hc.comp continuous_subtype_val)
      · intro u v w; exact hab _ u.2 _ v.2 _ w.2 y
      · intro l hl
        rw [← poly_dif_congr V l (fun z => f (z * y) - f z) (dy p V f y) (fun w => rfl)]
        exact hd _ (fun v hv => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv; exact w.2) (by simpa using hl) y
  · intro hf
    refine ⟨hf.1, hf.2.1, fun u hu v hv w hw y => ?_, fun l hl hlen y => ?_⟩
    · exact bidegreeProductSpan_mul_mul_comm p ρ V _ (hf.2.2 y) ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
    · obtain ⟨l', rfl⟩ := poly_lift V l hl
      rw [poly_dif_congr V l' _ (dy p V f y) (fun w => rfl)]
      exact dif_eq_zero_of_mem_bidegreeProductSpan p ρ V j _ (hf.2.2 y) l' (by simpa using hlen)

theorem totalDegreeBelow_inter_snd_eq_zero (j : ℕ) : TotalDegreeBelow j ∩ {d : ℕ × ℕ | d.2 = 0} = TotalAndWeightOneDegreeBelow j 1 := by
  ext d; simp only [TotalDegreeBelow, TotalAndWeightOneDegreeBelow, Set.mem_inter_iff, Set.mem_setOf_eq]; omega

theorem totalDegreeBelow_inter_snd_lt_two (j : ℕ) : TotalDegreeBelow j ∩ {d : ℕ × ℕ | d.2 < 2} = TotalAndWeightOneDegreeBelow j 2 := by
  ext d; simp only [TotalDegreeBelow, TotalAndWeightOneDegreeBelow, Set.mem_inter_iff, Set.mem_setOf_eq]

theorem poly_of (hM : MagnusExpansion p) (hFr : FrameExists p) (hQ : BidegreeSpaceBasicProperties p) : PolynomialFunctionStatement p := by
  intro H0 F _ _ _ _ _ _ ρ hC V hV hVo j f
  obtain ⟨H, R, x, w, hF⟩ := hFr H0 F ρ hC V hV hVo
  have hJ := poly_jet p hM hFr hQ H0 F ρ hC V hV hVo j f
  refine ⟨hJ, ⟨fun ⟨h1, h2⟩ => ?_, fun hf => ?_⟩, ⟨fun ⟨h1, h2⟩ => ?_, fun hf => ?_⟩⟩
  · obtain ⟨hc, hf1, hq⟩ := hJ.1 h1
    refine ⟨hc, hf1, fun y => ?_⟩
    rw [← totalDegreeBelow_inter_snd_eq_zero, ← poly_inf p ρ V hF]
    exact Submodule.mem_inf.2 ⟨hq y, (poly_adj p ρ V _).1 (h2 y)⟩
  · have hs : ∀ y, dy p V f y ∈ BidegreeProductSpan p ρ V (TotalDegreeBelow j ∩ {d : ℕ × ℕ | d.2 = 0}) := fun y => (totalDegreeBelow_inter_snd_eq_zero j).symm ▸ hf.2.2 y
    refine ⟨hJ.2 ⟨hf.1, hf.2.1, fun y => bidegreeProductSpan_mono p ρ V Set.inter_subset_left (hs y)⟩, fun y => ?_⟩
    exact (poly_adj p ρ V _).2 (bidegreeProductSpan_mono p ρ V Set.inter_subset_right (hs y))
  · obtain ⟨hc, hf1, hq⟩ := hJ.1 h1
    refine ⟨hc, hf1, fun y => ?_⟩
    rw [← totalDegreeBelow_inter_snd_lt_two, ← poly_inf p ρ V hF]
    exact Submodule.mem_inf.2 ⟨hq y, (poly_adj2 p ρ V _).1 (h2 y)⟩
  · have hs : ∀ y, dy p V f y ∈ BidegreeProductSpan p ρ V (TotalDegreeBelow j ∩ {d : ℕ × ℕ | d.2 < 2}) := fun y => (totalDegreeBelow_inter_snd_lt_two j).symm ▸ hf.2.2 y
    refine ⟨hJ.2 ⟨hf.1, hf.2.1, fun y => bidegreeProductSpan_mono p ρ V Set.inter_subset_left (hs y)⟩, fun y => ?_⟩
    exact (poly_adj2 p ρ V _).2 (bidegreeProductSpan_mono p ρ V Set.inter_subset_right (hs y))

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
