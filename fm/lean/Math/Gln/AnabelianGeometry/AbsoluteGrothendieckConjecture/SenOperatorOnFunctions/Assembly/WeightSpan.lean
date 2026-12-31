import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.BidegreeInduction
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem spanned_polynomial_differences (hS : EigenSpanSpannedByWeightVectors p) (hF : PolyDifferenceFiniteDim p) (hG : GaloisActionStep p) (hL : DirectionalLeibnizRule p) (hQ : BidegreeSpaceBasicProperties p)
    (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (hC : Ctx p ρ)
    (T : Module.End ℂ_[p] (F → ℂ_[p])) (hT : IsSen p (ac p ρ) T) (V : Subgroup F) (hV : V.Normal)
    (hVo : IsOpen (V : Set F)) (j n : ℕ) (D : Set (ℕ × ℕ)) (hD : D ⊆ TotalDegreeBelow j)
    (hP : ∀ f ∈ BidegreeFunctionals p ρ V D, PP T n f = 0) : Spd p ρ (BidegreeFunctionals p ρ V D) := by
  obtain ⟨R, w, L, -, hLa, -, -⟩ := hL H0 F ρ hC T hT V hV hVo j
  obtain ⟨-, -, -, -, -, -, -, -, polarization_condition, hsub⟩ := hQ H0 F ρ hC V hV hVo
  obtain ⟨S, hS0⟩ := hsub D
  have hm : ∀ f, f ∈ S ↔ f ∈ BidegreeFunctionals p ρ V D := fun f => by rw [← hS0]; rfl
  obtain ⟨hfn, S1, hS1, hS1e⟩ := hF H0 F ρ hC T hT V hV hVo (j + 1)
  have hP1 : ∀ f ∈ S, f ∈ Pol p V (j + 1) := fun f hf => polarization_condition j (SS_mono₂ p ρ V hD ((hm f).1 hf))
  have hle : S ≤ S1 := fun f hf => by
    have := hP1 f hf
    rw [← hS1e] at this
    exact this
  have hfd : FiniteDimensional ℂ_[p] S := Submodule.finiteDimensional_of_le hle
  obtain ⟨H, hHo, hH0, hst⟩ := hG H0 F ρ hC V hV hVo
  obtain ⟨H', hH'o, hH', hsp⟩ := hS hC.1.1 F (ac p ρ) T hT S H hHo hfd (fun f hf => (hfn f (hP1 f hf)).1)
    (fun σ hσ f hf => (hm _).2 (hst D σ hσ f ((hm f).1 hf)))
    ((semisimpleFallingFactorialCriterion_holds ℂ_[p] _ T n).2 S (fun f hf => (hm _).2 (hLa D hD f ((hm f).1 hf)).1)
      fun f hf => hP f ((hm f).1 hf))
  refine ⟨H', hH'o, hH'.trans hH0, fun f hf => Submodule.span_mono ?_ (hsp f ((hm f).2 hf))⟩
  rintro f' ⟨h1, k, hk⟩
  refine ⟨(hm f').1 h1, k, fun σ hσ y => ?_⟩
  have := hk σ hσ y
  rwa [ac, dif_pos σ.2] at this

variable (hE : AuxiliaryIntermediateStatement p) (hS : EigenSpanSpannedByWeightVectors p) (hF : PolyDifferenceFiniteDim p) (hG : GaloisActionStep p) (hL : DirectionalLeibnizRule p) (hQ : BidegreeSpaceBasicProperties p)
  (hY : PolynomialFunctionStatement p)
include hE hS hF hG hL hQ hY

theorem top_s1_of (h1 : P1_Cut p) : SenOperatorBoundFirst p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc V hV hVo j
  have hC := senOnFunctions_setting_holds p H0 F ρ g n α β x hM hW c hc
  obtain ⟨T, hT⟩ := hE hM.1.1 F (ac p ρ)
  have e : {f | IsJetFunctional p V j f ∧ KillsWeightOneIdeal p ρ V f} = BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j 1) :=
    Set.ext fun f => (hY H0 F ρ hC V hV hVo j f).2.1
  rw [e]
  exact spanned_polynomial_differences p hS hF hG hL hQ H0 F ρ hC T hT V hV hVo j 2 _ (fun d hd => hd.1)
    (h1 H0 F ρ g n α β x hM hW c hc T hT V hV hVo j)

theorem top_s2_of (h2 : P2_Cut p) : SenOperatorBoundSecond p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc V hV hVo j
  have hC := senOnFunctions_setting_holds p H0 F ρ g n α β x hM hW c hc
  obtain ⟨T, hT⟩ := hE hM.1.1 F (ac p ρ)
  have e : {f | IsJetFunctional p V j f ∧ KillsWeightOneIdealSq p ρ V f} = BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j 2) :=
    Set.ext fun f => (hY H0 F ρ hC V hV hVo j f).2.2
  rw [e]
  exact spanned_polynomial_differences p hS hF hG hL hQ H0 F ρ hC T hT V hV hVo j 3 _ (fun d hd => hd.1)
    (h2 H0 F ρ g n α β x hM hW c hc T hT V hV hVo j)

theorem top_good_of (h3 : P3_Cut p) : GoodnessStatement p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc V hV hVo j
  have hC := senOnFunctions_setting_holds p H0 F ρ g n α β x hM hW c hc
  obtain ⟨T, hT⟩ := hE hM.1.1 F (ac p ρ)
  have e : {f | IsJetFunctional p V j f} = BidegreeFunctionals p ρ V (TotalDegreeBelow j) :=
    Set.ext fun f => (hY H0 F ρ hC V hV hVo j f).1
  rw [e]
  exact spanned_polynomial_differences p hS hF hG hL hQ H0 F ρ hC T hT V hV hVo j (j + 1) _ (fun d hd => hd)
    (h3 H0 F ρ g n α β x hM hW c hc T hT V hV hVo j)
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.Top
