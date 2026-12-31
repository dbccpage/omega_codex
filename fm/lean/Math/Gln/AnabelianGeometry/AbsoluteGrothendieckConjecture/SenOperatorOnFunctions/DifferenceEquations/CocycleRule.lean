import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.DifferenceEquations
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem int_mem_out {V : Subgroup F} (hN : V.Normal) (y : F) :
    y * (QuotientGroup.mk y : F ⧸ V).out⁻¹ ∈ V := by
  have h := QuotientGroup.out_eq' (QuotientGroup.mk y : F ⧸ V)
  rw [QuotientGroup.eq] at h
  have h2 := hN.conj_mem _ h (QuotientGroup.mk y : F ⧸ V).out
  simpa [mul_assoc] using h2

theorem translateDifference_mul (V : Subgroup F) (f : F → ℂ_[p]) (y1 : V) (y2 : F) :
    dy p V f ((y1 : F) * y2) = (fun w : V => dy p V f y2 (w * y1)) + dy p V f (y1 : F) := by
  funext w
  simp only [dy, Pi.add_apply, Subgroup.coe_mul, mul_assoc]
  abel
end

theorem int_first (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (hC : Ctx p ρ)
    (V : Subgroup F) (hN : V.Normal) (hVo : IsOpen (V : Set F)) (R : ℕ) (b : Fin R → (⊤ : Subgroup V))
    (hb : IsFreeProPBasis p ⊤ R b) (hMAG : MagnusExpansion p) (hQF : BidegreeSpaceBasicProperties p) (D : Set (ℕ × ℕ)) (hD : D.Finite)
    (hL : IsLowerSet D) (e : F → ℂ_[p]) (he : Continuous e) (he1 : e 1 = 0)
    (hr : ∀ r, dy p V e ((b r : V) : F) ∈ BidegreeProductSpan p ρ V D)
    (hq : ∀ q : F ⧸ V, q.out ∉ V → dy p V e q.out ∈ BidegreeProductSpan p ρ V D) : e ∈ BidegreeFunctionals p ρ V D := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hVo).isCompact
  obtain ⟨hfin, -, -, htr, -⟩ := hQF H0 F ρ hC V hN hVo
  have : FiniteDimensional ℂ_[p] (BidegreeProductSpan p ρ V D) := hfin D hD
  have hcl : IsClosed ((BidegreeProductSpan p ρ V D : Set (V → ℂ_[p]))) := Submodule.closed_of_finiteDimensional _
  set K : Set V := {y | dy p V e (y : F) ∈ BidegreeProductSpan p ρ V D}
  have hKc : IsClosed K := by
    refine hcl.preimage (continuous_pi fun w => ?_)
    exact (he.comp (continuous_const.mul continuous_subtype_val)).sub continuous_const
  have hK1 : (1 : V) ∈ K := by
    show dy p V e ((1 : V) : F) ∈ BidegreeProductSpan p ρ V D
    have : dy p V e ((1 : V) : F) = 0 := by funext w; simp [dy]
    rw [this]; exact zero_mem _
  have hKb : ∀ v ∈ K, ∀ r, v * ((b r : V)) ∈ K := by
    intro v hv r
    show dy p V e (((v * (b r : V) : V)) : F) ∈ BidegreeProductSpan p ρ V D
    rw [Subgroup.coe_mul, translateDifference_mul]
    exact add_mem (htr D hL _ (hr r) v) hv
  have hKu := (hMAG V R b (hC.2.2 V hVo).1 hb).1 K hKc hK1 hKb
  have hV : ∀ v : V, dy p V e (v : F) ∈ BidegreeProductSpan p ρ V D := fun v => by
    have : v ∈ K := by rw [hKu]; trivial
    exact this
  refine ⟨he, he1, fun y => ?_⟩
  set o := (QuotientGroup.mk y : F ⧸ V).out
  have hy : y * o⁻¹ ∈ V := int_mem_out hN y
  by_cases ho : o ∈ V
  · have : y ∈ V := by simpa using V.mul_mem hy ho
    exact hV ⟨y, this⟩
  · have e1 : y = ((⟨y * o⁻¹, hy⟩ : V) : F) * o := by simp
    rw [e1, translateDifference_mul]
    exact add_mem (htr D hL _ (hq _ ho) _) (hV _)

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.DifferenceEquations
