import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.InductiveStep.MonomialBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.InductiveStepBounds
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)

theorem step_hom_bound (hSM : HomSmallOnLevel p) (hC : Ctx p ρ) (V : Subgroup F) (hV : IsOpen (V : Set F))
    (φ : V → ℂ_[p]) (hφ : isContinuousHomToCp p V φ) (hk : KillsInterCuspSubgroup V φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : V),
      MemKerAbelianisationModPow p V k v → ‖φ v‖ ≤ C * ((p : ℝ)⁻¹) ^ k := by
  obtain ⟨C, hC0, h⟩ := hSM H0 F ρ hC V hV φ hφ hk
  refine ⟨C, hC0, fun k v hv => ?_⟩
  have := h k v hv
  rwa [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, ← inv_pow] at this

theorem step_mon_bound (hSM : HomSmallOnLevel p) (hC : Ctx p ρ) (V : Subgroup F) (hV : IsOpen (V : Set F))
    (t : ℕ × ℕ) (M : V → ℂ_[p]) (hM : M ∈ Mon p ρ V t) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : V),
      MemKerAbelianisationModPow p V k v → ‖M v‖ ≤ C * (((p : ℝ)⁻¹) ^ k) ^ (t.1 + t.2) := by
  obtain ⟨l0, l1, hl0, hl1, h0, h1, rfl⟩ := hM
  have hb : ∀ (l : List (V → ℂ_[p])) (w : ℤ), (∀ φ ∈ l, φ ∈ WeightHomsKillingCusps p ρ V w) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : V), MemKerAbelianisationModPow p V k v →
        ‖l.prod v‖ ≤ C * (((p : ℝ)⁻¹) ^ k) ^ l.length := fun l w hl =>
    step_list_bound p (fun (k : ℕ) (v : V) => MemKerAbelianisationModPow p V k v)
      (fun k => ((p : ℝ)⁻¹) ^ k) (fun k => by positivity) l (fun φ hφ => by
        obtain ⟨⟨H, -, -, hE⟩, hk⟩ := hl φ hφ
        exact step_hom_bound p ρ hSM hC V hV φ hE.1 hk)
  obtain ⟨C0, hC0, hb0⟩ := hb l0 0 h0
  obtain ⟨C1, hC1, hb1⟩ := hb l1 1 h1
  refine ⟨C0 * C1, mul_nonneg hC0 hC1, fun k v hv => ?_⟩
  rw [Pi.mul_apply, norm_mul, pow_add, ← hl0, ← hl1]
  calc ‖l0.prod v‖ * ‖l1.prod v‖ ≤ (C0 * (((p : ℝ)⁻¹) ^ k) ^ l0.length) *
        (C1 * (((p : ℝ)⁻¹) ^ k) ^ l1.length) :=
      mul_le_mul (hb0 k v hv) (hb1 k v hv) (norm_nonneg _) (mul_nonneg hC0 (by positivity))
    _ = _ := by ring
end
end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
