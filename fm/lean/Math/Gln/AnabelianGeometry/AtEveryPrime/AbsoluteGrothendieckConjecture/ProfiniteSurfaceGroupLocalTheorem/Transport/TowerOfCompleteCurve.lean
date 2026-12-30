import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Transport.TowerOfCompleteCurve
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Tr
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up QuotientKernel IsOpenNormalInExtension Quo InAll IsCompatiblePrimitiveRootSystem₃ Lin IsGaloisTowerRamifiedAtCusps IsSemilinearTowerAction₂ IsArithmeticSemilinearAction IsQuotW IsQuotE)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem genus_le_and_ker_iff_fixesMaxProPUnramified_atEveryPrime (hp : 2 ≤ p) (hGen : ClosedSurfaceTowers.QuotientBoundByGenusAtEveryPrime p) {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
    [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] {g1 : ℕ} {a b : Fin g1 → (⊤ : Subgroup F1)} (hP : ProP p F1)
    (hM : SurfSys p ⊤ g1 a b) {ρ : GaM M →* F1} (hc : Continuous ρ) (hs : Function.Surjective ρ)
    (hA : ∀ (V : Place (Qb p) M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), CurveSurfaceGroup.Ine V O δ → ρ δ = 1) :
    g1 ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) M ∧ (FunctionFieldAdelesRiemannRoch.gen (Qb p) M = g1 →
      ∀ γ : GaM M, ρ γ = 1 ↔ FixesMaxProPUnramifiedOutside p (∅ : Finset (Place (Qb p) M)) γ) := by
  have h1 : ∀ γ : GaM M, FixesMaxProPUnramifiedOutside p (∅ : Finset (Place (Qb p) M)) γ → ρ γ = 1 := fun γ hγ =>
    tr_one _ fun N hN hn => hγ (N.comap ρ) inferInstance (hN.preimage hc)
      (by rw [Subgroup.index_comap_of_surjective _ hs]; exact hP N hN hn) fun V O _ hO δ hδ => by
        rw [Subgroup.mem_comap, hA V O δ ⟨hO, hδ⟩]
        exact one_mem _
  obtain ⟨k1, k2⟩ := hGen hp M F1 g1 a b ρ hP hM hc hs h1
  exact ⟨k1, fun h γ => ⟨k2 h.le γ, h1 γ⟩⟩

end

end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Tr
