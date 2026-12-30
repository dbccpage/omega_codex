import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaDefs

noncomputable section
namespace ProPGrothendieck.IR
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
section
variable (p : ℕ) [Fact p.Prime] {Q E K Ω : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) (𝓘 : Set (Set Q))
def HasReferenceCurveModel (G : Set (Q → Q)) : Prop := ∃ (K₀ : Type) (_ : Field K₀), IsSubPadic p K₀ ∧ ¬ MarkedSurfaceGroups.ForallProfiniteExtension K₀ fun _ Q₀ _ _ _ F₀ _ _ _ _ _ _ j₀ π₀ => ∀ (φ : Q ≃ₜ* Q₀) (i : Q →* _) (l : ProPLevel p (⋃₀ 𝓘)), (∀ y, i y = j₀ (φ y)) →
  SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 i π₀ → HasInfiniteOuterImageOnLevel i π₀ l → ¬ ∀ e, π₀ e ∈ Ge F₀ → ∃ c ∈ G, ∀ y, i (c y) = e * i y * e⁻¹
def IsMarkedSurfaceGroupCyclotomic : Prop := (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ ∃ (g : ℕ) (a b : Fin g → Q), IsProPSurfaceGroup p a b ∧ SurfaceActionLimitTower.ActsCyclotomicallyOnSecondHomology p j π a b ∧ 𝓘 = {{1}} ∨ ∃ (n : ℕ) (x : Fin (n + 1) → Q), AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p a b x ∧
  (∀ e c, ∃ q w, AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p (x c) (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) w ∧ e * j (x c) * e⁻¹ = j (q * w * q⁻¹)) ∧ 𝓘 = MarkedSurfaceGroups.In x
end
def ReferenceCurveCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ _ _ _ _ F _ _ _ _ _ _ j π => ∀ 𝓘, IsMarkedSurfaceGroupCyclotomic p j π 𝓘 →
  HasReferenceCurveModel p 𝓘 {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹} → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π
def ForallReferenceCurveSetting (T : ℕ → Cardinal → Prop → Prop → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] (A : Finset Ω)
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω))
  (N : Subgroup E) 𝓘, p ≠ 2 → IsSubPadic p K → F = .adjoin K A → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range → N.Normal → N ⊓ j.range = ⊥ →
    (∀ s : Ω ≃ₐ[F] Ω, MarkedSurfaceGroups.MemCodimOneInertia K A s → s ∈ N.map π) → T p (Algebra.trdeg K F) (IsMarkedSurfaceGroupCyclotomic p j π 𝓘 ∧ HasReferenceCurveModel p 𝓘 {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹}) (MarkedSurfaceGroups.IsCurveGroupUnramifiedInCodimOne p j π 𝓘 N)
def ReferenceCurveTowerCriterion : Prop := ForallReferenceCurveSetting fun _ _ s t => s → t
def MM : Prop := ∀ q d : ℕ, q.Prime → q ≠ 2 → 1 ≤ d → ¬ ForallReferenceCurveSetting fun p t s _ => p = q → t = d → ¬ s
def CharacterOnLevelsReferenceCurve : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → MarkedSurfaceGroups.ForallProfiniteExtension K fun Ω _ _ _ _ _ _ _ _ _ _ _ j π => ∀ 𝓘, (∀ P, p ∈ P → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π → IsHyperbolicCurveGroup p P 𝓘) ∧ (IsMarkedSurfaceGroupCyclotomic p j π 𝓘 → ∀ l : ProPLevel p (⋃₀ 𝓘), MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup →
  ∀ e c, InducesOnLevel j l e c → ∀ m m' : l.Y.Q →* Multiplicative ℤ_[p], Continuous m → Continuous m' → om p (c ∘ l.Y.a) (c ∘ l.Y.b) m m' = (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) * om p l.Y.a l.Y.b m m')
def OfM : Prop := (CharacterOnLevelsReferenceCurve → IK → ReferenceCurveCriterion) ∧ (MarkedSurfaceGroups.GenericLineStatement → MarkedSurfaceGroups.PurelyTranscendentalDescent → MarkedSurfaceGroups.TotalSpaceUnramifiedInCodimOne → ReferenceCurveCriterion → ReferenceCurveTowerCriterion)
end ProPGrothendieck.IR
