import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.NoFiniteOrbitStatement

namespace ProPGrothendieck.SO.M
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
def A0 {Q E k Ω : Type} [Group Q] [TopologicalSpace Q] [Group E] [Field k] [Field Ω] [Algebra k Ω] {F : IntermediateField k Ω} (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) (J : Set Q) : Prop :=
  ∃ S : Finset Ω, ∀ (s : Ω ≃+* Ω) (σ : k ≃+* k), (∀ z ∈ S, s z = z) → (∀ z, s (algebraMap k Ω z) = algebraMap k Ω (σ z)) → ∃ c, IR.SingleIrreducibleLayer.ConjugatesActionBy j π s c ∧ ∀ x, c x ∈ J ↔ x ∈ J
def ForallAlgClosedBases (T : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k], p ≠ 2 → Cardinal.mk k ≤ Cardinal.continuum → T p k
def P1 : Prop := ForallAlgClosedBases fun p _ k _ => ∀ P : Set ℕ, p ∈ P → MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q _ _ _ _ _ _ _ _ _ _ j π => ∀ 𝓘, IR.IsHyperbolicCurveGroup p P 𝓘 → (∀ e, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) →
  ((A0 j π (⋃₀ 𝓘) ∧ ∀ U : OpenSubgroup Q, ∃ l : ProPLevel p (⋃₀ 𝓘), l.O.toOpenSubgroup ≤ U ∧ IR.HasInfiniteOuterImageOnLevel j π l ∧ NoFiniteCyclicOrbitOnLevel j l) ↔ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π ∧ ∃ l : ProPLevel p (⋃₀ 𝓘), IR.HasInfiniteOuterImageOnLevel j π l)
def MarkedArithmeticCurveCriterion : Prop := ForallAlgClosedBases fun p _ k _ => MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q E _ _ _ _ _ _ _ _ _ j π => ∀ g n (a b : Fin g → Q) (x : Fin (n + 1) → Q), AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p a b x → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  (∀ e, ∀ y ∈ ⋃₀ MarkedSurfaceGroups.In x, e * j y * e⁻¹ ∈ j '' ⋃₀ MarkedSurfaceGroups.In x) → (j.range ⊔ Subgroup.centralizer (j.range : Set E)).index = 0 → (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (MarkedSurfaceGroups.In x) j π ↔ A0 j π (⋃₀ MarkedSurfaceGroups.In x) ∧ MarkedSurfaceGroups.NoFiniteOrbitOffMarks x j)
end ProPGrothendieck.SO.M
