import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FinitelyFixedStatements

noncomputable section
namespace ProPGrothendieck.IR
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
def IsCuspidalArithmeticAction (p : ℕ) [Fact p.Prime] {Q E k Ω : Type} [Group Q] [TopologicalSpace Q] [Group E] [Field k] [Field Ω] [Algebra k Ω] {F : IntermediateField k Ω} (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) (J : Set Q) : Prop :=
  ∃ S : Finset Ω, ∀ (s : Ω ≃+* Ω) (σ : k ≃+* k), (∀ z ∈ S, s z = z) → (∀ z, s (algebraMap k Ω z) = algebraMap k Ω (σ z)) → ∃ c : MulAut Q, Continuous c ∧ (∀ x, c x ∈ J ↔ x ∈ J) ∧
    (∀ (l : ProPLevel p J) c', IsOpenCharacteristicSubgroup l.O.toSubgroup → l.In c c' → ∀ m m' : l.Y.Q →* Multiplicative ℤ_[p], Continuous m → Continuous m' →
      om p (c' ∘ l.Y.a) (c' ∘ l.Y.b) m m' = (cyclotomicCharacter Ω p s : ℤ_[p]ˣ) * om p l.Y.a l.Y.b m m') ∧ ∀ e, ∃ e', (∀ z, π e' (s z) = s (π e z)) ∧ ∀ y y', j y' = e * j y * e⁻¹ → j (c y') = e' * j (c y) * e'⁻¹
def ForallCuspidalActionSetting (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k : Type) [Field k] (T : Cardinal → (_ _ _ _ _ : Prop) → Prop) : Prop := MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q _ _ _ F _ _ _ _ _ _ j π => ∀ 𝓘, IsHyperbolicCurveGroup p P 𝓘 → (∀ e, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) →
  T (Algebra.trdeg k F) (𝓘 ≠ {{1}}) (IsCuspidalArithmeticAction p j π (⋃₀ 𝓘)) (∀ U : OpenSubgroup Q, ∃ l : ProPLevel p (⋃₀ 𝓘), l.O.toOpenSubgroup ≤ U ∧ IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ G1 p {c | ∃ e, InducesOnLevel j l e c}) (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π) (∃ l : ProPLevel p (⋃₀ 𝓘), HasInfiniteOuterImageOnLevel j π l)
def ForallCuspidalActionFields (T : (_ _ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k : Type) [Field k] [CharZero k] [IsAlgClosed k], p ≠ 2 → p ∈ P → Cardinal.mk k ≤ Cardinal.continuum → ForallCuspidalActionSetting p P k fun _ _ => T
def CuspidalActionCriterion : Prop := ForallCuspidalActionFields fun r s c i => r ∧ s ↔ c ∧ i
def CuspidalActionExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), p ≠ 2 → 1 ≤ d → ¬ ForallCuspidalActionSetting p {p} ℂ fun t u _ _ c i => t = d → u → c → ¬ i
def LevelsDetermineUnderLargerGroup : Prop := TowerLevels₃.ForAllFieldsAndGroups fun p _ k Q _ _ _ _ _ _ => ∀ (F H : Type) [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] (j : Q →* H)
  (π : H →* (k ≃ₐ[F] k)) (κ : H →* MulAut Q) P 𝓘, IsSubPadic p F → Continuous j → Function.Injective j → Continuous π → IsOpen (π.range : Set (k ≃ₐ[F] k)) → j.range ≤ π.ker → (∀ e q, j (κ e q) = e * j q * e⁻¹) → p ∈ P →
  IsHyperbolicCurveGroup p P 𝓘 → TowerLevels₃.IsStableUnderAction κ (⋃₀ 𝓘) → (∀ U : OpenSubgroup Q, ∃ l : ProPLevel p (⋃₀ 𝓘), l.O.toOpenSubgroup ≤ U ∧ TowerLevels₃.IsStableUnderAction κ l.O ∧ ∃ T : BranchedGaloisCover k l.Y.Q, l.ActsOnLevelTowerNearOne π κ T) →
  ∃ (T : BranchedGaloisCover k Q) (Φ : H →* RingAut T.KK), TowerLevels₃.TowerHasGroupType p P T ∧ TowerLevels₃.PlaceStabilizers k T.af = 𝓘 ∧ TowerLevels₃.IsSmoothSemilinearAction₂ π Φ ∧ Φ.comp j = T.af
def K5 : Prop := ForallCuspidalActionFields fun r s c i => r → s → c ∧ i
def K6 : Prop := ForallCuspidalActionFields fun r s c i => c → r ∧ (i → s)
def OfK2 : Prop := (SubPadicSubfieldExists → LevelsDetermineUnderLargerGroup → OneLayerGivesAllLayers → Z1 → IrreducibleLayersCriterion → K5) ∧ (SubPadicSubfieldExists → FinitelyFixedComplexBases → K6) ∧ (K5 → K6 → CuspidalActionCriterion) ∧ (IK → HyperbolicCurveExample → CuspidalActionExample)
end ProPGrothendieck.IR
