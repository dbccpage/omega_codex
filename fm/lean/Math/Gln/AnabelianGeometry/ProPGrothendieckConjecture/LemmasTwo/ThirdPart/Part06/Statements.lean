import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.Q
open Module
open ProPGrothendieck.AbsoluteGenusZero (CurveHomProduct IsCurvePermutingAction)
open ProPGrothendieck.MotivicMarkedExtensions.T1 (IsGaloisExtensionByGroup)
open ProPGrothendieck.MotivicMarkedExtensions.T1.K (IsHyperbolicCurveGroup₂ FillsCusps)
open ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G (PrimeFreeCorrespondence RealizesCorrespondenceSum)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
def CorrespondenceCutsOutClasses (Λ : Set ℕ) (p : ℕ) {K Ω Q E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (S : Set Q) (j : Q →* E) (π : E →* (Ω ≃ₐ[K] Ω)) : Prop :=
  ∀ (O : OpenSubgroup Q) (N : Subgroup E), (∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) → ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra Ω Ω') (_ : IsAlgClosed Ω') (r : ℕ) (C : Fin r → IntermediateField Ω Ω')
  (x : PrimeFreeCorrespondence C →₀ ℚ) (σ : N →* Equiv.Perm (Fin r)) (a : N → Fin r → RingAut Ω'), (∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ (∀ e, (∃ y : O, j y = e.1) → σ e i = i ∧ a e i z = z) ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) ∧
  ∀ l ∈ Λ, ∀ [Fact l.Prime], ∃ (ε : _) (ρ : N → End ℂ_[l] (CurveHomProduct l C)) (T : Submodule.span ℂ_[l] (AbsoluteGenusZero.PadicComplexHoms l {x : O | x.1 ∈ S}) →ₗ[ℂ_[l]] CurveHomProduct l C), RealizesCorrespondenceSum x ε ∧ ε * ε = ε ∧ ε.range = T.range ∧ Function.Injective T ∧
    ∀ e : N, IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e) ∧ Commute ε (ρ e) ∧ (l = p ∨ π e = 1 → ∀ v w, (∀ x y : O, j y = e * j x * e.1⁻¹ → w.1 y = v.1 x) → T w = ρ e (T v))
variable (Λ : ℕ → Set ℕ)
def AllHyperbolicTypesOneOddPrime : Prop := T1.K.ForallExtensionPreservingSubgroupUnion fun l _ _ _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π _ => IsHyperbolicCurveGroup₂ l 𝓘 → ∀ p, p.Prime → p ≠ 2 → (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ 𝓘 j π ↔ CorrespondenceCutsOutClasses (Λ p) p (⋃₀ 𝓘) j π)
def OneRelatorGroupOneOddPrime : Prop := T1.K.ForallExtensionPreservingSubgroupUnion fun l _ _ _ P _ _ _ _ _ _ _ _ _ 𝓘 j π _ => ∀ g n (a b : Fin g → P) (x : Fin n → P), 3 ≤ 2 * g + n → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b x → 𝓘 = MarkedSurfaceGroups.MarkInertiaGroups x → ∀ p, p.Prime → p ≠ 2 → (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ 𝓘 j π ↔ CorrespondenceCutsOutClasses (Λ p) p (⋃₀ 𝓘) j π)
def ClauseAtAllPrimes : Prop := AllHyperbolicTypesOneOddPrime (fun _ => Set.univ) ∧ OneRelatorGroupOneOddPrime fun _ => Set.univ
def B1 : Prop := AllHyperbolicTypesOneOddPrime ({·}) ∧ OneRelatorGroupOneOddPrime ({·})
set_option synthInstance.maxHeartbeats 100000 in
def CurveOfFilledLayers : Prop := T1.K.ForallExtensionPreservingSubgroupUnion fun l _ K κ P E _ _ _ _ _ _ _ _ 𝓘 j π _ => IsHyperbolicCurveGroup₂ l 𝓘 → (∀ (O : OpenSubgroup P) (P' E' : Type) [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] (r : O.toSubgroup →* P') (k : IntermediateField K κ)
  [IsAlgClosure k κ] (j' : P' →* E') (π' : E' →* (κ ≃ₐ[k] κ)) (R : OpenSubgroup E) (m : R →* E') g (a b : Fin g → P'), NumberField k → FillsCusps 𝓘 r → IsGaloisExtensionByGroup j' π' → Continuous m → Function.Surjective m → (∀ q, j q ∈ R ↔ q ∈ O) →
    (∀ (u : O) (e : R), e.1 = j u → m e = j' (r u)) → (∀ e y, π' (m e) y = π e.1 y) → 2 ≤ g → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P') → ∃ p, SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j' π') → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ 𝓘 j π
def HyperbolicTypesAuxStatement : Prop := T1.K.ForallExtensionPreservingSubgroupUnion fun l _ _ _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π _ => SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ 𝓘 j π → ∀ Λ p, CorrespondenceCutsOutClasses Λ p (⋃₀ 𝓘) j π
def FilledLayerImplications : Prop := (T1.K.FilledLayersClosedSurfaces → CurveOfFilledLayers) ∧ (CurveOfFilledLayers → HyperbolicTypesAuxStatement → T1.K.SecondHyperbolicReductionStatement → (G.A0 → ClauseAtAllPrimes) ∧ (I.A1 → B1))
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.Q
