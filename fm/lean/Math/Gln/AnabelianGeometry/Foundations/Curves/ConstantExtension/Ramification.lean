import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FunctionField02

namespace PadicSections
namespace G
namespace MarkedLineValuations

open B HR AffineCurveCorrespondences PuncturedLineSections Sa Classical

noncomputable section

theorem functionField_ram {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (X : Cv K)
    (hF0 : IsFunField (kF (K := K) p) (AdjoinOverConstants p X ∅)) (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤)
    (s : HE.Cl K) (hs : IsSeparable X.F s) (hs0 : s ≠ 0)
    (hfix : ∀ σ : HE.Cl K ≃ₐ[AdjoinOverConstants p X ∅] HE.Cl K, (∀ a, σ a ∈ w ↔ a ∈ w) →
      (∀ a ∈ w, w.valuation (σ a - a) < 1) → σ s = s) :
    ∃ t0 : HE.Cl K, t0 ∈ AdjoinOverConstants p X ∅ ∧ t0 ≠ 0 ∧ ∃ m : ℤ, w.valuation s = w.valuation t0 ^ m := by
  have hp : p.Prime := Fact.out
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  haveI : CharP (kF (K := K) p) p :=
    (algebraMap (kF (K := K) p) (HE.Cl K)).charP (algebraMap (kF (K := K) p) (HE.Cl K)).injective p
  haveI : IsAlgClosed (kF (K := K) p) := CcHypTwoB.isAlgClosed_closureConstants (K := K) p
  haveI : Algebra.IsAlgebraic (AdjoinOverConstants p X ∅) (HE.Cl K) := isAlgebraic_adjoinOverConstants_closure p X
  letI : Algebra X.F (AdjoinOverConstants p X ∅) := (BaseFieldInclusionAdjoin p X).toAlgebra
  haveI : IsScalarTower X.F (AdjoinOverConstants p X ∅) (HE.Cl K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hsF : IsSeparable (AdjoinOverConstants p X ∅) s := hs.tower_top (AdjoinOverConstants p X ∅)
  haveI : FiniteDimensional (AdjoinOverConstants p X ∅) (IntermediateField.adjoin (AdjoinOverConstants p X ∅) ({s} : Set (HE.Cl K))) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral s)
  haveI : Algebra.IsSeparable (AdjoinOverConstants p X ∅) (IntermediateField.adjoin (AdjoinOverConstants p X ∅) ({s} : Set (HE.Cl K))) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable _ _).2 hsF
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin (AdjoinOverConstants p X ∅) ({s} : Set (HE.Cl K))) (HE.Cl K) :=
    ⟨fun a => (Algebra.IsAlgebraic.isAlgebraic (R := AdjoinOverConstants p X ∅) a).tower_top _⟩
  let W : HPlace (kF (K := K) p) (IntermediateField.adjoin (AdjoinOverConstants p X ∅) ({s} : Set (HE.Cl K))) :=
    ⟨w.comap (algebraMap _ (HE.Cl K)), fun c => constant_mem_valuationSubring p w c,
      UltralimitFunctionField.valuationSubring_comap_ne_top_of_isAlgebraic₅ w hw⟩
  let V : HPlace (kF (K := K) p) (AdjoinOverConstants p X ∅) :=
    ⟨w.comap (algebraMap _ (HE.Cl K)), fun c => constant_mem_valuationSubring p w c,
      UltralimitFunctionField.valuationSubring_comap_ne_top_of_isAlgebraic₅ w hw⟩
  have hWV : W.1.comap (algebraMap (AdjoinOverConstants p X ∅) _) = V.1 := by
    show (w.comap _).comap _ = w.comap _
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  obtain ⟨e, hRam, -, hone, -⟩ := exists_ramificationIndex_over_functionField fundamentalIdentityRamification_holds wildInertiaLifting_holds p hp
    (kF (K := K) p) (AdjoinOverConstants p X ∅) _ (HE.Cl K) hF0 w W V rfl hWV
  have he1 : e = 1 := hone (fun σ h1 h2 x => apply_algebraMap_eq_on_adjoin_simple p X s σ (hfix σ h1 h2) x)
  have hF' : IsFunField (kF (K := K) p) (IntermediateField.adjoin (AdjoinOverConstants p X ∅) ({s} : Set (HE.Cl K))) :=
    (fundamentalIdentityRamification_holds _ _ _ hF0 inferInstance inferInstance).1
  obtain ⟨-, hUE, hDE, -, -, -, -⟩ := PadicSections.V.CBaseT_base (kF (K := K) p) _ hF'
  obtain ⟨-, hU0, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base (kF (K := K) p) (AdjoinOverConstants p X ∅) hF0
  obtain ⟨t0, ht0⟩ := hU0 V
  obtain ⟨t', ht'⟩ := hUE W
  have h1 := hRam.2 t0 t' ht0 ht'
  rw [he1, pow_one] at h1
  let s' : IntermediateField.adjoin (AdjoinOverConstants p X ∅) ({s} : Set (HE.Cl K)) :=
    ⟨s, IntermediateField.mem_adjoin_simple_self _ s⟩
  have hs'0 : s' ≠ 0 := fun h => hs0 (congrArg Subtype.val h)
  have h2 := PadicSections.V.valuation_eq_zpow_placeOrder₂ hUE hDE hs'0 W ht'
  rw [← h1, ← map_zpow₀] at h2
  have h3 := valuation_map_eq_of_comap_valuation_eq (algebraMap _ (HE.Cl K)) w h2
  rw [map_zpow₀, ← IsScalarTower.algebraMap_apply, map_zpow₀] at h3
  exact ⟨t0, t0.2, fun h => PadicSections.V.ne_zero_of_isUnif₁₄ ht0 (Subtype.ext h), _, h3⟩
