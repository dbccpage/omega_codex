import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Statements.MarkedLines.PlaceReduction
import Gln.AnabelianGeometry.Foundations.Curves.Ramification.Index
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Cusps.InertiaLemmas
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.OrderInExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Constants

namespace PadicSections
namespace G
namespace MarkedLineValuations

open B HR AffineCurveCorrespondences PuncturedLineSections Sa Classical

noncomputable section

def BaseFieldInclusionAdjoin {K : Type} [Field K] (p : ℕ) (X : Cv K) : X.F →+* AdjoinOverConstants p X ∅ where
  toFun x := ⟨x.1, IntermediateField.subset_adjoin _ _ (Or.inr x.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem adjoinedField_sep {K : Type} [Field K] (p : ℕ) (X : Cv K)
    (E : IntermediateField (kF (K := K) p) (HE.Cl K))
    [Algebra (AdjoinOverConstants p X ∅) E] [IsScalarTower (AdjoinOverConstants p X ∅) E (HE.Cl K)]
    (hsep : ∀ x ∈ E, IsSeparable X.F x) : Algebra.IsSeparable (AdjoinOverConstants p X ∅) E := by
  refine ⟨fun x => ?_⟩
  letI : Algebra X.F (AdjoinOverConstants p X ∅) := (BaseFieldInclusionAdjoin p X).toAlgebra
  haveI : IsScalarTower X.F (AdjoinOverConstants p X ∅) (HE.Cl K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h2 : IsSeparable (AdjoinOverConstants p X ∅) ((x : E) : HE.Cl K) := (hsep x.1 x.2).tower_top (AdjoinOverConstants p X ∅)
  exact CompatibilityTheory.IsSeparable.of_algHom (IsScalarTower.toAlgHom (AdjoinOverConstants p X ∅) E (HE.Cl K)) h2

theorem isAlgebraic_adjoinOverConstants_closure {K : Type} [Field K] (p : ℕ) (X : Cv K) :
    Algebra.IsAlgebraic (AdjoinOverConstants p X ∅) (HE.Cl K) := by
  letI : Algebra K (AdjoinOverConstants p X ∅) := ((BaseFieldInclusionAdjoin p X).comp (algebraMap K X.F)).toAlgebra
  haveI : IsScalarTower K (AdjoinOverConstants p X ∅) (HE.Cl K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ⟨fun a => (Algebra.IsAlgebraic.isAlgebraic (R := K) a).tower_top (AdjoinOverConstants p X ∅)⟩

theorem adjoinedField_tame (hFund : FundamentalIdentityRamification) (hLift : WildInertiaLifting)
    {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {ka : Type} [Field ka] [Finite ka]
    [Algebra ka K] (hK : IsFunField ka K) (X : Cv K) (E : IntermediateField (kF (K := K) p) (HE.Cl K))
    [Algebra (AdjoinOverConstants p X ∅) E] [IsScalarTower (AdjoinOverConstants p X ∅) E (HE.Cl K)]
    [IsScalarTower (kF (K := K) p) (AdjoinOverConstants p X ∅) E] [FiniteDimensional (AdjoinOverConstants p X ∅) E]
    (hF0 : IsFunField (kF (K := K) p) (AdjoinOverConstants p X ∅)) (hTu : ∀ x ∈ E, IsTameUnramifiedAtGoodPlaces p X x)
    (W : HPlace (kF (K := K) p) E) (V : HPlace (kF (K := K) p) (AdjoinOverConstants p X ∅))
    (hWV : W.1.comap (algebraMap (AdjoinOverConstants p X ∅) E) = V.1) (t : AdjoinOverConstants p X ∅) (ht : IsUnif V t) :
    ¬ (p : ℤ) ∣ placeOrder₅ (kF (K := K) p) W (algebraMap (AdjoinOverConstants p X ∅) E t) ∧
    ((∀ w : ValuationSubring (HE.Cl K), w.comap (algebraMap E (HE.Cl K)) = W.1 → Gd X.F X.S w) →
      placeOrder₅ (kF (K := K) p) W (algebraMap (AdjoinOverConstants p X ∅) E t) = 1) := by
  have hp : p.Prime := Fact.out
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  haveI : CharP (kF (K := K) p) p :=
    (algebraMap (kF (K := K) p) (HE.Cl K)).charP (algebraMap (kF (K := K) p) (HE.Cl K)).injective p
  haveI : IsAlgClosed (kF (K := K) p) := CcHypTwoB.isAlgClosed_closureConstants (K := K) p
  haveI : Algebra.IsAlgebraic (AdjoinOverConstants p X ∅) (HE.Cl K) := isAlgebraic_adjoinOverConstants_closure p X
  haveI : Algebra.IsSeparable (AdjoinOverConstants p X ∅) E :=
    adjoinedField_sep p X E (fun x hx => (hTu x hx).1)
  letI : Algebra K (AdjoinOverConstants p X ∅) := ((BaseFieldInclusionAdjoin p X).comp (algebraMap K X.F)).toAlgebra
  haveI : IsScalarTower K (AdjoinOverConstants p X ∅) (HE.Cl K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨w, hw⟩ := exists_valuationSubring_comap_eq₆ (algebraMap E (HE.Cl K)) W.1
  obtain ⟨e, hRam, -, hone, htame⟩ := exists_ramificationIndex_over_functionField hFund hLift p hp (kF (K := K) p)
    (AdjoinOverConstants p X ∅) E (HE.Cl K) hF0 w W V hw hWV
  have hE : IsFunField (kF (K := K) p) E := (hFund _ _ _ hF0 inferInstance inferInstance).1
  obtain ⟨-, hUE, hDE, -, -, -, -⟩ := PadicSections.V.CBaseT_base (kF (K := K) p) E hE
  have hx0 : algebraMap (AdjoinOverConstants p X ∅) E t ≠ 0 := (map_ne_zero _).2 (PadicSections.V.ne_zero_of_isUnif₁₄ ht)
  have hod : placeOrder₅ (kF (K := K) p) W (algebraMap (AdjoinOverConstants p X ∅) E t) = e := by
    obtain ⟨t', ht'⟩ := hUE W
    rw [PlaceOrderUnderExtension.order_at_place_eq_ord hUE hDE hx0 W]
    have h1 := hRam.2 t t' ht ht'
    have h2 := PadicSections.V.valuation_eq_zpow_placeOrder₂ hUE hDE hx0 W ht'
    have h3 : W.1.valuation t' ^ (e : ℤ) = W.1.valuation t' ^ PadicSections.V.PlaceOrder₂ W (algebraMap (AdjoinOverConstants p X ∅) E t) := by
      rw [zpow_natCast, ← h1, h2]
    exact (zpow_right_injective₀ (PadicSections.V.isUnif_valuation_pos₃ ht') (ne_of_lt ht'.1) h3).symm
  have hwtop : w ≠ ⊤ := by
    intro h
    apply W.2.2
    rw [← hw, h]
    ext x
    simp
  have key : ∀ σ : HE.Cl K ≃ₐ[AdjoinOverConstants p X ∅] HE.Cl K, (∀ a, σ a ∈ w ↔ a ∈ w) →
      (∀ a ∈ w, w.valuation (σ a - a) < 1) →
      (Gd X.F X.S w ∨ ∀ z, ∃ n : ℕ, ((σ.restrictScalars K) ^ p ^ n) z = z) →
      ∀ x : E, σ (algebraMap E (HE.Cl K) x) = algebraMap E (HE.Cl K) x := by
    intro σ h1 h2 halt x
    have hgX : σ.restrictScalars K ∈ X.G := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      exact σ.commutes ⟨y, IntermediateField.subset_adjoin _ _ (Or.inr hy)⟩
    exact (hTu x.1 x.2).2 w ⟨σ.restrictScalars K, hgX⟩ hwtop ⟨h1, h2⟩ halt
  refine ⟨?_, ?_⟩
  · rw [hod, Int.natCast_dvd_natCast]
    apply htame
    intro σ h1 h2 h3
    apply key σ h1 h2 (Or.inr ?_)
    intro z
    haveI : FiniteDimensional K (IntermediateField.adjoin K {z}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
    have hU : ((IntermediateField.adjoin K {z}).fixingSubgroup : Set (HE.GK K)) ∈
        nhds (1 : HE.GK K) :=
      (IntermediateField.fixingSubgroup_isOpen _).mem_nhds (Subgroup.one_mem _)
    obtain ⟨n, hn⟩ := WildInertiaFrobenius.wildPro p hK w hwtop (σ.restrictScalars K) ⟨⟨h1, h2⟩, h3⟩ _ hU
    refine ⟨n, ?_⟩
    have hn' := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hn
    exact hn' z (IntermediateField.mem_adjoin_simple_self K z)
  · intro hgood
    rw [hod]
    exact_mod_cast hone (fun σ h1 h2 => key σ h1 h2 (Or.inl (hgood w hw)))

end

end MarkedLineValuations
end G
end PadicSections
