import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.Statements
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Constants

noncomputable section

namespace PadicSections
namespace G

open B GeometricTowerFields

def StableFieldGaloisConstruction : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (H : Subgroup (HE.GK K)), H.Normal → IsOpen (H : Set (HE.GK K)) →
  ∃ (L' : IntermediateField K (HE.Cl K)) (s : Finset (HE.Cl K)), L' = IntermediateField.adjoin K (((LL p K : IntermediateField K (HE.Cl K)) : Set (HE.Cl K)) ∪ (s : Set (HE.Cl K))) ∧
    (∀ (σ : HE.GK K) (x : L'), σ (x : HE.Cl K) ∈ L') ∧
    (∀ σ ∈ H, σ ∈ HE.barPart p ⊤ → ∀ x : L', σ (x : HE.Cl K) = x) ∧
    (∀ σ ∈ HE.barPart p ⊤, (∀ x : L', σ (x : HE.Cl K) = x) → σ ∈ H)

def AdjoinIsFunctionField : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (s : Finset (HE.Cl K)) (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L'],
    (∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c) → L' = IntermediateField.adjoin K (((LL p K : IntermediateField K (HE.Cl K)) : Set (HE.Cl K)) ∪ (s : Set (HE.Cl K))) →
    IsFunField (kk p K) L'

def PlacesOverFiniteNonempty : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (f : Finset (B.HPlace ka K)), 3 ≤ f.card →
  ∀ (s : Finset (HE.Cl K)) (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L'],
    (∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c) → L' = IntermediateField.adjoin K (((LL p K : IntermediateField K (HE.Cl K)) : Set (HE.Cl K)) ∪ (s : Set (HE.Cl K))) →
    IsFunField (kk p K) L' →
    twHypS (PlacesOverFinsetOfPlaces (p := p) f L') ∧ (PlacesOverFinsetOfPlaces (p := p) f L').Nonempty

theorem existsStableFunctionField_of (hG : StableFieldGaloisConstruction) (hF : AdjoinIsFunctionField) (hH : PlacesOverFiniteNonempty) : ExistsStableFunctionField := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK f hf H hN hO
  obtain ⟨L', s, hL', hst, hfx1, hfx2⟩ := hG p hp ka K hK H hN hO
  have hmem : ∀ x : kk p K, (x : HE.Cl K) ∈ L' := by
    intro x
    rw [hL']
    apply IntermediateField.subset_adjoin
    left
    exact IntermediateField.subset_adjoin K _ x.2
  letI iL : Algebra (kk p K) L' :=
    (RingHom.codRestrict (kk p K).subtype L' hmem).toAlgebra
  have hc : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c := fun _ => rfl
  have hFun := hF p hp ka K hK s L' hc hL'
  obtain ⟨hHyp, hNe⟩ := hH p hp ka K hK f hf s L' hc hL' hFun
  have hk := GeometricTowerConstants.constantsClosure_eq p ka K hp
  have hl : l.Prime := Fact.out
  refine ⟨L', iL, hc, ?_, ?_, hFun, inferInstance, Algebra.IsAlgebraic.tower_top (K := K) L', ?_,
    hHyp, hNe, hst, hfx1, hfx2⟩
  · rw [hk]; exact isAlgClosed_closureConstantSubfield ka K
  · rw [hk]; exact closureConstantSubfield_isAlgebraicOverFiniteField ka K
  · intro h
    have hcA : CharP (AlgebraicClosure K) p :=
      charP_of_injective_algebraMap (algebraMap ka (AlgebraicClosure K)).injective p
    have h1 : (l : AlgebraicClosure K) = 0 := by
      rw [← map_natCast (kk p K).subtype l, h, map_zero]
    have h2 := (CharP.cast_eq_zero_iff (AlgebraicClosure K) p l).1 h1
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h2).symm

end G
end PadicSections
