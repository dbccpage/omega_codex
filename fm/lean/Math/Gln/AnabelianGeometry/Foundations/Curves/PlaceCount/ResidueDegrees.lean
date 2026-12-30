import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaceCount.FrobeniusFixedPlaces
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.TransportStatements

noncomputable section

namespace PadicSections
namespace G
namespace PlaceDegreeResidueField

open B HR GeometricTowerFields

variable {p : ℕ} {K : Type} [Field K]

theorem dvd_deg (hp : p.Prime) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (s : ValuationSubring K) (d r : ℕ) (hd : Nat.card (IsLocalRing.ResidueField s) = p ^ d)
    (hr : Nat.card ka = p ^ r) : r ∣ d := by
  letI := Fintype.ofFinite ka
  have hq2 : 2 ≤ Nat.card ka := Finite.one_lt_card
  have hmem : ∀ c : ka, algebraMap ka K c ∈ s := fun c =>
    PlaceBelowFiniteField.mem_of_pow_eq_self s _ (Nat.card ka) hq2 (by
      rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card])
  let φ : ka →+* IsLocalRing.ResidueField s :=
    (IsLocalRing.residue s).comp ((algebraMap ka K).codRestrict s hmem)
  letI := φ.toAlgebra
  have hfin : Finite (IsLocalRing.ResidueField s) :=
    Nat.finite_of_card_ne_zero (by rw [hd]; exact pow_ne_zero _ hp.ne_zero)
  letI := Fintype.ofFinite (IsLocalRing.ResidueField s)
  have hc := Module.card_eq_pow_finrank (K := ka) (V := IsLocalRing.ResidueField s)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hd, hr, ← pow_mul] at hc
  exact ⟨_, Nat.pow_right_injective hp.two_le hc⟩

theorem resCard (hp : p.Prime) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (hK : IsFunField ka K) (V : HPlace ka K) :
    Nat.card (IsLocalRing.ResidueField V.1) = Nat.card ka ^ V.deg := by
  have hd : 0 < V.deg := FunctionFieldLFunctionRoots.place_deg_pos_of_isFunField hp hK V
  have : Module.Finite ka (V.ring ⧸ (V.max).comap V.ring.subtype) :=
    Module.finite_of_finrank_pos (by unfold HPlace.deg at hd; omega)
  let _ := PlaceResidueAlgebra V
  rw [← Nat.card_congr (PlaceQuotientEquivResidue V).toEquiv]
  exact Module.natCard_eq_pow_finrank


section Phi

variable (hp : p.Prime) (ka : Type) [Field ka] [Finite ka] [CharP ka p]

def phi (x : HPlace (kk p K) (LL p K)) : ValuationSubring (ConstantFieldCompositum₃ ka K) :=
  x.1.comap (IntermediateField.equivOfEq (GeometricTowerConstants.constantExtension_eq p ka K hp)).symm.toAlgHom.toRingHom

theorem phi_inj : Function.Injective (phi (K := K) hp ka) := by
  intro x y h
  apply Subtype.ext
  ext a
  have h1 : IntermediateField.equivOfEq (GeometricTowerConstants.constantExtension_eq p ka K hp) a ∈ phi hp ka x ↔
      IntermediateField.equivOfEq (GeometricTowerConstants.constantExtension_eq p ka K hp) a ∈ phi hp ka y := by rw [h]
  simpa [phi, ValuationSubring.mem_comap] using h1

theorem phi_ne_top (x : HPlace (kk p K) (LL p K)) : phi hp ka x ≠ ⊤ := by
  intro h
  apply x.2.2
  rw [eq_top_iff]
  intro a _
  have h1 : IntermediateField.equivOfEq (GeometricTowerConstants.constantExtension_eq p ka K hp) a ∈ phi hp ka x := by
    rw [h]; exact ValuationSubring.mem_top _
  simpa [phi, ValuationSubring.mem_comap] using h1

theorem phi_below (x : HPlace (kk p K) (LL p K)) (u : ValuationSubring (HE.Cl K))
    (h : CrossedMapsToPoints.placeBelowCompositum₂ ka u = phi hp ka x) : HE.below u = piK p K x := by
  ext a
  have h1 : algebraMap K (ConstantFieldCompositum₃ ka K) a ∈ CrossedMapsToPoints.placeBelowCompositum₂ ka u ↔ algebraMap K (ConstantFieldCompositum₃ ka K) a ∈ phi hp ka x := by
    rw [h]
  have h2 : (IntermediateField.equivOfEq (GeometricTowerConstants.constantExtension_eq p ka K hp)).symm (algebraMap K (ConstantFieldCompositum₃ ka K) a) =
      algebraMap K (LL p K) a := AlgEquiv.commutes _ a
  have h3 : algebraMap (ConstantFieldCompositum₃ ka K) (HE.Cl K) (algebraMap K (ConstantFieldCompositum₃ ka K) a) = algebraMap K (HE.Cl K) a :=
    (IsScalarTower.algebraMap_apply K (ConstantFieldCompositum₃ ka K) (HE.Cl K) a).symm
  simp only [CrossedMapsToPoints.placeBelowCompositum₂, phi, ValuationSubring.mem_comap] at h1
  simp only [HE.below, piK, ValuationSubring.mem_comap]
  rw [← h3, ← h2]
  exact h1

end Phi

end PlaceDegreeResidueField
end G
end PadicSections
