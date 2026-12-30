import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusElements.ConstantCount
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.FunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Continuity
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusElement
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldFinite.Main
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

theorem valuation_lt_one_iff_inv_not_mem {L : Type} [Field L] (A : ValuationSubring L) {y : L} (hy : y ≠ 0) :
    A.valuation y < 1 ↔ y⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < A.valuation y := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hy
  exact (one_lt_inv₀ h0).symm

theorem comap_valuation_lt_one_iff₄ {L L' : Type} [Field L] [Field L'] (ψ : L ≃+* L') (A : ValuationSubring L')
    (y : L) : (A.comap (ψ : L →+* L')).valuation y < 1 ↔ A.valuation (ψ y) < 1 := by
  by_cases hy : y = 0
  · simp [hy]
  have hy' : ψ y ≠ 0 := by simpa using hy
  rw [valuation_lt_one_iff_inv_not_mem _ hy, valuation_lt_one_iff_inv_not_mem _ hy']
  simp [ValuationSubring.mem_comap, map_inv₀]

theorem exists_place_over_and_frobenius_element (p : ℕ) [Fact p.Prime] {ka K : Type} [Field ka] [Finite ka] [Field K]
    [CharP K p] [Algebra ka K] (hK : B.IsFunField ka K) (X : Cv K)
    (hfd : FiniteDimensional K X.F) (v : ValuationSubring X.F) (hv : v ≠ ⊤) :
    Finite (IsLocalRing.ResidueField v) ∧ ∃ w : ValuationSubring (HE.Cl K),
      w.comap (algebraMap X.F (HE.Cl K)) = v ∧ ∃ g : X.G, (∀ b, g.1 b ∈ w ↔ b ∈ w) ∧
        ∀ b ∈ w, w.valuation (g.1 b - b ^ Nat.card (IsLocalRing.ResidueField v)) < 1 := by
  haveI : CharP ka p := (algebraMap ka K).charP (algebraMap ka K).injective p
  obtain ⟨F, _, _, _, _, hF⟩ := finiteExtensionIsFunctionField_holds p ka K hK X.F hfd
  letI : Fintype F := Fintype.ofFinite F
  let V : B.HPlace F X.F := ⟨v, fun c => mem_valuationSubring_of_pow_eq_self v _ (Fintype.card F) Fintype.one_lt_card
    (by rw [← map_pow, FiniteField.pow_card]), hv⟩
  haveI : FiniteDimensional F (V.ring ⧸ (V.max).comap V.ring.subtype) := placeResidueFieldFinite_holds F X.F hF V
  letI := PlaceResidueAlgebra V
  have e := PlaceQuotientEquivResidue V
  haveI : Finite (V.ring ⧸ (V.max).comap V.ring.subtype) := Module.finite_of_finite F
  have hRf : Finite (IsLocalRing.ResidueField v) := Finite.of_equiv _ e.toEquiv
  obtain ⟨w', -, hb, g', hFr⟩ := frobenius_element_exists p (Fact.out) F X.F hF v hv
  subst hb
  obtain ⟨φ, hφ, Φ, -, -, hΦ⟩ := galois_group_transport K X.F X.F (RingEquiv.refl _)
  have hφs : ∀ x : X.F, φ.symm (x : HE.Cl K) = algebraMap X.F (HE.Cl X.F) x := fun x => by
    rw [φ.symm_apply_eq, hφ]; rfl
  have hΦs : ∀ b : HE.Cl K, φ.symm ((Φ g' : HE.GK K) b) = g' (φ.symm b) := fun b => by
    rw [φ.symm_apply_eq, hΦ, φ.apply_symm_apply]
  refine ⟨hRf, w'.comap (φ.symm : HE.Cl K →+* HE.Cl X.F), ?_, Φ g', ?_, ?_⟩
  · ext x
    rw [HE.below, ValuationSubring.mem_comap, ValuationSubring.mem_comap,
      ValuationSubring.mem_comap, ← hφs]
    rfl
  · intro b
    simp only [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom]
    rw [hΦs]
    exact hFr.1 _
  · intro b hb'
    rw [comap_valuation_lt_one_iff₄, map_sub, map_pow, hΦs]
    exact hFr.2 _ hb'

end AffineCurveCorrespondences
end G
end PadicSections
