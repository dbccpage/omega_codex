import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.UniformizerFromSections
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Powers
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.Part04
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def DerivationLiftExists : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C, HasDerivationPBasis p Δ →
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω), DerOn L.toSubfield D → ∃ δ : C.F → C.F, IsDerivationLiftToFunctions C L D δ

theorem zero_mem_rationallySpannedDivisors {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (L : IntermediateField K Ω) : (0 : C.Dv) ∈ RationallySpannedDivisors C L := by
  intro N'
  rw [zero_add]
  rcases le_or_gt 0 N' with h | h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact ovr_lSp_nInf hC L m
  · have hb : B.LSp (C.nInf N') = ⊥ :=
      PadicSections.G.PrincipalDivisorDegreeZero₃.riemannRochSpace_eq_bot_of_deg_neg₄ hC.1 _ (by rw [PadicSections.G.Mv.PointDivisorDegreeEll.deg_nInf hU hC]; exact h)
    unfold Cv.IsSpannedOverSubfield
    rw [hb]
    simp

theorem lift_sub_mul_coordinateDerivation {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
    {L : IntermediateField K Ω} {D : Ω → Ω} (hdrL : ∀ f ∈ C.FunctionSubfieldOver L, Δ.dr f ∈ C.FunctionSubfieldOver L)
    {δ : C.F → C.F} (hδ : IsDerivationLiftToFunctions C L D δ) {η : C.F} (hη : η ∈ C.FunctionSubfieldOver L) :
    IsDerivationLiftToFunctions C L D (fun f => δ f - η * Δ.dr f) := by
  refine ⟨fun a ha b hb => ⟨?_, ?_, ?_⟩, fun a ha => ?_⟩
  · exact Subfield.sub_mem _ (hδ.1 a ha b hb).1 (Subfield.mul_mem _ hη (hdrL a ha))
  · show δ (a + b) - η * Δ.dr (a + b) = (δ a - η * Δ.dr a) + (δ b - η * Δ.dr b)
    rw [(hδ.1 a ha b hb).2.1, map_add]; ring
  · show δ (a * b) - η * Δ.dr (a * b) = a * (δ b - η * Δ.dr b) + b * (δ a - η * Δ.dr a)
    rw [(hδ.1 a ha b hb).2.2, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  · show δ (algebraMap Ω C.F a) - η * Δ.dr (algebraMap Ω C.F a) = _
    rw [hδ.2 a ha, Derivation.map_algebraMap, mul_zero, sub_zero]

end PadicSections.G.Mv
