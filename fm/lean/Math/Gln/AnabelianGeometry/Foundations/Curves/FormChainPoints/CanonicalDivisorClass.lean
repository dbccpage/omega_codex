import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.PDivisionStatements
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.PrincipalDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.CanonicalDivisorPoints

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.FamilyStatements PadicSections.G.PDivisionStatements

def CanonicalClassDivisionExists : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    2 ≤ C.g → ∃ c₁ : C.Dv, c₁.deg = (C.g : ℤ) ∧ IsFractionalCanonicalDivisor C c₁ ∧ C.fl (c₁ - C.nInf (C.g : ℤ)) ≤ k0 k k Ω

def CPt : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    ∀ X ∈ B.DegreeZeroDivisors Ω C.F, C.fl X ≤ k0 k k Ω → ∃ y ∈ B.Prin Ω C.F, ∀ V ∈ (X + y).support, C.IsRationalPointOver (k0 k k Ω) V

theorem deg_nInf {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (N : ℤ) : (C.nInf N).deg = N := by
  have e : (C.nInf N).deg = B.degHom Ω C.F (N • Finsupp.single C.inf 1) := rfl
  rw [e, map_zsmul]
  show N • B.HDiv.deg (Finsupp.single C.inf (1 : ℤ)) = N
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp), (PadicSections.V.CBaseT_base Ω C.F hF).2.2.2.2.2.1 C.inf]
  simp

theorem halfCanonicalMultipleDivisorExists_of (hCD : CanonicalClassDivisionExists) (hCP : CPt) (hPv : PlaceDivisorSecondStatement) : HalfCanonicalMultipleDivisorExists := by
  intro p k Ω _ _ _ hp hU C hC hg
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨c₁, hdeg, ⟨Δ, hcan⟩, hfl⟩ := hCD p k Ω hp hU C hC hg
  have hX : c₁ - C.nInf (C.g : ℤ) ∈ B.DegreeZeroDivisors Ω C.F := by
    show B.degHom Ω C.F (c₁ - C.nInf (C.g : ℤ)) = 0
    rw [map_sub]
    show c₁.deg - (C.nInf (C.g : ℤ)).deg = 0
    rw [hdeg, deg_nInf C hC.1, sub_self]
  obtain ⟨y, hy, hpt⟩ := hCP p k Ω hp hU C hC _ hX hfl
  have hinf : C.IsRationalPointOver (k0 k k Ω) C.inf := by
    have h1 := (hPv p k k Ω hp hU C hC ⊥ C.inf).1 hC.2.2.2.2.2.2.2.1
    exact (hPv p k k Ω hp hU C hC _ C.inf).2 fun f hf hfV => (bot_le : (⊥ : IntermediateField k Ω) ≤ k0 k k Ω) (h1 f hf hfV)
  have hy0 : y.deg = 0 := by
    obtain ⟨f, hf, hD⟩ := hy
    exact PadicSections.G.ThetaVarieties.LeadingCoefficientPrincipal.deg_eq_zero_of_isDivOf₇ hU.2.2.1 hC hf hD
  refine ⟨c₁ - C.nInf (C.g : ℤ) + y + C.nInf (C.g : ℤ), fun V hV => ?_, ?_, ⟨Δ, ?_⟩⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hV) with h | h
    · exact hpt V h
    · have : V ∈ (Finsupp.single C.inf (1 : ℤ)).support := Finsupp.support_smul h
      rw [Finsupp.mem_support_single] at this
      rw [this.1]; exact hinf
  · have e : (c₁ - C.nInf (C.g : ℤ) + y + C.nInf (C.g : ℤ)).deg = c₁.deg + y.deg := by
      show B.degHom Ω C.F _ = B.degHom Ω C.F c₁ + B.degHom Ω C.F y
      rw [show c₁ - C.nInf (C.g : ℤ) + y + C.nInf (C.g : ℤ) = c₁ + y by abel, map_add]
    rw [e, hdeg, hy0, add_zero]
  · rw [show c₁ - C.nInf (C.g : ℤ) + y + C.nInf (C.g : ℤ) = c₁ + y by abel, smul_add,
      show (2 * (C.g : ℤ) - 2) • c₁ + (2 * (C.g : ℤ) - 2) • y - (C.g : ℤ) • Δ.K₀ =
        ((2 * (C.g : ℤ) - 2) • c₁ - (C.g : ℤ) • Δ.K₀) + (2 * (C.g : ℤ) - 2) • y by abel]
    exact add_mem hcan (AddSubgroup.zsmul_mem _ hy _)

end PadicSections.G.CanonicalDivisorPoints
