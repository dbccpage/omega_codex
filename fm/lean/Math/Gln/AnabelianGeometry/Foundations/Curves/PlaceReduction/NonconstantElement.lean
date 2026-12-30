import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.LinearExtension
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.ValueOfUnit
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem specialization_eq_zero_iff_valuation_lt_one {Ω : Type} [Field Ω] (s : Sp Ω) (a : s.w) :
    s.ρ a = 0 ↔ s.w.valuation (a : Ω) < 1 := by
  rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h hu
    have := hu.map s.ρ
    rw [h] at this
    exact not_isUnit_zero this
  · intro h
    by_contra hne
    haveI := s.loc
    exact h (isUnit_of_map_unit s.ρ a ((isUnit_iff_ne_zero).2 hne))

def ConstantExtensionLinearDisjoint₂ : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
    letI : Algebra (k0 K k Ω) C.F :=
      ((algebraMap Ω C.F).comp (algebraMap (k0 K k Ω) Ω)).toAlgebra
    ∀ (ι : Type) (b : ι → C.F), (∀ i, b i ∈ C.FunctionSubfieldOver (k0 K k Ω)) →
      LinearIndependent (k0 K k Ω) b → LinearIndependent Ω b

theorem exists_nonconstant_of_FL_top {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (htop : C.FunctionSubfieldOver ⊤ = ⊤) :
    ∃ t ∈ C.F₀, t ∉ Set.range (algebraMap Ω C.F) := by
  by_contra hall
  push_neg at hall
  obtain ⟨-, ⟨z, hz, -⟩, -⟩ := hF
  have hle : C.FunctionSubfieldOver ⊤ ≤ (algebraMap Ω C.F).fieldRange := by
    unfold Cv.FunctionSubfieldOver
    rw [Subfield.closure_le]
    rintro y (hy | ⟨a, -, rfl⟩)
    · obtain ⟨a, rfl⟩ := hall y hy; exact ⟨a, rfl⟩
    · exact ⟨a, rfl⟩
  rw [htop] at hle
  obtain ⟨a, ha⟩ := hle (Subfield.mem_top z)
  exact hz (by rw [← ha]; exact isAlgebraic_algebraMap a)

end PadicSections.G.ThetaVarieties
