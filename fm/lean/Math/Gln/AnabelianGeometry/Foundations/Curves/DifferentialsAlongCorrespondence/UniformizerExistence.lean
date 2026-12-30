import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.UniformizerDerivative
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace TrivialSpecialization₃

def triv (Ω : Type) [Field Ω] : Sp Ω where
  w := ⊤
  ρ := (⊤ : ValuationSubring Ω).subtype
  loc := ⟨fun x hx => by
    have hx0 : (x : Ω) ≠ 0 := hx.ne_zero
    let y : (⊤ : ValuationSubring Ω) := ⟨(x : Ω)⁻¹, ValuationSubring.mem_top _⟩
    have h1 : x * y = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
    have h2 : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
    exact ⟨⟨x, y, h1, h2⟩, rfl⟩⟩

theorem triv_to {Ω : Type} [Field Ω] (c : Ω) : (triv Ω).SpecializesTo₂ c c :=
  ⟨ValuationSubring.mem_top _, rfl⟩

theorem mem_of_alg {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
    (hL : IsAlgClosed L) {a : Ω} (ha : IsAlgebraic L a) : a ∈ L := by
  have hi : IsIntegral L a := ha.isIntegral
  have hdeg : (minpoly L a).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one L a hdeg
  rw [← hc]
  exact c.2

end TrivialSpecialization₃

theorem existsRationalUniformizer_holds : ExistsRationalUniformizerUpToConstant := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC V
  have hcl := UniformizerDerivationRegular.cl_k0 hU
  by_cases hG : C.IsGenericPointOver (k0 K k Ω) V
  · obtain ⟨⟨t, ht, htu⟩, -⟩ := hC.2.2.2.2.2.2.2.1
    have htk : t ∈ C.FunctionSubfieldOver (k0 K k Ω) := FormValueLinearity.functionsOver_mono₅ bot_le ht
    obtain ⟨s, hs, hrp⟩ := (placeDivisorEleventhStatement_of jR_holds p K k Ω hp hU C hC (k0 K k Ω) V le_rfl hG).1
      (TrivialSpecialization₃.triv Ω) C.inf (fun c _ => TrivialSpecialization₃.triv_to c)
    have hsO : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hs c hc c (TrivialSpecialization₃.triv_to c)
    obtain ⟨u, rd, rp, hRj⟩ := jR_holds p K k Ω hp hU C hC s hsO
    have hV := hrp u rd rp hRj
    have hv0 : C.vl C.inf t = 0 := PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃ C C.inf t 0 (by simpa using htu.1)
    have hmem : t ∈ (rp V).1 := by
      rw [hV]; exact (C.inf.1.valuation_le_one_iff t).mp (le_of_lt htu.1)
    have hu : B.IsUnif (rp V) (t - algebraMap Ω C.F (C.vl (rp V) t)) := by
      rw [hV, hv0, map_zero, sub_zero]; exact htu
    exact ⟨t, htk, _, ((placeDivisorNinthStatement_holds p K k Ω hp hU C hC s u rd rp hsO hRj V t htk hmem hu).1).1⟩
  · have hpt : C.IsRationalPointOver (k0 K k Ω) V := by
      rw [placeDivisorSecondStatement_holds p K k Ω hp hU C hC (k0 K k Ω) V]
      intro f hf hfV
      have hfk : f ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl hf)
      have hval : C.vl V f ∈ C.ptF (k0 K k Ω) V :=
        IntermediateField.subset_adjoin _ _ (Or.inr ⟨f, hfk, hfV, rfl⟩)
      exact TrivialSpecialization₃.mem_of_alg _ hcl.1
        ((((genericValuesStatement_holds p K k Ω hp hU C hC (k0 K k Ω)).2 V).2.2.1 hG) _ hval)
    obtain ⟨t, ht, htu⟩ := hpt.1
    exact ⟨t, ht, 0, by rw [map_zero, sub_zero]; exact htu⟩

end PadicSections.G.Mv
