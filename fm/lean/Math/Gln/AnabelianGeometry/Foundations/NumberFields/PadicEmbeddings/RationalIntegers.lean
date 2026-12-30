import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.FrobeniusExists
import Gln.AnabelianGeometry.Foundations.NumberFields.ClosureTransport.Main
noncomputable section
open Classical
namespace PadicSections.G.RationalIntegers
open PadicSections.G

theorem gal : IsGalois ℚ (HE.Cl ℚ) := by
  have : IsAlgClosure ℚ (HE.Cl ℚ) := ⟨inferInstance, PadicSections.G.RationalClosureTransport.hA⟩
  exact IsAlgClosure.isGalois ℚ (HE.Cl ℚ)

theorem fixedField_top_rat_eq_bot : RealQuadraticModularity.Fx (⊤ : Subgroup (HE.GK ℚ)) = ⊥ := by
  have := gal
  exact InfiniteGalois.fixedField_bot

instance nf_top : NumberField (RealQuadraticModularity.Fx (⊤ : Subgroup (HE.GK ℚ))) := by
  have h : FiniteDimensional ℚ (RealQuadraticModularity.Fx (⊤ : Subgroup (HE.GK ℚ))) :=
    fixedField_top_rat_eq_bot ▸ (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ (HE.Cl ℚ)))
  exact ⟨⟩

theorem int_of (x : NumberField.RingOfIntegers (RealQuadraticModularity.Fx (⊤ : Subgroup (HE.GK ℚ)))) :
    ∃ n : ℤ, (((x : RealQuadraticModularity.Fx ⊤) : HE.Cl ℚ)) = (n : HE.Cl ℚ) := by
  have hx : ((x : RealQuadraticModularity.Fx ⊤) : HE.Cl ℚ) ∈ (⊥ : IntermediateField ℚ (HE.Cl ℚ)) := by
    rw [← fixedField_top_rat_eq_bot]; exact (x : RealQuadraticModularity.Fx ⊤).2
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hx
  have hi : IsIntegral ℤ ((x : RealQuadraticModularity.Fx ⊤) : HE.Cl ℚ) :=
    (x.2.map (IsScalarTower.toAlgHom ℤ (RealQuadraticModularity.Fx ⊤) (HE.Cl ℚ)))
  rw [← hq] at hi
  have hq' : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ (HE.Cl ℚ)) (algebraMap ℚ (HE.Cl ℚ)).injective).mp hi
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq'
  refine ⟨n, ?_⟩
  rw [← hq, ← hn]; simp
end PadicSections.G.RationalIntegers
