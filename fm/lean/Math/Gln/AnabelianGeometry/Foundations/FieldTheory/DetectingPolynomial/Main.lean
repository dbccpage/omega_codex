import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic
import Gln.AnabelianGeometry.Foundations.FieldTheory.DetectingPolynomial.OpenSubgroup
import Gln.AnabelianGeometry.Foundations.FieldTheory.DetectingPolynomial.Polynomial

open Polynomial IntermediateField

namespace PadicSections
namespace G

theorem detectingPolynomialExists_holds : PadicSections.G.DetectingPolynomialExists := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 m' b hmm' M hM hMo
  have hp0 : (p : D.Om) = 0 := datum_natCast_char_eq_zero (ka := ka) D hR
  haveI : CharP D.Om p := ringChar.of_eq (CharP.ringChar_of_prime_eq_zero Fact.out hp0)
  set Fb := levelRationalField D l e1 m' b
  haveI : Algebra.IsAlgebraic Fb (HE.RatFuncZModClosure p) :=
    Algebra.IsAlgebraic.tower_top (K := RatFunc (ZMod p)) _
  let M' : Subgroup Fb.fixingSubgroup := M
  have hMo' : IsOpen (M' : Set Fb.fixingSubgroup) := hMo
  set C' := M'.map (fixingSubgroupEquiv Fb).toMonoidHom
  have hC'o : IsOpen (C' : Set (HE.RatFuncZModClosure p ≃ₐ[Fb] HE.RatFuncZModClosure p)) := isOpen_map_fixingSubgroupEquiv Fb M' hMo'
  have hC'n : C'.Normal := Subgroup.Normal.map hM _ (fixingSubgroupEquiv Fb).surjective
  obtain ⟨β, hβs, hβC⟩ := exists_separable_stabilizer_eq C' hC'o
  obtain ⟨P₀, hP₀m, hP₀c, hP₀s, β', hβ'0, hβ'st, hroots⟩ := exists_detecting_polynomial D l e1 he1 m' b β hβs
  refine ⟨P₀, hP₀m, hP₀c, hP₀s, fun y hy => ?_⟩
  set σy := fixingSubgroupEquiv Fb ⟨y, hy⟩
  have hσy : ∀ a, σy a = y a := fun _ => rfl
  have hmem : (⟨y, hy⟩ : HE.LevelConstantsFixingSubgroup p l D e1 m' b) ∈ M ↔ σy ∈ C' := by
    rw [Subgroup.mem_map_equiv]
    simp only [σy, MulEquiv.symm_apply_apply]
    exact Iff.rfl
  rw [hmem]
  constructor
  · intro h α hα
    obtain ⟨τ, rfl⟩ := hroots α hα
    have h1 : τ⁻¹ * σy * τ ∈ C' := by
      have := hC'n.conj_mem σy h τ⁻¹
      simpa using this
    have h2 : (τ⁻¹ * σy * τ) β' = β' := (hβ'st _).2 ((hβC _).2 h1)
    rw [← hσy]
    have h3 : τ ((τ⁻¹ * σy * τ) β') = τ β' := by rw [h2]
    simpa [AlgEquiv.mul_apply] using h3
  · intro h
    apply (hβC σy).1
    apply (hβ'st σy).1
    rw [hσy]
    exact h β' hβ'0

end G
end PadicSections
