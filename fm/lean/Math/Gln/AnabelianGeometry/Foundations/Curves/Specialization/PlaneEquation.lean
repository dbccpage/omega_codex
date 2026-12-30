import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.SeparatingElement

noncomputable section

namespace PadicSections
namespace G
namespace PlaneEquationGenerators

open Polynomial B

variable {ka L : Type} [Field ka] [Field L] [Algebra ka L]

theorem findim (hL : IsFunField ka L) (t : L)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ka ({t} : Set L)) L) :
    FiniteDimensional (IntermediateField.adjoin ka ({t} : Set L)) L := by
  obtain ⟨S, hS⟩ := hL.1
  set K0 := IntermediateField.adjoin ka ({t} : Set L)
  have h1 : IntermediateField.adjoin K0 (S : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ (⊤ : IntermediateField ka L) := trivial
    rw [← hS] at hx
    have : IntermediateField.adjoin ka (S : Set L) ≤
        (IntermediateField.adjoin K0 (S : Set L)).restrictScalars ka :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin K0 _)
    exact this hx
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 (S : Set L)) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (halg.isAlgebraic x).isIntegral)
  rw [h1] at this
  exact (IntermediateField.topEquiv (F := K0) (E := L)).toLinearEquiv.finiteDimensional

end PlaneEquationGenerators
end G
end PadicSections

namespace PadicSections
namespace G
namespace PlaneEquationGenerators

open Polynomial B

variable {ka L : Type} [Field ka] [Field L] [Algebra ka L]

theorem gen (hka : IsAlgClosed ka) (hL : IsFunField ka L) :
    ∃ (t y : L) (G : Polynomial (Polynomial ka)), Transcendental ka t ∧
      IntermediateField.adjoin ka ({t, y} : Set L) = ⊤ ∧ G ≠ 0 ∧ 1 ≤ G.natDegree ∧
      ∀ (M : Type) [Field M] (θ : Polynomial ka →+* M), (∀ q, q ≠ 0 → θ q ≠ 0) → ∀ Y : M,
        (G.map θ).eval Y = 0 →
          ∃ j : L →+* M, j t = θ X ∧ j y = Y ∧ ∀ c, j (algebraMap ka L c) = θ (C c) := by
  obtain ⟨t, ht, hsep⟩ := UltralimitFunctionField.exists_separating_transcendental₄ hka hL
  set K0 := IntermediateField.adjoin ka ({t} : Set L) with hK0
  haveI := hsep
  haveI : FiniteDimensional K0 L := findim hL t (Algebra.IsSeparable.isAlgebraic K0 L)
  obtain ⟨y, hy⟩ := Field.exists_primitive_element K0 L
  have hint : IsIntegral K0 y := Algebra.IsIntegral.isIntegral y
  let e0 : RatFunc ka ≃ₐ[ka] K0 := RatFunc.algEquivOfTranscendental t ht
  let mp : Polynomial (RatFunc ka) := (minpoly K0 y).map e0.symm.toRingEquiv.toRingHom
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors (Polynomial ka)) mp
  set G := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ka)) mp with hGdef
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hbM
  have hinj : Function.Injective (algebraMap (Polynomial ka) (RatFunc ka)) :=
    IsFractionRing.injective (Polynomial ka) (RatFunc ka)
  have hmp : mp.natDegree = (minpoly K0 y).natDegree := natDegree_map _
  have hGdeg : G.natDegree = mp.natDegree := by
    have h1 := congrArg Polynomial.natDegree hb
    rw [natDegree_map_eq_of_injective hinj, Algebra.smul_def, Polynomial.algebraMap_apply,
      natDegree_C_mul (fun h => hb0 (hinj (by rw [h, map_zero])))] at h1
    exact h1
  have hdeg1 : 1 ≤ G.natDegree := by
    rw [hGdeg, hmp]; exact minpoly.natDegree_pos hint
  refine ⟨t, y, G, ht, ?_, fun h => by rw [h, natDegree_zero] at hdeg1; omega, hdeg1, ?_⟩
  · have h1 := IntermediateField.adjoin_adjoin_left ka ({t} : Set L) ({y} : Set L)
    rw [hy, IntermediateField.restrictScalars_top] at h1
    rw [Set.insert_eq, ← h1]
  · intro M _ θ hθ Y hY
    have hθ' : nonZeroDivisors (Polynomial ka) ≤ (nonZeroDivisors M).comap θ := fun q hq =>
      mem_nonZeroDivisors_of_ne_zero (hθ q (nonZeroDivisors.ne_zero hq))
    let θ' : RatFunc ka →+* M := RatFunc.liftRingHom θ hθ'
    have hθ'a : ∀ q, θ' (algebraMap (Polynomial ka) (RatFunc ka) q) = θ q := fun q => by
      have h := RatFunc.liftRingHom_apply_div θ hθ' q 1
      rw [map_one, div_one, map_one, div_one] at h
      exact h
    have hcomp : θ'.comp (algebraMap (Polynomial ka) (RatFunc ka)) = θ := RingHom.ext hθ'a
    let θ0 : K0 →+* M := θ'.comp e0.symm.toRingEquiv.toRingHom
    letI : Algebra K0 M := θ0.toAlgebra
    have e1 : G.map θ = C (θ b) * mp.map θ' := by
      rw [← hcomp, ← Polynomial.map_map, hb, Algebra.smul_def, Polynomial.algebraMap_apply,
        Polynomial.map_mul, Polynomial.map_C, RingHom.comp_apply]
    have hroot : aeval Y (minpoly K0 y) = 0 := by
      rw [e1, eval_mul, eval_C] at hY
      have h2 : (mp.map θ').eval Y = 0 := (mul_eq_zero.1 hY).resolve_left (hθ _ hb0)
      rw [Polynomial.map_map] at h2
      rw [aeval_def, ← eval_map]
      exact h2
    have hmem : Y ∈ (minpoly K0 y).aroots M := by
      rw [Polynomial.mem_aroots']
      exact ⟨Polynomial.map_ne_zero (minpoly.ne_zero hint), hroot⟩
    let φ := (IntermediateField.algHomAdjoinIntegralEquiv K0 hint).symm ⟨Y, hmem⟩
    let ι : L ≃ₐ[K0] IntermediateField.adjoin K0 ({y} : Set L) :=
      (IntermediateField.topEquiv (F := K0) (E := L)).symm.trans (IntermediateField.equivOfEq hy.symm)
    have hφ0 : ∀ z : K0, φ (ι (algebraMap K0 L z)) = θ0 z := fun z => by
      rw [AlgEquiv.commutes, AlgHom.commutes]; rfl
    refine ⟨φ.toRingHom.comp ι.toRingEquiv.toRingHom, ?_, ?_, ?_⟩
    · show φ (ι t) = θ X
      have : t = algebraMap K0 L (IntermediateField.AdjoinSimple.gen ka t) :=
        (IntermediateField.AdjoinSimple.algebraMap_gen ka t).symm
      rw [this, hφ0]
      show θ' (e0.symm (IntermediateField.AdjoinSimple.gen ka t)) = θ X
      rw [RatFunc.algEquivOfTranscendental_symm_gen, ← RatFunc.algebraMap_X, hθ'a]
    · show φ (ι y) = Y
      have : ι y = IntermediateField.AdjoinSimple.gen K0 y := Subtype.ext rfl
      rw [this]
      exact IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen K0 hint _
    · intro c
      show φ (ι (algebraMap ka L c)) = θ (C c)
      rw [IsScalarTower.algebraMap_apply ka K0 L, hφ0]
      show θ' (e0.symm (algebraMap ka K0 c)) = θ (C c)
      rw [AlgEquiv.commutes, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, hθ'a]

end PlaneEquationGenerators
end G
end PadicSections
