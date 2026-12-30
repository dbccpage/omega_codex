import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField

theorem exists_norm_eq_aeval_of_isIntegral {E F : Type} [Field E] [Field F] [Algebra E F] {t : F}
    (htr : Transcendental E t) (y : F)
    (hy : IsIntegral (Algebra.adjoin E ({t} : Set F)) y) :
    ∃ p : E[X], ((Algebra.norm (IntermediateField.adjoin E ({t} : Set F)) y : _) : F) =
      aeval t p := by
  set K := IntermediateField.adjoin E ({t} : Set F) with hK
  set S := Algebra.adjoin E ({t} : Set F) with hS
  let iF : Algebra E[X] F := (aeval t).toRingHom.toAlgebra
  let iK : Algebra E[X] K := (aeval (AdjoinSimple.gen E t)).toRingHom.toAlgebra
  let tS : S := ⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩
  let iS : Algebra E[X] S := (aeval tS).toRingHom.toAlgebra
  have : IsScalarTower E[X] K F := IsScalarTower.of_algebraMap_eq fun p => by
    change aeval t p = ((aeval (AdjoinSimple.gen E t) p : K) : F)
    rw [← IntermediateField.coe_val, ← Polynomial.aeval_algHom_apply]
    rfl
  have : IsScalarTower E[X] S F := IsScalarTower.of_algebraMap_eq fun p => by
    change aeval t p = ((aeval tS p : S) : F)
    rw [← Subalgebra.coe_val, ← Polynomial.aeval_algHom_apply]
    rfl
  have : Algebra.IsIntegral E[X] S := ⟨fun z => by
    obtain ⟨p, hp⟩ : ∃ p : E[X], aeval tS p = z := by
      have hz : (z : F) ∈ (aeval (R := E) t).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact z.2
      obtain ⟨p, hp⟩ := hz
      refine ⟨p, Subtype.ext ?_⟩
      rw [← hp, ← Subalgebra.coe_val, ← Polynomial.aeval_algHom_apply]
      rfl
    rw [← hp]
    exact isIntegral_algebraMap⟩
  have hyX : IsIntegral E[X] y := isIntegral_trans y hy
  have hN : IsIntegral E[X] (Algebra.norm K y) := Algebra.isIntegral_norm K hyX
  set e := RatFunc.algEquivOfTranscendental t htr with he
  let g : K →ₐ[E[X]] RatFunc E :=
    { e.symm.toRingHom with
      commutes' := fun p => RatFunc.algEquivOfTranscendental_symm_aeval t htr p }
  have hg : IsIntegral E[X] (g (Algebra.norm K y)) := hN.map g
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.1 hg
  refine ⟨q, ?_⟩
  have h1 : Algebra.norm K y = aeval (AdjoinSimple.gen E t) q := by
    have : e (g (Algebra.norm K y)) = Algebra.norm K y := e.apply_symm_apply _
    rw [← this, ← hq, RatFunc.algEquivOfTranscendental_algebraMap]
  rw [h1, ← IntermediateField.coe_val, ← Polynomial.aeval_algHom_apply]
  rfl

end G
end PadicSections
