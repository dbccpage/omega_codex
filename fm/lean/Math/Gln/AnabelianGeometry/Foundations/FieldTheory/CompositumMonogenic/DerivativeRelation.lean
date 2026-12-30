import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.PrimitiveElement
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.Transcendence

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial

theorem algHom_eval_map_aeval {k A B : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] (f : A →ₐ[k] B) (a t : A) (P : Polynomial (Polynomial k)) :
    f ((P.map (Polynomial.aeval a).toRingHom).eval t) =
      (P.map (Polynomial.aeval (f a)).toRingHom).eval (f t) := by
  rw [Polynomial.eval_map, Polynomial.eval_map]
  have h1 : f.toRingHom.comp (Polynomial.aeval a).toRingHom = (Polynomial.aeval (f a)).toRingHom :=
    RingHom.ext (fun q => (Polynomial.aeval_algHom_apply f a q).symm)
  rw [← h1]
  exact Polynomial.hom_eval₂ P _ f.toRingHom t

theorem exists_mul_eval_derivative_eq_aeval_algebraMap {k F Ω : Type} [Field k] [Field F] [Field Ω] [Algebra k F]
    [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] [Finite k] (yF : F)
    (hgen : IntermediateField.adjoin k {yF} = ⊤) (hy : Transcendental k yF)
    (Nc : IntermediateField F Ω) [FiniteDimensional F Nc] [Algebra.IsSeparable F Nc] :
    ∃ th0 : Ω, th0 ∈ Nc ∧ ∃ Fb : Polynomial (Polynomial k), Fb.Monic ∧
      (Fb.map (Polynomial.aeval (algebraMap F Ω yF)).toRingHom).eval th0 = 0 ∧
      (∀ z ∈ Nc, z ∈ IntermediateField.adjoin k {algebraMap F Ω yF, th0}) ∧
      ∃ N : Polynomial k, N ≠ 0 ∧ ∃ w ∈ Algebra.adjoin k {algebraMap F Ω yF, th0},
        w * (Fb.derivative.map (Polynomial.aeval (algebraMap F Ω yF)).toRingHom).eval th0 =
          Polynomial.aeval (algebraMap F Ω yF) N := by
  classical
  letI iM : Algebra k Nc := ((algebraMap F Nc).comp (algebraMap k F)).toAlgebra
  haveI : IsScalarTower k F Nc := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set y0 : Nc := algebraMap F Nc yF with hy0
  let valk : Nc →ₐ[k] Ω :=
    { Nc.val.toRingHom with
      commutes' := fun c => (IsScalarTower.algebraMap_apply k F Ω c).symm }
  have hvy : valk y0 = algebraMap F Ω yF := rfl
  have hinj : Function.Injective (algebraMap F Nc) := (algebraMap F Nc).injective
  have hy0t : Transcendental k y0 := by
    obtain ⟨h0, hm⟩ := ne_zero_and_pow_ne_one_of_transcendental yF hy
    refine transcendental_of_pow_ne_one y0 (fun h => h0 (hinj (h.trans (map_zero _).symm)))
      (fun m hm1 h => hm m hm1 (hinj ?_))
    rw [map_pow, map_one]; exact h
  set E := IntermediateField.adjoin k {y0} with hE
  let f : F →ₐ[k] Nc := IsScalarTower.toAlgHom k F Nc
  have hmemE : ∀ x : F, algebraMap F Nc x ∈ E := by
    have hFT : IntermediateField.adjoin k {yF} ≤ E.comap f := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.mem_adjoin_simple_self k y0
    rw [hgen] at hFT
    intro x
    exact hFT (IntermediateField.mem_top (x := x))
  letI iE : Algebra F E := ((algebraMap F Nc).codRestrict E hmemE).toAlgebra
  haveI : IsScalarTower F E Nc := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI hfin : FiniteDimensional E Nc := Module.Finite.of_restrictScalars_finite F E Nc
  haveI hsepE : Algebra.IsSeparable E Nc := Algebra.isSeparable_tower_top_of_isSeparable F E Nc
  obtain ⟨th, Fb, hmon, hev, htop, N, hN, w, hw, hwN⟩ := exists_mul_eval_derivative_eq_aeval y0 hy0t hsepE hfin
  refine ⟨valk th, th.2, Fb, hmon, ?_, ?_, N, hN, valk w, ?_, ?_⟩
  · rw [← hvy, ← algHom_eval_map_aeval, hev, map_zero]
  · intro z hz
    have hz' : (⟨z, hz⟩ : Nc) ∈ IntermediateField.adjoin k ({y0, th} : Set Nc) := by
      rw [htop]; trivial
    have hmap := IntermediateField.adjoin_map (F := k) ({y0, th} : Set Nc) valk
    rw [Set.image_pair, hvy] at hmap
    rw [← hmap]
    exact ⟨⟨z, hz⟩, hz', rfl⟩
  · have hmap := Algebra.adjoin_image k valk ({y0, th} : Set Nc)
    rw [Set.image_pair, hvy] at hmap
    rw [hmap]
    exact ⟨w, hw, rfl⟩
  · rw [← hvy, ← algHom_eval_map_aeval, ← map_mul, hwN]
    exact (Polynomial.aeval_algHom_apply valk y0 N).symm

end KummerReductionSourceData
end G
end PadicSections
