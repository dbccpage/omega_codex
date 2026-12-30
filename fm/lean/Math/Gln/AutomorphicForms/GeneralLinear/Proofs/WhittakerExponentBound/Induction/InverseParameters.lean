import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.InducedParameters

open NumberField IsDedekindDomain Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductionInverseParameters
open GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.GammaMultiplicativity

theorem roots_inv (f : ℕ) (z : ℂ) : (nthRoots f z).map (·⁻¹) = nthRoots f z⁻¹ := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp
  by_cases hz : z = 0
  · subst hz
    simp [nthRoots_zero_right]
  · have hn : ((f : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
    have h1 : (nthRoots f z).Nodup := nodup_roots (separable_X_pow_sub_C z hn hz)
    have h2 : (nthRoots f z⁻¹).Nodup := nodup_roots (separable_X_pow_sub_C z⁻¹ hn (inv_ne_zero hz))
    refine (Multiset.Nodup.ext (h1.map inv_injective) h2).mpr fun x => ?_
    rw [mem_nthRoots hf, Multiset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_nthRoots hf] at hy
      rw [inv_pow, hy]
    · intro hx
      refine ⟨x⁻¹, ?_, inv_inv x⟩
      rw [mem_nthRoots hf, inv_pow, hx, inv_inv]

theorem bind_inv (f : ℕ) (s : Multiset ℂ) :
    (s.bind (nthRoots f)).map (·⁻¹) = (s.map (·⁻¹)).bind (nthRoots f) := by
  rw [Multiset.map_bind, Multiset.bind_map]
  exact Multiset.bind_congr fun z _ => roots_inv f z

theorem main : NumberFieldPlaces.St_up → St_cIv := by
  intro _ k K _ _ _ _ _ b
  funext v
  have hinj : Function.Injective (Multiset.mapAddMonoidHom (fun z : ℂ => z⁻¹)) :=
    Multiset.map_injective inv_injective
  show Multiset.mapAddMonoidHom (fun z : ℂ => z⁻¹) _ = _
  unfold ind
  rw [AddMonoidHom.map_finsum_of_injective _ hinj]
  refine finsum_congr fun w => ?_
  rw [AddMonoidHom.map_finsum_of_injective _ hinj]
  refine finsum_congr fun _ => ?_
  exact bind_inv _ _

end GeneralLinearForms.Proofs₂.InductionInverseParameters
