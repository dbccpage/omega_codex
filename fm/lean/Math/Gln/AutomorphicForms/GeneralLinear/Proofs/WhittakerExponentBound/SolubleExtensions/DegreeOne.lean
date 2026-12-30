import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.PrimeDegreeExtensions

namespace GeneralLinearForms.Proofs₂.SolubleExtensionDegreeOne

theorem main : GeneralLinearForms.WhittakerExponentBound.St_deg1 := by
  intro k K L _ _ _ _ _ _ h
  letI : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hs : Function.Surjective (algebraMap K L) := by
    have ht : (⊥ : Subalgebra K L) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h
    intro y
    have : y ∈ (⊥ : Subalgebra K L) := ht ▸ Algebra.mem_top
    exact Algebra.mem_bot.mp this
  have hb : Function.Bijective (IsScalarTower.toAlgHom k K L) :=
    ⟨(algebraMap K L).injective, hs⟩
  let e : K ≃ₐ[k] L := AlgEquiv.ofBijective (IsScalarTower.toAlgHom k K L) hb
  exact ⟨inferInstance, IsGalois.of_algEquiv e, (e.toLinearEquiv.finrank_eq).symm⟩

end GeneralLinearForms.Proofs₂.SolubleExtensionDegreeOne
