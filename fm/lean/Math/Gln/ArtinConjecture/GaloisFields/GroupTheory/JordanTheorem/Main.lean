import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness
import Gln.ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.Unitarization
import Gln.ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.UnitaryCase

set_option autoImplicit false

theorem ArtinGalois.WeilRepBoundedConductorFiniteness.jordan_holds : ArtinGalois.WeilRepBoundedConductorFiniteness.Jordan := by
  unfold ArtinGalois.WeilRepBoundedConductorFiniteness.Jordan
  intro n
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.e_jordan.jordan_unitary n
  refine ⟨J, fun G hG => ?_⟩
  obtain ⟨X, hX⟩ := ArtinGaloisProofs.e_jordan.exists_conj_mem_unitary_of_finite n G hG
  let f : GL (Fin n) ℂ →* GL (Fin n) ℂ := (MulAut.conj X).toMonoidHom
  have hfi : Function.Injective f := (MulAut.conj X).injective
  have hHfin : Finite (G.map f) := Finite.of_equiv G (G.equivMapOfInjective f hfi).toEquiv
  have hHU : ∀ h ∈ G.map f, ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
      unitary (Matrix (Fin n) (Fin n) ℂ) := by
    rintro _ ⟨g, hg, rfl⟩
    exact hX g hg
  obtain ⟨A', hA'H, hA'c, hA'i⟩ := hJ _ hHfin hHU
  refine ⟨A'.comap f, ?_, ?_, ?_⟩
  · exact (Subgroup.comap_mono hA'H).trans (Subgroup.comap_map_eq_self_of_injective hfi G).le
  · intro a ha b hb
    apply hfi
    rw [map_mul, map_mul]
    exact hA'c _ ha _ hb
  · rw [Subgroup.relIndex_comap]
    exact hA'i
