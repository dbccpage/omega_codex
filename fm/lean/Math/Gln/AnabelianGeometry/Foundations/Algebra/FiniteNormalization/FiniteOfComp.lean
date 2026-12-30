import Mathlib

namespace PadicSections.G.FiniteOfComposite

theorem finite_of_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [IsNoetherianRing A] (f : A →+* B) (j : B →+* C) (hj : Function.Injective j)
    (h : (j.comp f).Finite) : f.Finite := by
  letI : Algebra A B := f.toAlgebra
  letI : Algebra B C := j.toAlgebra
  letI : Algebra A C := (j.comp f).toAlgebra
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Module.Finite A C := h
  haveI : IsNoetherian A C := isNoetherian_of_isNoetherianRing_of_finite A C
  haveI : IsNoetherian A B :=
    isNoetherian_of_injective (IsScalarTower.toAlgHom A B C).toLinearMap hj
  exact Module.IsNoetherian.finite A B

end PadicSections.G.FiniteOfComposite
