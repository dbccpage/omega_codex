import Mathlib
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace ArtinGaloisProofs.f5lem5

section hequiv
variable {V : Type*} [Category V] [Preadditive V] {ι : Type*} {c : ComplexShape ι}
  [HasFiniteBiproducts (HomologicalComplex V c)]

theorem q_map_biproduct_map {J : Type} [Fintype J] {A B : J → HomologicalComplex V c}
    (f g : ∀ j, A j ⟶ B j)
    (h : ∀ j, (HomotopyCategory.quotient V c).map (f j) = (HomotopyCategory.quotient V c).map (g j)) :
    (HomotopyCategory.quotient V c).map (biproduct.map f) =
      (HomotopyCategory.quotient V c).map (biproduct.map g) := by
  rw [biproduct.map_eq, biproduct.map_eq, Functor.map_sum, Functor.map_sum]
  simp only [Functor.map_comp, h]

theorem biproduct_map_comp_map {J : Type} [Fintype J] {A B E : J → HomologicalComplex V c}
    (f : ∀ j, A j ⟶ B j) (g : ∀ j, B j ⟶ E j) :
    biproduct.map f ≫ biproduct.map g = biproduct.map (fun j => f j ≫ g j) := by
  ext; simp

theorem biproduct_map_id' {J : Type} [Fintype J] (A : J → HomologicalComplex V c) :
    𝟙 (⨁ A) = biproduct.map (fun j => 𝟙 (A j)) := by
  ext; simp

noncomputable def hequivBiprod {J : Type} [Fintype J] {A B : J → HomologicalComplex V c}
    (e : ∀ j, HomotopyEquiv (A j) (B j)) : HomotopyEquiv (⨁ A) (⨁ B) where
  hom := biproduct.map fun j => (e j).hom
  inv := biproduct.map fun j => (e j).inv
  homotopyHomInvId := HomotopyCategory.homotopyOfEq _ _ (by
    rw [biproduct_map_comp_map, biproduct_map_id']
    exact q_map_biproduct_map _ _ fun j => HomotopyCategory.eq_of_homotopy _ _ (e j).homotopyHomInvId)
  homotopyInvHomId := HomotopyCategory.homotopyOfEq _ _ (by
    rw [biproduct_map_comp_map, biproduct_map_id']
    exact q_map_biproduct_map _ _ fun j => HomotopyCategory.eq_of_homotopy _ _ (e j).homotopyInvHomId)
end hequiv

theorem dedup {K G : Type*} [Group K] [Group G] (φ : K →* G) (U : Subgroup G) {r : ℕ} (g : Fin r → G)
    (hg : ∀ x, ∃ i γ, ∃ u ∈ U, x = φ γ * g i * u) :
    ∃ (r' : ℕ) (g' : Fin r' → G), (∀ x, ∃ i γ, ∃ u ∈ U, x = φ γ * g' i * u) ∧
      (∀ i j γ, ∀ u ∈ U, g' j = φ γ * g' i * u → i = j) := by
  classical
  let s : Setoid (Fin r) :=
    { r := fun i j => ∃ γ, ∃ u ∈ U, g j = φ γ * g i * u
      iseqv := ⟨fun i => ⟨1, 1, U.one_mem, by simp⟩,
        fun {i j} ⟨γ, u, hu, h⟩ => ⟨γ⁻¹, u⁻¹, U.inv_mem hu, by rw [h, map_inv]; group⟩,
        fun {i j k} ⟨γ, u, hu, h⟩ ⟨δ, v, hv, h'⟩ => ⟨δ * γ, u * v, U.mul_mem hu hv, by
          rw [h', h, map_mul]; group⟩⟩ }
  let e := Fintype.equivFin (Quotient s)
  refine ⟨Fintype.card (Quotient s), fun k => g (e.symm k).out, ?_, ?_⟩
  · intro x
    obtain ⟨i, γ, u, hu, hx⟩ := hg x
    obtain ⟨δ, v, hv, h⟩ : s.r (Quotient.mk s i).out i := Quotient.mk_out (s := s) i
    refine ⟨e (Quotient.mk s i), γ * δ, v * u, U.mul_mem hv hu, ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [hx, h, map_mul]; group
  · intro i j γ u hu h
    have : Quotient.mk s (e.symm i).out = Quotient.mk s (e.symm j).out :=
      Quotient.sound ⟨γ, u, hu, h⟩
    simp only [Quotient.out_eq] at this
    exact e.symm.injective this

end ArtinGaloisProofs.f5lem5
