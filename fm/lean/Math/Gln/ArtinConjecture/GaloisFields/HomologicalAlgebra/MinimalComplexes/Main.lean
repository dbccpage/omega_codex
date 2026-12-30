import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.MinimalModels
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.MinimalComplexes.GaussianElimination
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MinimalModelGaussianElimination
variable {A : Type} [CommRing A]

theorem reduce : ∀ (N : ℕ) (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A)
    (dd : ∀ i, d (i + 1) * d i = 0) (m : ℕ), (∀ i, m < i → rk i = 0) → (∑ i ∈ Finset.range (m + 1), rk i) = N →
    ∃ (P : MinimalMatrixComplex A) (I : toCC P.rk P.d P.dd ⟶ toCC rk d dd) (Pr : toCC rk d dd ⟶ toCC P.rk P.d P.dd),
      Nonempty (Homotopy (I ≫ Pr) (𝟙 _)) ∧ Nonempty (Homotopy (Pr ≫ I) (𝟙 _)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro rk d dd m hm hN
    by_cases hex : ∃ i p q, IsUnit (d i p q)
    · obtain ⟨i, p, q, hu⟩ := hex
      obtain ⟨b, d', dd', I, Pr, hle, hlt, ⟨e1⟩, ⟨e2⟩⟩ := split_step dd hu
      have him : i < m + 1 := by
        by_contra h
        have := hm i (by omega)
        omega
      have hlt' : (∑ j ∈ Finset.range (m + 1), b j) < N :=
        hN ▸ Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_range.2 him, hlt⟩
      obtain ⟨P, J, Q, ⟨f1⟩, ⟨f2⟩⟩ := ih _ hlt' b d' dd' m
        (fun j hj => Nat.le_zero.1 ((hle j).trans (hm j hj).le)) rfl
      let E : HomotopyEquiv (toCC P.rk P.d P.dd) (toCC b d' dd') := ⟨J, Q, f1, f2⟩
      let F : HomotopyEquiv (toCC b d' dd') (toCC rk d dd) := ⟨I, Pr, e1, e2⟩
      exact ⟨P, (E.trans F).hom, (E.trans F).inv, ⟨(E.trans F).homotopyHomInvId⟩, ⟨(E.trans F).homotopyInvHomId⟩⟩
    · push Not at hex
      exact ⟨⟨rk, d, dd, ⟨m, hm⟩, hex⟩, 𝟙 _, 𝟙 _, ⟨Homotopy.ofEq (Category.id_comp _)⟩,
        ⟨Homotopy.ofEq (Category.id_comp _)⟩⟩

end ArtinGaloisProofs.MinimalModelGaussianElimination

theorem ArtinGalois.Fam.minRed_holds : ArtinGalois.Fam.MinRed := by
  intro A _ rk d dd h
  obtain ⟨m, hm⟩ := h
  exact ArtinGaloisProofs.MinimalModelGaussianElimination.reduce _ rk d dd m hm rfl
