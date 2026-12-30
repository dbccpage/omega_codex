import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
open CategoryTheory Limits Opposite IsLocalRing TensorProduct

variable {R : Type} [CommRing R] {K L : ChainComplex (ModuleCat.{0} R) ℕ}

open HomologicalComplex homotopyCofiber Preadditive in
theorem exists_homotopyInverse_of_cofiber (φ : K ⟶ L)
    (H : Nonempty (Homotopy (𝟙 (HomologicalComplex.homotopyCofiber φ)) 0)) :
    ∃ ψ : L ⟶ K, Nonempty (Homotopy (ψ ≫ φ) (𝟙 L)) ∧ Nonempty (Homotopy (φ ≫ ψ) (𝟙 K)) := by
  obtain ⟨S⟩ := H
  have hrel : ∀ n : ℕ, (ComplexShape.down ℕ).Rel (n + 1) n := fun n => rfl
  have hS : ∀ n, 𝟙 ((homotopyCofiber φ).X n) = dNext n S.hom + prevD n S.hom := fun n => by
    simpa using S.comm n
  have hS0 : 𝟙 ((homotopyCofiber φ).X 0) = S.hom 0 1 ≫ (homotopyCofiber φ).d 1 0 := by
    rw [hS 0, prevD_eq S.hom (hrel 0)]
    simp [dNext, (ComplexShape.down ℕ).next_eq_self 0 (by simp)]
  have hSs : ∀ n, 𝟙 ((homotopyCofiber φ).X (n + 1)) =
      (homotopyCofiber φ).d (n + 1) n ≫ S.hom n (n + 1) + S.hom (n + 1) (n + 1 + 1) ≫ (homotopyCofiber φ).d (n + 1 + 1) (n + 1) := by
    intro n
    rw [hS (n + 1), dNext_eq S.hom (hrel n), prevD_eq S.hom (hrel (n + 1))]
  let ψf : ∀ n, L.X n ⟶ K.X n := fun n => inrX φ n ≫ S.hom n (n + 1) ≫ fstX φ (n + 1) n (hrel n)
  have key1 : ∀ n, ψf (n + 1) ≫ K.d (n + 1) n = L.d (n + 1) n ≫ ψf n := by
    intro n
    have e := congrArg (fun x => inrX φ (n + 1) ≫ x ≫ fstX φ (n + 1) n (hrel n)) (hSs n)
    simp only [homotopyCofiber_d, Category.id_comp, inrX_fstX, add_comp, comp_add, Category.assoc,
      d_fstX φ (n + 1 + 1) (n + 1) n (hrel (n + 1)) (hrel n), inrX_d_assoc, comp_neg, neg_comp] at e
    erw [Category.id_comp, inrX_fstX] at e
    rw [eq_comm, add_neg_eq_zero] at e
    simp only [ψf, Category.assoc]
    exact e.symm
  let ψ : L ⟶ K :=
    { f := ψf
      comm' := by
        rintro i j (rfl : j + 1 = i)
        exact key1 j }
  have h0 : ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
    simp [ChainComplex.next_nat_zero]
  refine ⟨ψ, ⟨?_⟩, ⟨?_⟩⟩
  · refine
      { hom := fun i j => if h : (ComplexShape.down ℕ).Rel j i then -(inrX φ i ≫ S.hom i j ≫ sndX φ j) else 0
        zero := fun i j h => dif_neg h
        comm := fun n => ?_ }
    cases n with
    | zero =>
      have e : inrX φ 0 ≫ sndX φ 0 = inrX φ 0 ≫ (S.hom 0 1 ≫ (homotopyCofiber φ).d 1 0) ≫ sndX φ 0 := by
        rw [← hS0]; exact (congrArg (inrX φ 0 ≫ ·) (Category.id_comp (sndX φ 0))).symm
      rw [inrX_sndX] at e
      simp only [homotopyCofiber_d, Category.assoc, d_sndX φ 1 0 (hrel 0), comp_add] at e
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, dif_pos (hrel 0)]
      simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, zero_add, neg_comp, ψ, ψf, Category.assoc]
      rw [e]
      abel
    | succ m =>
      have e := congrArg (fun x => inrX φ (m + 1) ≫ x ≫ sndX φ (m + 1)) (hSs m)
      erw [Category.id_comp, inrX_sndX] at e
      simp only [homotopyCofiber_d, Category.assoc, d_sndX φ (m + 1 + 1) (m + 1) (hrel (m + 1)), comp_add,
        add_comp, inrX_d_assoc] at e
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, dif_pos (hrel m), dif_pos (hrel (m + 1))]
      simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, neg_comp, comp_neg, ψ, ψf, Category.assoc]
      rw [e]
      abel
  · refine
      { hom := fun i j => if h : (ComplexShape.down ℕ).Rel j i then
            inlX φ i j h ≫ S.hom j (j + 1) ≫ fstX φ (j + 1) j (hrel j) else 0
        zero := fun i j h => dif_neg h
        comm := fun n => ?_ }
    cases n with
    | zero =>
      have e := congrArg (fun x => inlX φ 0 1 (hrel 0) ≫ x ≫ fstX φ 1 0 (hrel 0)) (hSs 0)
      simp only [homotopyCofiber_d, Category.assoc, comp_add, add_comp,
        d_fstX φ (0 + 1 + 1) (0 + 1) 0 (hrel (0 + 1)) (hrel 0), comp_neg] at e
      rw [← Category.assoc (inlX φ 0 1 (hrel 0)) (homotopyCofiber.d φ (0 + 1) 0),
        inlX_d' φ 1 0 (hrel 0) h0] at e
      erw [Category.id_comp, inlX_fstX] at e
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, dif_pos (hrel 0)]
      simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, zero_add, ψ, ψf, Category.assoc]
      rw [e]
      abel
    | succ m =>
      have e := congrArg (fun x => inlX φ (m + 1) (m + 1 + 1) (hrel (m + 1)) ≫ x ≫ fstX φ (m + 1 + 1) (m + 1) (hrel (m + 1))) (hSs (m + 1))
      simp only [homotopyCofiber_d, Category.assoc, comp_add, add_comp,
        d_fstX φ (m + 1 + 1 + 1) (m + 1 + 1) (m + 1) (hrel (m + 1 + 1)) (hrel (m + 1)), comp_neg] at e
      rw [← Category.assoc (inlX φ (m + 1) (m + 1 + 1) (hrel (m + 1))) (homotopyCofiber.d φ (m + 1 + 1) (m + 1)),
        inlX_d φ (m + 1 + 1) (m + 1) m (hrel (m + 1)) (hrel m)] at e
      erw [Category.id_comp, inlX_fstX] at e
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, dif_pos (hrel m), dif_pos (hrel (m + 1))]
      simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ψ, ψf, Category.assoc, add_comp, neg_comp] at e ⊢
      rw [e]
      abel

end ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
