import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedDeterminant.Unramified
set_option autoImplicit false
open scoped Classical Pointwise Matrix Kronecker
noncomputable section
namespace ArtinGaloisProofs.InducedDetHeckeCharacter
open DworkFamily.St RegularReciprocity.PadicHodgeComparison
open ArtinGaloisProofs.InducedHodgeTateWeightStep (IsDeRhamWithHodgeTateWeights)

section
variable {p : ℕ} [Fact p.Prime] {ι : Type}

def prodL (χ : ι → LocalGaloisMatrixFunction p 1) (S : Finset ι) : LocalGaloisMatrixFunction p 1 := fun γ =>
  Units.map (Matrix.scalar (Fin 1)).toMonoidHom (∏ a ∈ S, Matrix.GeneralLinearGroup.det (χ a γ))

theorem prodL_val (χ : ι → LocalGaloisMatrixFunction p 1) (S : Finset ι) (γ : Γ p) (i j : Fin 1) :
    (prodL χ S γ).val i j = ∏ a ∈ S, (χ a γ).val 0 0 := by
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  simp [prodL, Matrix.scalar_apply, Units.coe_prod, Matrix.det_unique]

theorem ht_prod {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) (χ : ι → LocalGaloisMatrixFunction p 1) (x : ι → Γ p → ℤ)
    (h : ∀ a, IsDeRhamWithHodgeTateWeights H (χ a) fun γ => {x a γ}) (S : Finset ι) :
    IsDeRhamWithHodgeTateWeights H (prodL χ S) fun γ => {∑ a ∈ S, x a γ} := by
  have C := ctx p
  induction S using Finset.induction_on with
  | empty =>
    have e : prodL χ ∅ = (1 : LocalGaloisMatrixFunction p 1) := by
      funext γ
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi hj
      rw [prodL_val]
      simp
    rw [e]
    obtain ⟨c, t⟩ := C.law.triv 1 H o
    refine ⟨C.law.cris_dR 1 H 1 c, fun γ => ?_⟩
    have t' := t γ
    simp only [Multiset.replicate_one] at t'
    exact t'
  | insert a S ha ih =>
    obtain ⟨-, hd, ht⟩ := C.law.tens 1 1 H (χ a) (prodL χ S) (prodL χ (insert a S)) (fun g _ => by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      rw [prodL_val, prodL_val, Finset.prod_insert ha]
      have e1 : (finProdFinEquiv.symm i).1 = 0 := Subsingleton.elim _ _
      have e2 : (finProdFinEquiv.symm j).1 = 0 := Subsingleton.elim _ _
      rw [e1, e2])
    have h1 := h a
    refine ⟨hd h1.1 ih.1, fun γ => ?_⟩
    have := (ht (C.law.hodgeTateOfDeRham _ _ _ h1.1) (C.law.hodgeTateOfDeRham _ _ _ ih.1)).2 γ _ _ (h1.2 γ) (ih.2 γ)
    simp only [Multiset.singleton_bind, Multiset.map_singleton] at this
    show HasHodgeTateWeightMultiset H (prodL χ (insert a S)) γ {∑ a ∈ insert a S, x a γ}
    rw [Finset.sum_insert ha]
    exact this

end

end ArtinGaloisProofs.InducedDetHeckeCharacter
