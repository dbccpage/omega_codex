import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.MatrixComplexes
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelMatchingDescent
open ArtinGalois.Fam
variable {R : Type} [CommRing R]

theorem homologyMap_comp_apply {X Y Z : CochainComplex (ModuleCat R) ℕ} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) (x) :
    (HomologicalComplex.homologyMap (f ≫ g) i).hom x =
      (HomologicalComplex.homologyMap g i).hom ((HomologicalComplex.homologyMap f i).hom x) := by
  rw [HomologicalComplex.homologyMap_comp]; rfl

theorem fittingInvertiblePart_map {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (T : M →ₗ[R] M) (T' : M' →ₗ[R] M') (B : M →ₗ[R] M') (h : ∀ x, B (T x) = T' (B x)) :
    ∀ x ∈ fittingInvertiblePart T, B x ∈ fittingInvertiblePart T' := by
  have hk : ∀ k x, B ((T ^ k) x) = (T' ^ k) (B x) := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← h, ih]
  intro x hx
  simp only [fittingInvertiblePart, Submodule.mem_iInf, LinearMap.mem_range] at hx ⊢
  intro k; obtain ⟨y, rfl⟩ := hx k; exact ⟨B y, (hk k y).symm⟩

theorem fittingNilpotentPart_map {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (T : M →ₗ[R] M) (T' : M' →ₗ[R] M') (B : M →ₗ[R] M') (h : ∀ x, B (T x) = T' (B x)) :
    ∀ x ∈ fittingNilpotentPart T, B x ∈ fittingNilpotentPart T' := by
  have hk : ∀ k x, B ((T ^ k) x) = (T' ^ k) (B x) := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← h, ih]
  intro x hx
  have : fittingNilpotentPart T ≤ (fittingNilpotentPart T').comap B := by
    unfold fittingNilpotentPart
    refine iSup_le fun k => ?_
    intro y hy
    simp only [Submodule.mem_comap]
    refine Submodule.mem_iSup_of_mem k ?_
    rw [LinearMap.mem_ker] at hy ⊢
    rw [← hk, hy, map_zero]
  exact this hx

theorem part3_map {X Y : CochainComplex (ModuleCat R) ℕ} {ι κ : Type}
    (U : ι → (X ⟶ X)) (N : κ → (X ⟶ X)) (U' : ι → (Y ⟶ Y)) (N' : κ → (Y ⟶ Y)) (b : X ⟶ Y)
    (hU : ∀ j, U j ≫ b = b ≫ U' j) (hN : ∀ k, N k ≫ b = b ≫ N' k) (i : ℕ) :
    ∀ x ∈ InvertibleNilpotentSummand X ι κ U N i, (HomologicalComplex.homologyMap b i).hom x ∈ InvertibleNilpotentSummand Y ι κ U' N' i := by
  intro x hx
  simp only [InvertibleNilpotentSummand, Submodule.mem_inf, Submodule.mem_iInf] at hx ⊢
  refine ⟨fun j => fittingInvertiblePart_map _ _ _ (fun y => ?_) x (hx.1 j), fun k => fittingNilpotentPart_map _ _ _ (fun y => ?_) x (hx.2 k)⟩
  · rw [← homologyMap_comp_apply, ← homologyMap_comp_apply, hU]
  · rw [← homologyMap_comp_apply, ← homologyMap_comp_apply, hN]

theorem matches_down {P X X' : CochainComplex (ModuleCat R) ℕ} {ι κ Ω : Type}
    (U : ι → (X ⟶ X)) (N : κ → (X ⟶ X)) (U' : ι → (X' ⟶ X')) (N' : κ → (X' ⟶ X'))
    (opP : Ω → (P ⟶ P)) (opX : Ω → (X ⟶ X)) (opX' : Ω → (X' ⟶ X')) (a : X ⟶ X') (b : X' ⟶ X)
    (haU : ∀ j, U j ≫ a = a ≫ U' j) (haN : ∀ k, N k ≫ a = a ≫ N' k)
    (hbU : ∀ j, U' j ≫ b = b ≫ U j) (hbN : ∀ k, N' k ≫ b = b ≫ N k)
    (hbO : ∀ ω, opX' ω ≫ b = b ≫ opX ω)
    (hinj : ∀ i, Set.InjOn (HomologicalComplex.homologyMap (b ≫ a) i).hom (InvertibleNilpotentSummand X' ι κ U' N' i))
    (hsurj : ∀ i, ∀ x ∈ InvertibleNilpotentSummand X ι κ U N i, ∃ y ∈ InvertibleNilpotentSummand X ι κ U N i,
      (HomologicalComplex.homologyMap (a ≫ b) i).hom y = x)
    (hM : Matches P X' ι κ U' N' Ω opP opX') : Matches P X ι κ U N Ω opP opX := by
  obtain ⟨f, hf, hh⟩ := hM
  refine ⟨f ≫ b, fun i => ⟨?_, ?_⟩, fun ω => ?_⟩
  · intro x y hxy
    rw [homologyMap_comp_apply, homologyMap_comp_apply] at hxy
    have hx : (HomologicalComplex.homologyMap f i).hom x ∈ InvertibleNilpotentSummand X' ι κ U' N' i := by
      rw [← (hf i).2]; exact ⟨x, rfl⟩
    have hy : (HomologicalComplex.homologyMap f i).hom y ∈ InvertibleNilpotentSummand X' ι κ U' N' i := by
      rw [← (hf i).2]; exact ⟨y, rfl⟩
    refine (hf i).1 (hinj i hx hy ?_)
    rw [homologyMap_comp_apply, homologyMap_comp_apply, hxy]
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [homologyMap_comp_apply]
      refine part3_map U' N' U N b hbU hbN i _ ?_
      rw [← (hf i).2]; exact ⟨x, rfl⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := hsurj i x hx
      have hay : (HomologicalComplex.homologyMap a i).hom y ∈ LinearMap.range (HomologicalComplex.homologyMap f i).hom := by
        rw [(hf i).2]; exact part3_map U N U' N' a haU haN i y hy
      obtain ⟨z, hz⟩ := hay
      refine ⟨z, ?_⟩
      rw [homologyMap_comp_apply, homologyMap_comp_apply, hz]
  · obtain ⟨H⟩ := hh ω
    refine ⟨(Homotopy.ofEq (Category.assoc _ _ _).symm).trans ((H.compRight b).trans (Homotopy.ofEq ?_))⟩
    rw [Category.assoc, Category.assoc, hbO]

end ArtinGaloisProofs.LevelMatchingDescent
