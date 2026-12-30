import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.MatrixComplexes.CohomologyComparison
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelGluing
open ArtinGalois.Fam
section glueM2
variable {R R' : Type} [CommRing R] [CommRing R'] (e : R ≃+* R') {rankAtPoint rkZ : ℕ → ℕ}
  {dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) R} {ddY : ∀ i, dY (i + 1) * dY i = 0}
  {dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) R} {ddZ : ∀ i, dZ (i + 1) * dZ i = 0}
  {X : CochainComplex (ModuleCat R) ℕ}

theorem glueM (f : toCC rankAtPoint dY ddY ⟶ X) (G : X ⟶ toCC rkZ dZ ddZ)
    (hG : ∀ i, Function.Bijective (HomologicalComplex.homologyMap G i).hom)
    {ι κ τ : Type} (uZ : ι → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) R)
    (nZ : κ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) R) (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k))
    (tY : τ → ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rankAtPoint i)) R) (htY : ∀ t, IsChain dY (tY t))
    (tZ : τ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) R) (htZ : ∀ t, IsCM dZ dZ (tZ t))
    (Uops : ι → (X ⟶ X)) (Nops : κ → (X ⟶ X)) (opX : τ → (X ⟶ X))
    (hf1 : ∀ i, Function.Injective (HomologicalComplex.homologyMap f i).hom ∧
      LinearMap.range (HomologicalComplex.homologyMap f i).hom = InvertibleNilpotentSummand X ι κ Uops Nops i)
    (hf2 : ∀ t, Nonempty (Homotopy (toCCHom rankAtPoint dY ddY (tY t) (htY t) ≫ f) (f ≫ opX t)))
    (hGU : ∀ j i, HomologicalComplex.homologyMap (Uops j ≫ G) i =
      HomologicalComplex.homologyMap (G ≫ toCCHom rkZ dZ ddZ (uZ j) (huZ j)) i)
    (hGN : ∀ k i, HomologicalComplex.homologyMap (Nops k ≫ G) i =
      HomologicalComplex.homologyMap (G ≫ toCCHom rkZ dZ ddZ (nZ k) (hnZ k)) i)
    (hGT : ∀ t, Nonempty (Homotopy (opX t ≫ G) (G ≫ toCCHom rkZ dZ ddZ (tZ t) (htZ t)))) :
    ∃ (F : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R')
      (hF : IsCM (fun i => (dY i).map (e : R →+* R')) (fun i => (dZ i).map (e : R →+* R')) F),
      (∀ i, Function.Injective (cohomologyMapOfChainMap hF i) ∧
        LinearMap.range (cohomologyMapOfChainMap hF i) = (⨅ j, fittingInvertiblePart (cohomologyMapOfChainMap (IsCM.map (huZ j) (e : R →+* R')) i)) ⊓
          ⨅ k, fittingNilpotentPart (cohomologyMapOfChainMap (IsCM.map (hnZ k) (e : R →+* R')) i)) ∧
      ∀ t, MatrixFamiliesHomotopic (fun i => (dY i).map (e : R →+* R')) (fun i => (dZ i).map (e : R →+* R'))
        (fun i => F i * (tY t i).map (e : R →+* R')) (fun i => (tZ t i).map (e : R →+* R') * F i) := by
  set FR : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R := fun i => hmx ((f ≫ G).f i) with hFRdef
  have hFR : IsCM dY dZ FR := isCM_hmx (f ≫ G)
  refine ⟨fun i => (FR i).map (e : R →+* R'), IsCM.map hFR (e : R →+* R'), fun i => ?_, fun t => ?_⟩
  · have key : ∀ w : (toCC rankAtPoint dY ddY).homology i,
        cohomologyMapOfChainMap (IsCM.map hFR (e : R →+* R')) i (trE e dY i ((hmE (dd := ddY) i).symm w)) =
          Psi e G hG i ((HomologicalComplex.homologyMap f i).hom w) := by
      intro w
      rw [← trE_hmapF e dY hFR i, psi_apply]
      refine congrArg (trE e dZ i) ?_
      have hn := hmE_nat (dd := ddY) (dd' := ddZ) (f ≫ G) FR hFR (fun i x => (hmx_mulVec _ x).symm) i
        ((hmE (dd := ddY) i).symm w)
      rw [LinearEquiv.apply_symm_apply] at hn
      rw [LinearEquiv.eq_symm_apply, ← hn, HomologicalComplex.homologyMap_comp]
      rfl
    have surj : ∀ a : MatrixComplexCohomology (fun i => (dY i).map (e : R →+* R')) i, ∃ w, trE e dY i ((hmE (dd := ddY) i).symm w) = a := by
      intro a
      obtain ⟨z, rfl⟩ := (trE_bijective e dY i).2 a
      exact ⟨hmE (dd := ddY) i z, by rw [LinearEquiv.symm_apply_apply]⟩
    constructor
    · intro a b hab
      obtain ⟨wa, rfl⟩ := surj a
      obtain ⟨wb, rfl⟩ := surj b
      rw [key, key] at hab
      have := (hf1 i).1 ((Psi e G hG i).injective hab)
      rw [this]
    · ext y
      have hr : y ∈ LinearMap.range (cohomologyMapOfChainMap (IsCM.map hFR (e : R →+* R')) i) ↔
          (Psi e G hG i).symm y ∈ LinearMap.range (HomologicalComplex.homologyMap f i).hom := by
        simp only [LinearMap.mem_range]
        constructor
        · rintro ⟨a, rfl⟩
          obtain ⟨w, rfl⟩ := surj a
          exact ⟨w, by rw [key, AddEquiv.symm_apply_apply]⟩
        · rintro ⟨w, hw⟩
          exact ⟨trE e dY i ((hmE (dd := ddY) i).symm w), by rw [key, hw, AddEquiv.apply_symm_apply]⟩
      rw [hr, (hf1 i).2]
      simp only [InvertibleNilpotentSummand, Submodule.mem_inf, Submodule.mem_iInf]
      refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun k => ?_)
      · exact (fittingInvertiblePart_conj (Psi e G hG i) _ _ (psi_op e G hG (Uops j) (uZ j) (huZ j) (hGU j) i) y).symm
      · exact (fittingNilpotentPart_conj (Psi e G hG i) _ _ (psi_op e G hG (Nops k) (nZ k) (hnZ k) (hGN k) i) y).symm
  · obtain ⟨H1⟩ := hf2 t
    obtain ⟨H2⟩ := hGT t
    have Hh : Homotopy (toCCHom rankAtPoint dY ddY (tY t) (htY t) ≫ (f ≫ G))
        ((f ≫ G) ≫ toCCHom rkZ dZ ddZ (tZ t) (htZ t)) :=
      (Homotopy.ofEq (Category.assoc _ _ _).symm).trans ((H1.compRight G).trans
        ((Homotopy.ofEq (Category.assoc _ _ _)).trans ((H2.compLeft f).trans
          (Homotopy.ofEq (Category.assoc _ _ _).symm))))
    have hh := matrixFamiliesHomotopic_of _ _ (fun i => FR i * tY t i) (fun i => tZ t i * FR i) (fun i x =>
        (congrArg ((f ≫ G).f i).hom (toCCHom_f_apply dY ddY (tY t) (htY t) i x)).trans
          ((hmx_mulVec _ _).symm.trans (Matrix.mulVec_mulVec _ _ _))) (fun i x =>
        (toCCHom_f_apply dZ ddZ (tZ t) (htZ t) i _).trans
          ((congrArg _ (hmx_mulVec _ x).symm).trans (Matrix.mulVec_mulVec _ _ _))) Hh
    simpa only [Matrix.map_mul] using MatrixFamiliesHomotopic.map' hh (e : R →+* R')
end glueM2
end ArtinGaloisProofs.FiniteModelGluing
