import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.MatrixComplexes.ChainMaps
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelGluing
open ArtinGalois.Fam
section glueM
variable {R R' : Type} [CommRing R] [CommRing R'] (e : R ≃+* R') {rankAtPoint rkZ : ℕ → ℕ}
  {dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) R} {ddY : ∀ i, dY (i + 1) * dY i = 0}
  {dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) R} {ddZ : ∀ i, dZ (i + 1) * dZ i = 0}
  {X : CochainComplex (ModuleCat R) ℕ} (G : X ⟶ toCC rkZ dZ ddZ)
  (hG : ∀ i, Function.Bijective (HomologicalComplex.homologyMap G i).hom)

def Psi (i : ℕ) : X.homology i ≃+ MatrixComplexCohomology (fun i => (dZ i).map (e : R →+* R')) i :=
  ((AddEquiv.ofBijective (HomologicalComplex.homologyMap G i).hom.toAddMonoidHom (hG i)).trans
    (hmE (dd := ddZ) i).symm.toAddEquiv).trans
    (AddEquiv.ofBijective (trE e dZ i).toAddMonoidHom (trE_bijective e dZ i))

theorem psi_apply (i : ℕ) (x : X.homology i) :
    Psi e G hG i x = trE e dZ i ((hmE (dd := ddZ) i).symm ((HomologicalComplex.homologyMap G i).hom x)) := rfl

theorem psi_op (op : X ⟶ X) (u : ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) R) (hu : IsCM dZ dZ u)
    (hc : ∀ i, HomologicalComplex.homologyMap (op ≫ G) i =
      HomologicalComplex.homologyMap (G ≫ toCCHom rkZ dZ ddZ u hu) i) (i : ℕ) (x : X.homology i) :
    Psi e G hG i ((HomologicalComplex.homologyMap op i).hom x) =
      cohomologyMapOfChainMap (IsCM.map hu (e : R →+* R')) i (Psi e G hG i x) := by
  rw [psi_apply, psi_apply, ← trE_hmapF]
  congr 1
  have h1 : (HomologicalComplex.homologyMap G i).hom ((HomologicalComplex.homologyMap op i).hom x) =
      (HomologicalComplex.homologyMap (toCCHom rkZ dZ ddZ u hu) i).hom ((HomologicalComplex.homologyMap G i).hom x) := by
    have := congrArg (fun g => g.hom x) (hc i)
    simpa only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.coe_comp,
      Function.comp_apply] using this
  rw [h1]
  have hn := hmE_nat (dd := ddZ) (dd' := ddZ) (toCCHom rkZ dZ ddZ u hu) u hu (toCCHom_f_apply dZ ddZ u hu) i
    ((hmE (dd := ddZ) i).symm ((HomologicalComplex.homologyMap G i).hom x))
  rw [LinearEquiv.apply_symm_apply] at hn
  rw [hn, LinearEquiv.symm_apply_apply]
end glueM
end ArtinGaloisProofs.FiniteModelGluing
