import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.MatrixComplexes.GluingPart01
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelGluing
open ArtinGalois.Fam
section glueP
variable {R R' : Type} [CommRing R] [CommRing R'] (e : R ≃+* R') {rankAtPoint rkZ : ℕ → ℕ}
  {dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) R} {ddY : ∀ i, dY (i + 1) * dY i = 0}
  {dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) R} {ddZ : ∀ i, dZ (i + 1) * dZ i = 0}
  {X : CochainComplex (ModuleCat R) ℕ}

theorem glueP (f : toCC rankAtPoint dY ddY ⟶ X) (G : X ⟶ toCC rkZ dZ ddZ)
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
    (hGT : ∀ t, Nonempty (Homotopy (opX t ≫ G) (G ≫ toCCHom rkZ dZ ddZ (tZ t) (htZ t))))
    (dY' : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) R') (dZ' : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) R')
    (uZ' : ι → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) R') (nZ' : κ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) R')
    (tY' : τ → ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rankAtPoint i)) R') (tZ' : τ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) R')
    (huZ' : ∀ j, IsCM dZ' dZ' (uZ' j)) (hnZ' : ∀ k, IsCM dZ' dZ' (nZ' k))
    (hdY : ∀ i, (dY i).map (e : R →+* R') = dY' i) (hdZ : ∀ i, (dZ i).map (e : R →+* R') = dZ' i)
    (huE : ∀ j i, (uZ j i).map (e : R →+* R') = uZ' j i) (hnE : ∀ k i, (nZ k i).map (e : R →+* R') = nZ' k i)
    (htYE : ∀ t i, (tY t i).map (e : R →+* R') = tY' t i) (htZE : ∀ t i, (tZ t i).map (e : R →+* R') = tZ' t i) :
    ∃ (F : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R') (hF : IsCM dY' dZ' F),
      (∀ i, Function.Injective (cohomologyMapOfChainMap hF i) ∧
        LinearMap.range (cohomologyMapOfChainMap hF i) = (⨅ j, fittingInvertiblePart (cohomologyMapOfChainMap (huZ' j) i)) ⊓ ⨅ k, fittingNilpotentPart (cohomologyMapOfChainMap (hnZ' k) i)) ∧
      ∀ t, MatrixFamiliesHomotopic dY' dZ' (fun i => F i * tY' t i) (fun i => tZ' t i * F i) := by
  obtain rfl : dY' = fun i => (dY i).map (e : R →+* R') := funext fun i => (hdY i).symm
  obtain rfl : dZ' = fun i => (dZ i).map (e : R →+* R') := funext fun i => (hdZ i).symm
  obtain rfl : uZ' = fun j i => (uZ j i).map (e : R →+* R') := funext fun j => funext fun i => (huE j i).symm
  obtain rfl : nZ' = fun k i => (nZ k i).map (e : R →+* R') := funext fun k => funext fun i => (hnE k i).symm
  obtain rfl : tY' = fun t i => (tY t i).map (e : R →+* R') := funext fun t => funext fun i => (htYE t i).symm
  obtain rfl : tZ' = fun t i => (tZ t i).map (e : R →+* R') := funext fun t => funext fun i => (htZE t i).symm
  exact glueM e f G hG uZ nZ huZ hnZ tY htY tZ htZ Uops Nops opX hf1 hf2 hGU hGN hGT
end glueP
end ArtinGaloisProofs.FiniteModelGluing
