import Gln.ArtinConjecture.AllFields.EveryField.Compressions.FlatRibbon
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RibbonSmoothness.UniversalSolutionMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.Rat
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}

namespace Ctx
variable {X : Ctx W A}

theorem _root_.ArtinAllFieldsProofs.ThinOperatorProduct.comap_plainPrime_eq_hecke :
    (X.PlainLocus n b S).comap (plainDataHom (OO W) D n) = RankInduction₂.hecke (X.Y n b S) := by
  ext t
  change plainToLadder (OO W) D n (plainDataHom (OO W) D n t) ∈ X.Y n b S ↔ RankInduction₂.data (OO W) D.K n t ∈ X.Y n b S
  rw [← AlgHom.comp_apply, ArtinAllFieldsProofs.SmoothnessBaseChangeDescent.plainToLadder_comp_dataP]

abbrev _root_.ArtinAllFieldsProofs.ThinOperatorProduct.HeckePrimeUnderPlainImage (X' : Ctx W A) (n' b' : ℕ) (S' : D.K.Lev) : Ideal (𝕋 (OO W) D.K n') :=
  (X'.PlainLocus n' b' S').comap (plainDataHom (OO W) D n')
abbrev _root_.ArtinAllFieldsProofs.ThinOperatorProduct.Q (X' : Ctx W A) (n' b' : ℕ) (S' : D.K.Lev) := PlainUniversalRingEmpty (OO W) D n' ⧸ X'.PlainLocus n' b' S'
abbrev _root_.ArtinAllFieldsProofs.ThinOperatorProduct.K (X' : Ctx W A) (n' b' : ℕ) (S' : D.K.Lev) := FractionRing (ArtinAllFieldsProofs.ThinOperatorProduct.Q X' n' b' S')

open ArtinAllFieldsProofs.ThinOperatorProduct in
instance _root_.ArtinAllFieldsProofs.ThinOperatorProduct.heckePrime_isPrime [(X.PlainLocus n b S).IsPrime] : (HeckePrimeUnderPlainImage X n b S).IsPrime := Ideal.comap_isPrime _ _

open ArtinAllFieldsProofs.ThinOperatorProduct

def _root_.ArtinAllFieldsProofs.ThinOperatorProduct.heckeFunctionFieldMap (X : Ctx W A) (n b : ℕ) (S : D.K.Lev) [(X.PlainLocus n b S).IsPrime] : FractionRing (𝕋 (OO W) D.K n ⧸ HeckePrimeUnderPlainImage X n b S) →+* K X n b S :=
  IsFractionRing.lift (g := (algebraMap (Q X n b S) (K X n b S)).comp
    (Ideal.quotientMap (I := HeckePrimeUnderPlainImage X n b S) (X.PlainLocus n b S) (plainDataHom (OO W) D n).toRingHom fun _ h => h))
    ((IsFractionRing.injective (Q X n b S) (K X n b S)).comp (Ideal.quotientMap_injective' (H := fun _ h => h) fun _ h => h))

def _root_.ArtinAllFieldsProofs.ThinOperatorProduct.compressionResidueMap (γ : X.Gen n b m S) : Q X n b S →+* ResidueField γ.R :=
  Ideal.Quotient.lift (X.PlainLocus n b S) ((residue γ.R).comp γ.x) fun a ha => by
    rw [RingHom.comp_apply, residue_eq_zero_iff, ← Ideal.mem_comap, γ.pt]; exact ha

theorem _root_.ArtinAllFieldsProofs.ThinOperatorProduct.compressionResidueMap_mk (γ : X.Gen n b m S) (a : PlainUniversalRingEmpty (OO W) D n) :
    compressionResidueMap γ (Ideal.Quotient.mk (X.PlainLocus n b S) a) = residue γ.R (γ.x a) := rfl

theorem _root_.ArtinAllFieldsProofs.ThinOperatorProduct.compressionResidueMap_injective (γ : X.Gen n b m S) : Function.Injective (compressionResidueMap γ) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.Quotient.eq_zero_iff_mem]
  rw [compressionResidueMap_mk, residue_eq_zero_iff, ← Ideal.mem_comap, γ.pt] at hq
  exact hq

def _root_.ArtinAllFieldsProofs.ThinOperatorProduct.psi [(X.PlainLocus n b S).IsPrime] (γ : X.Gen n b m S) : K X n b S →+* ResidueField γ.R :=
  IsFractionRing.lift (compressionResidueMap_injective γ)

theorem _root_.ArtinAllFieldsProofs.ThinOperatorProduct.psi_mk [(X.PlainLocus n b S).IsPrime] (γ : X.Gen n b m S) (a : PlainUniversalRingEmpty (OO W) D n) :
    psi γ (algebraMap _ _ (Ideal.Quotient.mk (X.PlainLocus n b S) a)) = residue γ.R (γ.x a) := by
  rw [psi, IsFractionRing.lift_algebraMap]; rfl

theorem _root_.ArtinAllFieldsProofs.ThinOperatorProduct.phi_gen [(X.PlainLocus n b S).IsPrime] (γ : X.Gen n b m S) :
    ((psi γ).comp (heckeFunctionFieldMap X n b S)).comp (gen (HeckePrimeUnderPlainImage X n b S)) = (residue γ.R).comp (γ.x.comp (plainDataHom (OO W) D n).toRingHom) := by
  ext t
  change psi γ (heckeFunctionFieldMap X n b S (algebraMap _ _ (Ideal.Quotient.mk (HeckePrimeUnderPlainImage X n b S) t))) = residue γ.R (γ.x (plainDataHom (OO W) D n t))
  rw [heckeFunctionFieldMap, IsFractionRing.lift_algebraMap, RingHom.comp_apply]
  exact psi_mk γ _

theorem _root_.ArtinAllFieldsProofs.ThinOperatorProduct.res_val [(X.PlainLocus n b S).IsPrime]
    (huniq : ∀ {k : Type} [Field k] (φ : FractionRing (𝕋 (OO W) D.K n ⧸ HeckePrimeUnderPlainImage X n b S) →+* k) {val : X.Ops n S → k},
      (X.𝔱.fr n S).Has ((X.𝔱.fr n S).ord X.𝔱.𝔫) (φ.comp (gen (HeckePrimeUnderPlainImage X n b S))) val → val = φ ∘ (X.𝔱.fr n S).theta (HeckePrimeUnderPlainImage X n b S))
    (γ : X.Gen n b m S) : residue γ.R ∘ γ.val = ((psi γ).comp (heckeFunctionFieldMap X n b S)) ∘ (X.𝔱.fr n S).theta (HeckePrimeUnderPlainImage X n b S) := by
  apply huniq
  rw [phi_gen]
  exact γ.comp.ord

def _root_.ArtinAllFieldsProofs.ThinOperatorProduct.ThetaInFunctionField (X : Ctx W A) (n b : ℕ) (S : D.K.Lev) [(X.PlainLocus n b S).IsPrime] (θ : X.polys n S →+* FractionRing (𝕋 (OO W) D.K n ⧸ HeckePrimeUnderPlainImage X n b S)) :
    X.Poly n S →+* K X n b S :=
  MonoidAlgebra.liftNCRingHom ((algebraMap (Q X n b S) (K X n b S)).comp (Ideal.Quotient.mk (X.PlainLocus n b S)))
    ((heckeFunctionFieldMap X n b S).comp θ).toMonoidHom fun _ _ => Commute.all _ _

theorem _root_.ArtinAllFieldsProofs.ThinOperatorProduct.res_ev [(X.PlainLocus n b S).IsPrime]
    (huniq : ∀ {k : Type} [Field k] (φ : FractionRing (𝕋 (OO W) D.K n ⧸ HeckePrimeUnderPlainImage X n b S) →+* k) {val : X.Ops n S → k},
      (X.𝔱.fr n S).Has ((X.𝔱.fr n S).ord X.𝔱.𝔫) (φ.comp (gen (HeckePrimeUnderPlainImage X n b S))) val → val = φ ∘ (X.𝔱.fr n S).theta (HeckePrimeUnderPlainImage X n b S))
    (θ : X.polys n S →+* FractionRing (𝕋 (OO W) D.K n ⧸ HeckePrimeUnderPlainImage X n b S)) (hθ : ∀ T, θ T = (X.𝔱.fr n S).theta (HeckePrimeUnderPlainImage X n b S) T.1)
    (γ : X.Gen n b m S) (G : X.Poly n S) : residue γ.R (γ.ev G) = psi γ (ThetaInFunctionField X n b S θ G) := by
  have hv := res_val huniq γ
  change residue γ.R (G.coeff.sum fun T a => γ.x a * γ.val T.1) =
    psi γ (G.coeff.sum fun T a => (algebraMap (Q X n b S) (K X n b S)) (Ideal.Quotient.mk (X.PlainLocus n b S) a) * (heckeFunctionFieldMap X n b S) (θ T))
  rw [map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun T _ => ?_
  rw [map_mul, map_mul, psi_mk, hθ]
  congr 1
  exact congrFun hv T.1

end Ctx
end ArtinAllFields.EF.Rat
