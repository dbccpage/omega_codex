import Gln.ArtinConjecture.AllFields.EveryField.Compressions.FlatRibbon
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ThinOperatorCompression.UniversalSolutionMap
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

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.comap_plainPrime_eq_hecke_ideal :
    (X.PlainLocus n b S).comap (plainDataHom (OO W) D n) = RankInduction₂.hecke (X.Y n b S) := by
  ext t
  change plainToLadder (OO W) D n (plainDataHom (OO W) D n t) ∈ X.Y n b S ↔ RankInduction₂.data (OO W) D.K n t ∈ X.Y n b S
  rw [← AlgHom.comp_apply, ArtinAllFieldsProofs.ThinOperatorCompressionProduct.UniversalSolutionMap.plainToLadder_comp_dataP]

abbrev _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.CompressionHeckePrime (X' : Ctx W A) (n' b' : ℕ) (S' : D.K.Lev) : Ideal (𝕋 (OO W) D.K n') :=
  (X'.PlainLocus n' b' S').comap (plainDataHom (OO W) D n')
abbrev _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.Q (X' : Ctx W A) (n' b' : ℕ) (S' : D.K.Lev) := PlainUniversalRingEmpty (OO W) D n' ⧸ X'.PlainLocus n' b' S'
abbrev _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.K (X' : Ctx W A) (n' b' : ℕ) (S' : D.K.Lev) := FractionRing (ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.Q X' n' b' S')

open ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA in
instance _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.heckePrime_isPrime [(X.PlainLocus n b S).IsPrime] : (CompressionHeckePrime X n b S).IsPrime := Ideal.comap_isPrime _ _

open ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA

def _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.compressionFunctionFieldMap (X : Ctx W A) (n b : ℕ) (S : D.K.Lev) [(X.PlainLocus n b S).IsPrime] : FractionRing (𝕋 (OO W) D.K n ⧸ CompressionHeckePrime X n b S) →+* K X n b S :=
  IsFractionRing.lift (g := (algebraMap (Q X n b S) (K X n b S)).comp
    (Ideal.quotientMap (I := CompressionHeckePrime X n b S) (X.PlainLocus n b S) (plainDataHom (OO W) D n).toRingHom fun _ h => h))
    ((IsFractionRing.injective (Q X n b S) (K X n b S)).comp (Ideal.quotientMap_injective' (H := fun _ h => h) fun _ h => h))

def _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.plainImageResidueMap (γ : X.Gen n b m S) : Q X n b S →+* ResidueField γ.R :=
  Ideal.Quotient.lift (X.PlainLocus n b S) ((residue γ.R).comp γ.x) fun a ha => by
    rw [RingHom.comp_apply, residue_eq_zero_iff, ← Ideal.mem_comap, γ.pt]; exact ha

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.plainImageResidueMap_mk (γ : X.Gen n b m S) (a : PlainUniversalRingEmpty (OO W) D n) :
    plainImageResidueMap γ (Ideal.Quotient.mk (X.PlainLocus n b S) a) = residue γ.R (γ.x a) := rfl

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.plainImageResidueMap_injective (γ : X.Gen n b m S) : Function.Injective (plainImageResidueMap γ) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.Quotient.eq_zero_iff_mem]
  rw [plainImageResidueMap_mk, residue_eq_zero_iff, ← Ideal.mem_comap, γ.pt] at hq
  exact hq

def _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.psi [(X.PlainLocus n b S).IsPrime] (γ : X.Gen n b m S) : K X n b S →+* ResidueField γ.R :=
  IsFractionRing.lift (plainImageResidueMap_injective γ)

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.psi_mk [(X.PlainLocus n b S).IsPrime] (γ : X.Gen n b m S) (a : PlainUniversalRingEmpty (OO W) D n) :
    psi γ (algebraMap _ _ (Ideal.Quotient.mk (X.PlainLocus n b S) a)) = residue γ.R (γ.x a) := by
  rw [psi, IsFractionRing.lift_algebraMap]; rfl

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.phi_gen [(X.PlainLocus n b S).IsPrime] (γ : X.Gen n b m S) :
    ((psi γ).comp (compressionFunctionFieldMap X n b S)).comp (gen (CompressionHeckePrime X n b S)) = (residue γ.R).comp (γ.x.comp (plainDataHom (OO W) D n).toRingHom) := by
  ext t
  change psi γ (compressionFunctionFieldMap X n b S (algebraMap _ _ (Ideal.Quotient.mk (CompressionHeckePrime X n b S) t))) = residue γ.R (γ.x (plainDataHom (OO W) D n t))
  rw [compressionFunctionFieldMap, IsFractionRing.lift_algebraMap, RingHom.comp_apply]
  exact psi_mk γ _

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.res_val [(X.PlainLocus n b S).IsPrime]
    (huniq : ∀ {k : Type} [Field k] (φ : FractionRing (𝕋 (OO W) D.K n ⧸ CompressionHeckePrime X n b S) →+* k) {val : X.Ops n S → k},
      (X.𝔱.fr n S).Has ((X.𝔱.fr n S).ord X.𝔱.𝔫) (φ.comp (gen (CompressionHeckePrime X n b S))) val → val = φ ∘ (X.𝔱.fr n S).theta (CompressionHeckePrime X n b S))
    (γ : X.Gen n b m S) : residue γ.R ∘ γ.val = ((psi γ).comp (compressionFunctionFieldMap X n b S)) ∘ (X.𝔱.fr n S).theta (CompressionHeckePrime X n b S) := by
  apply huniq
  rw [phi_gen]
  exact γ.comp.ord

def _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.CompressionThetaInFunctionField (X : Ctx W A) (n b : ℕ) (S : D.K.Lev) [(X.PlainLocus n b S).IsPrime] (θ : X.polys n S →+* FractionRing (𝕋 (OO W) D.K n ⧸ CompressionHeckePrime X n b S)) :
    X.Poly n S →+* K X n b S :=
  MonoidAlgebra.liftNCRingHom ((algebraMap (Q X n b S) (K X n b S)).comp (Ideal.Quotient.mk (X.PlainLocus n b S)))
    ((compressionFunctionFieldMap X n b S).comp θ).toMonoidHom fun _ _ => Commute.all _ _

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.res_ev [(X.PlainLocus n b S).IsPrime]
    (huniq : ∀ {k : Type} [Field k] (φ : FractionRing (𝕋 (OO W) D.K n ⧸ CompressionHeckePrime X n b S) →+* k) {val : X.Ops n S → k},
      (X.𝔱.fr n S).Has ((X.𝔱.fr n S).ord X.𝔱.𝔫) (φ.comp (gen (CompressionHeckePrime X n b S))) val → val = φ ∘ (X.𝔱.fr n S).theta (CompressionHeckePrime X n b S))
    (θ : X.polys n S →+* FractionRing (𝕋 (OO W) D.K n ⧸ CompressionHeckePrime X n b S)) (hθ : ∀ T, θ T = (X.𝔱.fr n S).theta (CompressionHeckePrime X n b S) T.1)
    (γ : X.Gen n b m S) (G : X.Poly n S) : residue γ.R (γ.ev G) = psi γ (CompressionThetaInFunctionField X n b S θ G) := by
  have hv := res_val huniq γ
  change residue γ.R (G.coeff.sum fun T a => γ.x a * γ.val T.1) =
    psi γ (G.coeff.sum fun T a => (algebraMap (Q X n b S) (K X n b S)) (Ideal.Quotient.mk (X.PlainLocus n b S) a) * (compressionFunctionFieldMap X n b S) (θ T))
  rw [map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun T _ => ?_
  rw [map_mul, map_mul, psi_mk, hθ]
  congr 1
  exact congrFun hv T.1

end Ctx
end ArtinAllFields.EF.Rat
