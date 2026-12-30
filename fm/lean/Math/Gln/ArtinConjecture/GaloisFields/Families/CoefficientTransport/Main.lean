import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LevelZeroFibre
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientTransport.GroupCohomologyNaturality
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientTransportComplex
open ArtinGalois.Fam
open DworkFamily.St (Ql)

lemma map_finsum_mem_inj {α X Y : Type} [AddCommMonoid X] [AddCommMonoid Y] (e : X →+ Y)
    (he : Function.Injective e) (s : Set α) (F : α → X) :
    e (∑ᶠ h ∈ s, F h) = ∑ᶠ h ∈ s, e (F h) := by
  rw [e.map_finsum_of_injective he]
  congr 1
  funext h
  rw [e.map_finsum_of_injective he]

section jt
variable {B : Base} (D : Datum B) {V Vp : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Vp]
  [Module (Ql B.p) Vp] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρ : Representation (Ql B.p) (GL (Fin D.N) D.K) Vp)
  (e : Vp →ₛₗ[(B.iC : Ql B.p →+* ℂ)] V) (U : Subgroup (FiniteAdelicGL₁₁ D))

def fmap : LevelInvariantFunctions₂ D (R := Ql B.p) (M := Vp) U →ₛₗ[(B.iC : Ql B.p →+* ℂ)] LevelInvariantFunctions₂ D (R := ℂ) (M := V) U where
  toFun x := ⟨fun g => e (x.1 g), fun u hu g => by simp only [x.2 u hu g]⟩
  map_add' a b := Subtype.ext (funext fun _ => map_add e _ _)
  map_smul' r a := Subtype.ext (funext fun _ => map_smulₛₗ e _ _)

lemma fmap_val (x : LevelInvariantFunctions₂ D (R := Ql B.p) (M := Vp) U) (g : FiniteAdelicGL₁₁ D) : (fmap D e U x).1 g = e (x.1 g) := rfl

lemma fmap_rho (he : ∀ γ v, e (ρ γ v) = σ γ (e v)) (γ : GL (Fin D.N) D.K) (x : LevelInvariantFunctions₂ D (R := Ql B.p) (M := Vp) U) :
    fmap D e U (DiagonalInvariantFunctionsRep D U ρ γ x) = DiagonalInvariantFunctionsRep D U σ γ (fmap D e U x) :=
  Subtype.ext (funext fun g => he γ _)

lemma fmap_injective (hb : Function.Bijective e) : Function.Injective (fmap D e U) := by
  intro a b h
  exact Subtype.ext (funext fun g => hb.1 (congrArg (fun y : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U => y.1 g) h))

def finv (hb : Function.Bijective e) (y : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) : LevelInvariantFunctions₂ D (R := Ql B.p) (M := Vp) U :=
  ⟨fun g => Function.surjInv hb.2 (y.1 g), fun u hu g => by simp only [y.2 u hu g]⟩

lemma coefficientMap_inverse (hb : Function.Bijective e) (y : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) : fmap D e U (finv D e U hb y) = y :=
  Subtype.ext (funext fun g => Function.surjInv_eq hb.2 (y.1 g))

lemma fmap_surjective (hb : Function.Bijective e) : Function.Surjective (fmap D e U) :=
  fun y => ⟨finv D e U hb y, coefficientMap_inverse D e U hb y⟩

variable (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ))

def TransportedEndomorphism (hb : Function.Bijective e) :
    LevelInvariantFunctions₂ D (R := Ql B.p) (M := Vp) U →ₗ[Ql B.p] LevelInvariantFunctions₂ D (R := Ql B.p) (M := Vp) U where
  toFun x := finv D e U hb (φ.hom (fmap D e U x))
  map_add' a b := by
    apply fmap_injective D e U hb
    rw [coefficientMap_inverse, map_add (fmap D e U) a b, map_add (fmap D e U), coefficientMap_inverse, coefficientMap_inverse]
    exact map_add φ.hom.toLinearMap _ _
  map_smul' r a := by
    apply fmap_injective D e U hb
    rw [RingHom.id_apply, coefficientMap_inverse, map_smulₛₗ (fmap D e U) r a, map_smulₛₗ (fmap D e U), coefficientMap_inverse]
    exact map_smul φ.hom.toLinearMap _ _

lemma fmap_Lp (hb : Function.Bijective e) (x : LevelInvariantFunctions₂ D (R := Ql B.p) (M := Vp) U) :
    fmap D e U (TransportedEndomorphism D σ e U φ hb x) = φ.hom (fmap D e U x) := coefficientMap_inverse D e U hb _

def padicHeckeOperator (hb : Function.Bijective e) (he : ∀ γ v, e (ρ γ v) = σ γ (e v)) :
    Rep.of (DiagonalInvariantFunctionsRep D U ρ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U ρ) :=
  Rep.ofHom ⟨TransportedEndomorphism D σ e U φ hb, fun γ => LinearMap.ext fun x => by
    apply fmap_injective D e U hb
    show fmap D e U (TransportedEndomorphism D σ e U φ hb (DiagonalInvariantFunctionsRep D U ρ γ x)) = fmap D e U (DiagonalInvariantFunctionsRep D U ρ γ (TransportedEndomorphism D σ e U φ hb x))
    rw [fmap_Lp, fmap_rho D σ ρ e U he, fmap_rho D σ ρ e U he, fmap_Lp]
    exact Rep.hom_comm_apply φ γ _⟩

lemma padicHeckeOperator_apply (hb : Function.Bijective e) (he : ∀ γ v, e (ρ γ v) = σ γ (e v))
    (x : LevelInvariantFunctions₂ D (R := Ql B.p) (M := Vp) U) : (padicHeckeOperator D σ ρ e U φ hb he).hom x = TransportedEndomorphism D σ e U φ hb x := rfl

lemma isDoubleCosetHeckeOperator_padicHeckeOperator (hb : Function.Bijective e) (he : ∀ γ v, e (ρ γ v) = σ γ (e v)) (t : FiniteAdelicGL₁₁ D)
    (hk : ArtinGalois.CohomologicalHeckeSystems.IsDoubleCosetHeckeOperator₃ D U σ t φ) : IsDoubleCosetHeckeOperator D U ρ t (padicHeckeOperator D σ ρ e U φ hb he) := by
  intro x g
  apply hb.1
  rw [padicHeckeOperator_apply, ← fmap_val D e U, fmap_Lp, hk (fmap D e U x) g]
  exact (map_finsum_mem_inj e.toAddMonoidHom hb.1 _ _).symm
end jt
end ArtinGaloisProofs.CoefficientTransportComplex

theorem ArtinGalois.Fam.cTransc_holds : ArtinGalois.Fam.CTransc := by
  unfold ArtinGalois.Fam.CTransc
  intro B D V Vp _ _ _ _ σ ρ e hb he U i
  refine ⟨ArtinGaloisProofs.CoefficientTransportComplex.E (B.iC : DworkFamily.St.Ql B.p →+* ℂ) (ArtinGaloisProofs.CoefficientTransportComplex.fmap D e U)
    (ArtinGaloisProofs.CoefficientTransportComplex.fmap_rho D σ ρ e U he) i,
    ArtinGaloisProofs.CoefficientTransportComplex.E_injective _ _ _ (ArtinGaloisProofs.CoefficientTransportComplex.fmap_injective D e U hb)
      (ArtinGaloisProofs.CoefficientTransportComplex.fmap_surjective D e U hb) i, ?_⟩
  intro t φ hk
  refine ⟨ArtinGaloisProofs.CoefficientTransportComplex.padicHeckeOperator D σ ρ e U φ hb he, ArtinGaloisProofs.CoefficientTransportComplex.isDoubleCosetHeckeOperator_padicHeckeOperator D σ ρ e U φ hb he t hk, fun z => ?_⟩
  exact ArtinGaloisProofs.CoefficientTransportComplex.E_nat _ _ _ i _ φ (fun a => (ArtinGaloisProofs.CoefficientTransportComplex.fmap_Lp D σ e U φ hb a).symm) z
