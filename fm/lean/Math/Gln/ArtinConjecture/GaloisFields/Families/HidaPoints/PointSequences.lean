import Gln.ArtinConjecture.GaloisFields.Families.HidaPoints.UnderlyingPoint
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.IwasawaFiniteOrderFactorization
open ArtinSoluble ArtinSoluble.Iwasawa ArtinGalois.Fam Filter
open DworkFamily.St (Ql)
open scoped TensorProduct

set_option maxHeartbeats 800000
section seq
variable {B : Base} {D : Datum B} {c : Coef B} {b : FiniteOrderDiamondBase D c}

theorem bar_ex {T : Type} [CommRing T] (Zo : Over b T) (f : WeightIwasawaAlgebra D b.c' →+* Ql B.p) :
    ∃ g : Zo.bar →+* Ql B.p, g.comp Zo.bB = f := by
  haveI : Module.Finite (WeightIwasawaAlgebra D b.c') Zo.Z := Zo.fin
  obtain ⟨g1, h1⟩ := exists_lift_integral (R := WeightIwasawaAlgebra D b.c') (S := Zo.Z) Zo.inj f
  have hinj : Function.Injective (algebraMap Zo.Z Zo.bar) := fun u v h => by
    have := congrArg (fun w : Zo.bar => (w : FractionRing Zo.Z)) h
    exact IsFractionRing.injective Zo.Z (FractionRing Zo.Z) this
  obtain ⟨g2, h2⟩ := exists_lift_integral (R := Zo.Z) (S := Zo.bar) hinj g1
  refine ⟨g2, ?_⟩
  rw [Over.bB, ← RingHom.comp_assoc, h2, h1]

def tensorPt {R A' B' C : Type} [CommRing R] [CommRing A'] [CommRing B'] [CommRing C] [Algebra R A'] [Algebra R B']
    (f : A' →+* C) (g : B' →+* C) (h : ∀ r, f (algebraMap R A' r) = g (algebraMap R B' r)) : A' ⊗[R] B' →+* C :=
  letI : Algebra R C := (f.comp (algebraMap R A')).toAlgebra
  (Algebra.TensorProduct.lift ({ toRingHom := f, commutes' := fun _ => rfl } : A' →ₐ[R] C)
    ({ toRingHom := g, commutes' := fun r => (h r).symm } : B' →ₐ[R] C) fun _ _ => Commute.all _ _).toRingHom

theorem tensorPt_left {R A' B' C : Type} [CommRing R] [CommRing A'] [CommRing B'] [CommRing C] [Algebra R A']
    [Algebra R B'] (f : A' →+* C) (g : B' →+* C) (h) (a : A') :
    tensorPt (R := R) f g h (Algebra.TensorProduct.includeLeftRingHom a) = f a := by
  letI : Algebra R C := (f.comp (algebraMap R A')).toAlgebra
  simp [tensorPt, Algebra.TensorProduct.lift_tmul]

theorem tensorPt_right {R A' B' C : Type} [CommRing R] [CommRing A'] [CommRing B'] [CommRing C] [Algebra R A']
    [Algebra R B'] (f : A' →+* C) (g : B' →+* C) (h) (u : B') :
    tensorPt (R := R) f g h (Algebra.TensorProduct.includeRight u) = g u := by
  letI : Algebra R C := (f.comp (algebraMap R A')).toAlgebra
  simp [tensorPt, Algebra.TensorProduct.lift_tmul]

def Ypt {T : Type} [CommRing T] (Zo : Over b T) (yo : Zo.bar →+* Ql B.p) (ev : Iwasawa b.c'.Br (WeightGroup D) →+* ℂ_[B.p])
    (hcomp : ∀ s, ev (mapCoeff (WeightGroup D) (integersToCompletedUnramified b.c') s) = algebraMap (Ql B.p) ℂ_[B.p] (yo (Zo.bB s))) :
    Zo.ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p] :=
  tensorPt (R := WeightIwasawaAlgebra D b.c') (A' := Via Zo.bB) (B' := Via (S := WeightIwasawaAlgebra D b.c') (mapCoeff (WeightGroup D) (integersToCompletedUnramified b.c')))
    ((algebraMap (Ql B.p) ℂ_[B.p]).comp (show Via Zo.bB →+* Ql B.p from yo))
    (show Via (S := WeightIwasawaAlgebra D b.c') (mapCoeff (WeightGroup D) (integersToCompletedUnramified b.c')) →+* ℂ_[B.p] from ev) fun s => (hcomp s).symm

theorem extendedPoint_includeLeft {T : Type} [CommRing T] (Zo : Over b T) (yo : Zo.bar →+* Ql B.p)
    (ev : Iwasawa b.c'.Br (WeightGroup D) →+* ℂ_[B.p]) (hcomp) (e : Zo.bar) :
    Ypt Zo yo ev hcomp (Zo.eL _ e) = algebraMap (Ql B.p) ℂ_[B.p] (yo e) :=
  tensorPt_left (R := WeightIwasawaAlgebra D b.c') (A' := Via Zo.bB) (B' := Via (S := WeightIwasawaAlgebra D b.c') (mapCoeff (WeightGroup D) (integersToCompletedUnramified b.c'))) _ _ _ e

theorem extendedPoint_includeRight {T : Type} [CommRing T] (Zo : Over b T) (yo : Zo.bar →+* Ql B.p)
    (ev : Iwasawa b.c'.Br (WeightGroup D) →+* ℂ_[B.p]) (hcomp) (u : Iwasawa b.c'.Br (WeightGroup D)) :
    Ypt Zo yo ev hcomp (Zo.eR _ u) = ev u :=
  tensorPt_right (R := WeightIwasawaAlgebra D b.c') (A' := Via Zo.bB) (B' := Via (S := WeightIwasawaAlgebra D b.c') (mapCoeff (WeightGroup D) (integersToCompletedUnramified b.c'))) _ _ _ u
end seq
end ArtinGaloisProofs.IwasawaFiniteOrderFactorization
