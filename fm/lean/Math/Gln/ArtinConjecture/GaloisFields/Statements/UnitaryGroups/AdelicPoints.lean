import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.UGrp
open NumberField IsDedekindDomain
open scoped QuadraticAlgebra

abbrev Q (R : Type) [CommRing R] (a : R) : Type := QuadraticAlgebra R a 0

def quadraticRingMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : R) : Q R a →+* Q S (f a) where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

lemma quadraticRingMap_star {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : R) (z : Q R a) :
    quadraticRingMap f a (star z) = star (quadraticRingMap f a z) := by
  ext <;> simp [quadraticRingMap]

section topology
variable {R : Type} [CommRing R] [TopologicalSpace R] {a b : R}
instance instTopologicalSpaceQuadraticAlgebra : TopologicalSpace (QuadraticAlgebra R a b) := TopologicalSpace.induced (fun z => (z.re, z.im)) inferInstance
@[fun_prop] lemma continuous_re : Continuous fun z : QuadraticAlgebra R a b => z.re :=
  continuous_fst.comp (continuous_induced_dom : Continuous fun z : QuadraticAlgebra R a b => (z.re, z.im))
@[fun_prop] lemma continuous_im : Continuous fun z : QuadraticAlgebra R a b => z.im :=
  continuous_snd.comp (continuous_induced_dom : Continuous fun z : QuadraticAlgebra R a b => (z.re, z.im))
variable [IsTopologicalRing R]
instance instContinuousAddQuadraticAlgebra : ContinuousAdd (QuadraticAlgebra R a b) := ⟨continuous_induced_rng.2 (by
  show Continuous fun p : QuadraticAlgebra R a b × QuadraticAlgebra R a b => ((p.1 + p.2).re, (p.1 + p.2).im)
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; fun_prop)⟩
instance instContinuousMulQuadraticAlgebra : ContinuousMul (QuadraticAlgebra R a b) := ⟨continuous_induced_rng.2 (by
  show Continuous fun p : QuadraticAlgebra R a b × QuadraticAlgebra R a b => ((p.1 * p.2).re, (p.1 * p.2).im)
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; fun_prop)⟩
instance instContinuousNegQuadraticAlgebra : ContinuousNeg (QuadraticAlgebra R a b) := ⟨continuous_induced_rng.2 (by
  show Continuous fun z : QuadraticAlgebra R a b => ((-z).re, (-z).im)
  simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]; fun_prop)⟩
instance instIsTopologicalRingQuadraticAlgebra : IsTopologicalRing (QuadraticAlgebra R a b) := {}
end topology

variable {n : Type} [Fintype n] [DecidableEq n]

def G {R : Type} [CommRing R] (a : R) (H : Matrix n n (Q R a)) : Subgroup (GL n (Q R a)) where
  carrier := {g | star (g : Matrix n n (Q R a)) * H * g = H}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_setOf_eq, Units.val_mul, star_mul] at hg hh ⊢
    calc star (h : Matrix n n (Q R a)) * star (g : Matrix n n (Q R a)) * H * (↑g * ↑h)
        = star (h : Matrix n n (Q R a)) * (star (g : Matrix n n (Q R a)) * H * ↑g) * ↑h := by
          simp only [Matrix.mul_assoc]
      _ = H := by rw [hg, hh]
  inv_mem' := by
    intro g hg
    simp only [Set.mem_setOf_eq] at hg ⊢
    have e1 : star ((g⁻¹ : GL n (Q R a)) : Matrix n n (Q R a)) * star (g : Matrix n n (Q R a)) = 1 := by
      rw [← star_mul, Units.mul_inv, star_one]
    calc star ((g⁻¹ : GL n (Q R a)) : Matrix n n (Q R a)) * H * ((g⁻¹ : GL n (Q R a)) : Matrix n n (Q R a))
        = star ((g⁻¹ : GL n (Q R a)) : Matrix n n (Q R a)) * (star (g : Matrix n n (Q R a)) * H * ↑g) *
            ((g⁻¹ : GL n (Q R a)) : Matrix n n (Q R a)) := by rw [hg]
      _ = (star ((g⁻¹ : GL n (Q R a)) : Matrix n n (Q R a)) * star (g : Matrix n n (Q R a))) * H *
            ((g : Matrix n n (Q R a)) * ((g⁻¹ : GL n (Q R a)) : Matrix n n (Q R a))) := by
          simp only [Matrix.mul_assoc]
      _ = H := by rw [e1, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

def unitaryGroupMap₂ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : R) (H : Matrix n n (Q R a)) :
    G a H →* G (f a) (H.map (quadraticRingMap f a)) where
  toFun g := ⟨Units.map (quadraticRingMap f a).mapMatrix.toMonoidHom (g : GL n (Q R a)), by
    have hg := g.2
    simp only [G, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_setOf_eq] at hg ⊢
    have hs : Function.Semiconj (quadraticRingMap f a) star star := fun z => quadraticRingMap_star f a z
    simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe, RingHom.mapMatrix_apply,
      Matrix.star_eq_conjTranspose] at hg ⊢
    rw [← Matrix.conjTranspose_map _ hs, ← Matrix.map_mul, ← Matrix.map_mul, hg]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp)

structure Datum (Kp : Type) [Field Kp] [NumberField Kp] (n : Type) [Fintype n] [DecidableEq n] where
  d : Kp
  nonsq : ∀ x : Kp, x * x ≠ d
  H : Matrix n n (Q Kp d)
  herm : star H = H
  det : IsUnit H.det

variable {Kp : Type} [Field Kp] [NumberField Kp] (D : Datum Kp n)

abbrev A (Kp : Type) [Field Kp] [NumberField Kp] : Type := AdeleRing (𝓞 Kp) Kp

abbrev UnitaryRationalPoints₃ : Subgroup (GL n (Q Kp D.d)) := G D.d D.H
abbrev UnitaryAdelicPoints₂ : Subgroup (GL n (Q (A Kp) (algebraMap Kp (A Kp) D.d))) :=
  G (algebraMap Kp (A Kp) D.d) (D.H.map (quadraticRingMap (algebraMap Kp (A Kp)) D.d))

def rat : UnitaryRationalPoints₃ D →* UnitaryAdelicPoints₂ D := unitaryGroupMap₂ (algebraMap Kp (A Kp)) D.d D.H

abbrev Kv (v : HeightOneSpectrum (𝓞 Kp)) : Type := v.adicCompletion Kp
def pv (v : HeightOneSpectrum (𝓞 Kp)) : A Kp →+* Kv v :=
  (RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)

abbrev UnitaryLocalPoints (v : HeightOneSpectrum (𝓞 Kp)) :=
  G (pv v (algebraMap Kp (A Kp) D.d)) ((D.H.map (quadraticRingMap (algebraMap Kp (A Kp)) D.d)).map (quadraticRingMap (pv v) _))
def loc (v : HeightOneSpectrum (𝓞 Kp)) : UnitaryAdelicPoints₂ D →* UnitaryLocalPoints D v := unitaryGroupMap₂ (pv v) _ _

def infiniteAdeleProj : A Kp →+* InfiniteAdeleRing Kp := RingHom.fst _ _
abbrev UnitaryArchimedeanPoints := G (infiniteAdeleProj (algebraMap Kp (A Kp) D.d)) ((D.H.map (quadraticRingMap (algebraMap Kp (A Kp)) D.d)).map (quadraticRingMap infiniteAdeleProj _))
def locInf : UnitaryAdelicPoints₂ D →* UnitaryArchimedeanPoints D := unitaryGroupMap₂ infiniteAdeleProj _ _

def ent (v : HeightOneSpectrum (𝓞 Kp)) (g : UnitaryLocalPoints D v) (i j : n) : Q (Kv v) (pv v (algebraMap Kp (A Kp) D.d)) :=
  ((g : GL n (Q (Kv v) (pv v (algebraMap Kp (A Kp) D.d)))) : Matrix n n _) i j

def IsIntegralQuadratic (v : HeightOneSpectrum (𝓞 Kp)) (z : Q (Kv v) (pv v (algebraMap Kp (A Kp) D.d))) : Prop :=
  2 * z.re ∈ v.adicCompletionIntegers Kp ∧
    z.re * z.re - pv v (algebraMap Kp (A Kp) D.d) * z.im * z.im ∈ v.adicCompletionIntegers Kp

def IsIntegralUnitaryPoint (v : HeightOneSpectrum (𝓞 Kp)) (g : UnitaryLocalPoints D v) : Prop :=
  ∀ i j, IsIntegralQuadratic D v (ent D v g i j) ∧ IsIntegralQuadratic D v (ent D v g⁻¹ i j)

structure Ext (K : Type) [Field K] [NumberField K] [Algebra Kp K] where
  δ : K
  sq : δ * δ = algebraMap Kp K D.d
  deg : Module.finrank Kp K = 2
  c : K ≃ₐ[Kp] K
  cδ : c δ = -δ

def Ext.toK {K : Type} [Field K] [NumberField K] [Algebra Kp K] (E : Ext D K) (z : Q Kp D.d) : K :=
  algebraMap Kp K z.re + algebraMap Kp K z.im * E.δ

end ArtinGalois.UGrp
