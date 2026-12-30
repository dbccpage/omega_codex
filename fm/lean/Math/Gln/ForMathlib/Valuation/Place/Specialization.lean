import Gln.ForMathlib.CommutativeAlgebra.Localization.HomOn
import Gln.ForMathlib.CommutativeAlgebra.Localization.Specialization
import Gln.ForMathlib.Valuation.Polynomial.Basic

theorem IsAlgHomOn.specializesOver {R K F S ι : Type*} [CommRing R] [CommRing K]
    [CommRing F] [Algebra R K]
    [Algebra R F] [SetLike S K] [SubringClass S K] {A : S} {z : K → F}
    (h : IsAlgHomOn R z A) {x : ι → K}
    (hx : ∀ i, x i ∈ A) : SpecializesOver R x (z ∘ x) :=
  fun q zero ↦ by rw [Function.comp_def, ← h.map_aeval hx, zero, h.map_zero]

namespace FunctionField

structure PartialMap (K F : Type*) [Field K] where
  domain : Subring K
  toFun : K → F

structure Specialization (K F : Type*) [Field K] [Field F] extends PartialMap K F,
    IsRingHomOn toFun domain

namespace Specialization

variable {K F ι : Type*} [Field K] [Field F] {z : Specialization K F}

instance : CoeFun (Specialization K F) fun _ ↦ K → F := ⟨fun z ↦ z.toFun⟩

@[simp] theorem toFun_one : z 1 = 1 :=
  z.map_one

@[simp] theorem map_zero : z 0 = 0 :=
  z.toIsRingHomOn.map_zero

theorem map_aeval {x : ι → K} (hx : ∀ i, x i ∈ z.domain) (P : MvPolynomial ι ℤ) :
    z (MvPolynomial.aeval x P) = MvPolynomial.aeval (fun i ↦ z (x i)) P :=
  z.isAlgHomOn_int.map_aeval hx P

end Specialization

structure PlaceOver (k K S : Type*) [CommRing k] [Field K] [Field S] [Algebra k K]
    [Algebra k S] where
  ring : ValuationSubring K
  hom : ring →+* S
  hom_eq_zero : ∀ a : ring, hom a = 0 ↔ ring.valuation a < 1
  algebraMap_mem : ∀ c : k, algebraMap k K c ∈ ring
  hom_algebraMap : ∀ c : k, hom ⟨algebraMap k K c, algebraMap_mem c⟩ = algebraMap k S c

namespace PlaceOver

open MvPolynomial

variable {k K S : Type*} [CommRing k] [Field K] [Field S] [Algebra k K] [Algebra k S]
  (φ : PlaceOver k K S) {a b : K}

open Classical in
noncomputable def toSpecialization : Specialization K S where
  domain := φ.ring.toSubring
  toFun a := if ha : a ∈ φ.ring then φ.hom ⟨a, ha⟩ else 0
  toIsRingHomOn := .of_ringHom (A := φ.ring.toSubring) φ.hom fun a ↦ dif_pos a.2

@[simp] theorem mem_domain_toSpecialization : a ∈ φ.toSpecialization.domain ↔ a ∈ φ.ring := Iff.rfl

theorem toSpecialization_of_mem (ha : a ∈ φ.ring) :
    φ.toSpecialization a = φ.hom ⟨a, ha⟩ := dif_pos ha

theorem toSpecialization_coe (a : φ.ring) :
    φ.toSpecialization a = φ.hom a := φ.toSpecialization_of_mem a.2

@[simp] theorem toSpecialization_algebraMap (c : k) :
    φ.toSpecialization (algebraMap k K c) = algebraMap k S c := by
  rw [φ.toSpecialization_of_mem (φ.algebraMap_mem c), φ.hom_algebraMap]

theorem isAlgHomOn : IsAlgHomOn k φ.toSpecialization φ.ring :=
  ⟨.of_ringHom φ.hom φ.toSpecialization_coe, φ.algebraMap_mem, φ.toSpecialization_algebraMap⟩

theorem toSpecialization_eq_zero_iff (ha : a ∈ φ.ring) :
    φ.toSpecialization a = 0 ↔ φ.ring.valuation a < 1 := by
  rw [φ.toSpecialization_of_mem ha, φ.hom_eq_zero]

theorem valuation_eq_one_iff_toSpecialization_ne_zero (ha : a ∈ φ.ring) :
    φ.ring.valuation a = 1 ↔ φ.toSpecialization a ≠ 0 := by
  rw [Ne, φ.toSpecialization_eq_zero_iff ha, not_lt]
  exact (φ.ring.valuation_le_one ⟨a, ha⟩).ge_iff_eq.symm

variable {φ}

theorem mem_of_toSpecialization_ne_zero (ha : φ.toSpecialization a ≠ 0) : a ∈ φ.ring :=
  of_not_not fun pole ↦ ha (dif_neg pole)

theorem inv_mem (ha : φ.toSpecialization a ≠ 0) : a⁻¹ ∈ φ.ring := by
  have unit :=
    (φ.valuation_eq_one_iff_toSpecialization_ne_zero (mem_of_toSpecialization_ne_zero ha)).2 ha
  simp [← φ.ring.valuation_le_one_iff, unit]

theorem div_mem (ha : a ∈ φ.ring) (hb : φ.toSpecialization b ≠ 0) : a / b ∈ φ.ring := by
  rw [div_eq_mul_inv]
  exact mul_mem ha (inv_mem hb)

theorem toSpecialization_div (ha : a ∈ φ.ring) (hb : φ.toSpecialization b ≠ 0) :
    φ.toSpecialization (a / b) = φ.toSpecialization a / φ.toSpecialization b :=
  φ.toSpecialization.map_div ha (mem_of_toSpecialization_ne_zero hb) (inv_mem hb)

variable {R ι : Type*} [CommRing R] [Algebra R k] [Algebra R K] [IsScalarTower R k K] {x : ι → K}

theorem aeval_mem (hx : ∀ i, x i ∈ φ.ring) (p : MvPolynomial ι R) : aeval x p ∈ φ.ring :=
  aeval_map_algebraMap k x p ▸ φ.isAlgHomOn.aeval_mem hx _

theorem toSpecialization_aeval [Algebra R S] [IsScalarTower R k S] (hx : ∀ i, x i ∈ φ.ring)
    (p : MvPolynomial ι R) : φ.toSpecialization (aeval x p) = aeval (φ.toSpecialization ∘ x) p :=
  (φ.isAlgHomOn.restrictScalars R).map_aeval hx p

theorem specializesOver (hx : ∀ i, x i ∈ φ.ring) : SpecializesOver k x (φ.toSpecialization ∘ x) :=
  φ.isAlgHomOn.specializesOver hx

end PlaceOver

end FunctionField
