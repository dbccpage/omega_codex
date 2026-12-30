import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace PadicSections
namespace G
namespace InducedFractionFieldAut

variable {R : Type} [CommRing R] [IsDomain R]

def sig (ga : R ≃+* R) : FractionRing R ≃+* FractionRing R :=
  IsFractionRing.ringEquivOfRingEquiv ga

theorem sig_alg (ga : R ≃+* R) (r : R) :
    sig ga (algebraMap R (FractionRing R) r) = algebraMap R (FractionRing R) (ga r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap ga r

theorem sig_pow (ga : R ≃+* R) (n : ℕ) : sig ga ^ n = sig (ga ^ n) := by
  have := map_pow (IsFractionRing.ringEquivOfRingEquivHom R (FractionRing R)) ga n
  simpa [sig] using this.symm

theorem sig_pow_eq_one (ga : R ≃+* R) {n : ℕ} (h : ga ^ n = 1) : sig ga ^ n = 1 := by
  rw [sig_pow, h]
  exact map_one (IsFractionRing.ringEquivOfRingEquivHom R (FractionRing R))

abbrev FractionFieldCyclicGroup (ga : R ≃+* R) : Subgroup (FractionRing R ≃+* FractionRing R) :=
  Subgroup.zpowers (sig ga)

theorem finite_generatedGroup_of_pow_eq_one (ga : R ≃+* R) {n : ℕ} (hn : 1 ≤ n) (h : ga ^ n = 1) : Finite (FractionFieldCyclicGroup ga) := by
  have ho : IsOfFinOrder (sig ga) := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, sig_pow_eq_one ga h⟩
  exact ho.finite_zpowers

abbrev FractionFieldFixedSubfield (ga : R ≃+* R) : Subfield (FractionRing R) := FixedPoints.subfield (FractionFieldCyclicGroup ga) (FractionRing R)

def fixedFieldGeneratorAut (ga : R ≃+* R) : FractionRing R ≃ₐ[FractionFieldFixedSubfield ga] FractionRing R :=
  MulSemiringAction.toAlgEquiv (FractionFieldFixedSubfield ga) (FractionRing R) (⟨sig ga, Subgroup.mem_zpowers _⟩ : FractionFieldCyclicGroup ga)

theorem fixedFieldGeneratorAut_apply (ga : R ≃+* R) (x : FractionRing R) : fixedFieldGeneratorAut ga x = sig ga x := rfl

example (ga : R ≃+* R) {n : ℕ} (hn : 1 ≤ n) (h : ga ^ n = 1) :
    FiniteDimensional (FractionFieldFixedSubfield ga) (FractionRing R) ∧ IsGalois (FractionFieldFixedSubfield ga) (FractionRing R) := by
  haveI := finite_generatedGroup_of_pow_eq_one ga hn h
  exact ⟨inferInstance, inferInstance⟩

end InducedFractionFieldAut
end G
end PadicSections
