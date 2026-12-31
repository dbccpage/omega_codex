import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.RadicalExtension

noncomputable section

namespace PadicSections
namespace G

theorem valuation_lt_one_iff_inv_notMem_of_ne_zero {K : Type} [Field K] (V : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    V.valuation x < 1 ↔ x⁻¹ ∉ V := by
  rw [← V.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]

section

variable {F F' : Type} [Field F] [Field F'] [Algebra F F'] {A : ValuationSubring F}
  {B : ValuationSubring F'}

theorem algebraMap_mem_iff_of_comap_eq (hB : B.comap (algebraMap F F') = A) (a : F) :
    algebraMap F F' a ∈ B ↔ a ∈ A := by
  rw [← hB]; rfl

theorem valuation_algebraMap_lt_one_iff_of_comap_eq₂ (hB : B.comap (algebraMap F F') = A) (x : F) :
    B.valuation (algebraMap F F' x) < 1 ↔ A.valuation x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [valuation_lt_one_iff_inv_notMem_of_ne_zero A hx, valuation_lt_one_iff_inv_notMem_of_ne_zero B ((map_ne_zero _).2 hx), ← map_inv₀,
    algebraMap_mem_iff_of_comap_eq hB]

def ValuationOverInclusion (hB : B.comap (algebraMap F F') = A) : A →+* B :=
  (algebraMap F F').restrict A B fun x hx => (algebraMap_mem_iff_of_comap_eq hB x).2 hx

@[simp] theorem valuationOverInclusion_coe (hB : B.comap (algebraMap F F') = A) (a : A) :
    ((ValuationOverInclusion hB a : B) : F') = algebraMap F F' (a : F) := rfl

variable {Fb : Type} [Field Fb] (res : A →+* Fb)

def ResidueFieldMapOver (hB : B.comap (algebraMap F F') = A) (hsurj : Function.Surjective res)
    (hres0 : ∀ a : A, res a = 0 ↔ A.valuation (a : F) < 1) :
    Fb →+* IsLocalRing.ResidueField B :=
  res.liftOfRightInverse (Function.surjInv hsurj) (Function.rightInverse_surjInv hsurj)
    ⟨(IsLocalRing.residue B).comp (ValuationOverInclusion hB), fun a ha => by
      rw [RingHom.mem_ker] at ha ⊢
      rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
      refine (ValuationSubring.valuation_lt_one_iff B _).2 ?_
      rw [valuationOverInclusion_coe, valuation_algebraMap_lt_one_iff_of_comap_eq₂ hB]
      exact (hres0 a).1 ha⟩

theorem residueFieldMapOver_res (hB : B.comap (algebraMap F F') = A) (hsurj : Function.Surjective res)
    (hres0 : ∀ a : A, res a = 0 ↔ A.valuation (a : F) < 1) (a : A) :
    ResidueFieldMapOver res hB hsurj hres0 (res a) = IsLocalRing.residue B (ValuationOverInclusion hB a) := by
  unfold ResidueFieldMapOver
  rw [RingHom.liftOfRightInverse_comp_apply]
  rfl

end

end G
end PadicSections
