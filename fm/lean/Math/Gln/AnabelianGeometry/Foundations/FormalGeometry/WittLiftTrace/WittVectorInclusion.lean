import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.ModelExistence

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfTrD

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p)

theorem wf_mono (q j : ℕ) : TeichmullerWittSubring k om q ≤ TeichmullerWittSubring k om (q ^ j) := by
  apply Subring.closure_mono
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact Or.inl hz
  · refine Or.inr ⟨x, ?_, rfl⟩
    have hx : x ^ q = x := hx
    show x ^ (q ^ j) = x
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, hx]

def incl (q j : ℕ) : ConstructionWittRing om q →+* ConstructionWittRing om (q ^ j) := Subring.inclusion (wf_mono om q j)

def iR (q j κ : ℕ) : WittLevelRing om q κ →+* WittLevelRing om (q ^ j) κ :=
  Ideal.quotientMap _ (incl om q j) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow,
      map_natCast]
    exact Ideal.subset_span rfl)

variable (q j κ : ℕ) (Fs : Finset k)

def gA : (WittLevelRing om q κ)[X] →+* A0k om (q ^ j) κ Fs :=
  (algebraMap _ _).comp (mapRingHom (iR om q j κ))

theorem unit_factor (b : WittLevelRing om (q ^ j) κ) (hb : b ∈ TeichmullerLiftedPoints om (q ^ j) κ Fs ∨ b = 0) :
    IsUnit (algebraMap (WittLevelRing om (q ^ j) κ)[X] (A0k om (q ^ j) κ Fs) (X - C b)) := by
  have hE := IsLocalization.Away.algebraMap_isUnit (S := A0k om (q ^ j) κ Fs)
    (X * ∏ a ∈ TeichmullerLiftedPoints om (q ^ j) κ Fs, (X - C a) : (WittLevelRing om (q ^ j) κ)[X])
  rcases hb with hb | rfl
  · exact isUnit_of_dvd_unit (map_dvd _ (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hb) X)) hE
  · rw [C_0, sub_zero]
    exact isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right X _)) hE

theorem iR_tk_mem_or_eq_zero_or_not_mem (c : k) : iR om q j κ (Ideal.Quotient.mk _ (tk om q c)) ∈ TeichmullerLiftedPoints om (q ^ j) κ Fs ∨
    iR om q j κ (Ideal.Quotient.mk _ (tk om q c)) = 0 ∨ c ∉ Fs := by
  by_cases hc : c ∈ Fs
  · by_cases h : om.om (algebraMap k (AlgebraicClosure k) c) ∈ TeichmullerWittSubring k om q
    · left
      refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
      simp only [tk, dif_pos h, dif_pos (wf_mono om q j h)]
      rfl
    · right; left
      simp only [tk, dif_neg h, map_zero]
  · right; right; exact hc

theorem isUnit_gA_X_mul_prod : IsUnit (gA om q j κ Fs (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a))) := by
  rw [map_mul, map_prod]
  refine IsUnit.mul ?_ (Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one ?_)
  · have h0 : gA om q j κ Fs X = algebraMap (WittLevelRing om (q ^ j) κ)[X] (A0k om (q ^ j) κ Fs) (X - C 0) := by
      simp [gA]
    rw [h0]
    exact unit_factor om q j κ Fs 0 (Or.inr rfl)
  · intro a ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    have h1 : gA om q j κ Fs (X - C (Ideal.Quotient.mk _ (tk om q c))) =
        algebraMap (WittLevelRing om (q ^ j) κ)[X] (A0k om (q ^ j) κ Fs) (X - C (iR om q j κ (Ideal.Quotient.mk _ (tk om q c)))) := by
      simp [gA]
    rw [h1]
    rcases iR_tk_mem_or_eq_zero_or_not_mem om q j κ Fs c with h | h | h
    · exact unit_factor om q j κ Fs _ (Or.inl h)
    · exact unit_factor om q j κ Fs _ (Or.inr h)
    · exact absurd hc h

def i0 : A0k om q κ Fs →+* A0k om (q ^ j) κ Fs :=
  IsLocalization.Away.lift _ (isUnit_gA_X_mul_prod om q j κ Fs)

end GeoOfTrD
end G
end PadicSections
