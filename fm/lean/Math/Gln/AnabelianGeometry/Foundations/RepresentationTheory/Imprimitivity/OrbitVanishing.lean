import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Imprimitivity.EigenvalueSumInvariance
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Imprimitivity.ScalingOperator

namespace PadicSections
namespace G

open Module

variable {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module k M]

theorem apply_mem_finsetSup_of_smul_stable {G ι : Type} [Group G] [MulAction G ι] (g : G) (Y : ι → Submodule k M)
    (f : Module.End k M) (hf : ∀ i, ∀ v ∈ Y i, f v ∈ Y (g • i)) (T : Finset ι)
    (hT : ∀ i ∈ T, g • i ∈ T) : ∀ v ∈ T.sup Y, f v ∈ T.sup Y := by
  intro v hv
  have hle : T.sup Y ≤ (T.sup Y).comap f := by
    rw [Finset.sup_le_iff]
    intro i hi w hw
    exact Finset.le_sup (f := Y) (hT i hi) (hf i w hw)
  exact hle hv

theorem weightedEigenvalueCount_bot (N : ℕ) (t : k → ℂ) (f : Module.End k M) :
    WeightedEigenvalueCount N t ⊥ f = 0 := by
  unfold WeightedEigenvalueCount
  refine Finset.sum_eq_zero (fun μ _ => ?_)
  rw [inf_bot_eq, finrank_bot]
  simp

theorem lift_root_of_unity_ne_one (N : ℕ) (t : k → ℂ)
    (htm : ∀ x y : k, x ^ N = 1 → y ^ N = 1 → t (x * y) = t x * t y)
    (hti : ∀ x y : k, x ^ N = 1 → y ^ N = 1 → t x = t y → x = y)
    (ζ : k) (hζN : ζ ^ N = 1) (hζ1 : ζ ≠ 1) : t ζ ≠ 1 := by
  intro h
  have h11 : t 1 * t 1 = t 1 := by rw [← htm 1 1 (one_pow N) (one_pow N), mul_one]
  by_cases h1 : t 1 = 0
  · have := htm ζ 1 hζN (one_pow N)
    rw [mul_one, h1, mul_zero] at this
    rw [this] at h
    exact zero_ne_one h
  · have h1' : t 1 = 1 := by
      have : t 1 * t 1 = t 1 * 1 := by rw [h11, mul_one]
      exact mul_left_cancel₀ h1 this
    exact hζ1 (hti ζ 1 hζN (one_pow N) (h.trans h1'.symm))

theorem weightedEigenvalueCount_orbit_sup_eq_zero [FiniteDimensional k M] [IsAlgClosed k] (N : ℕ) (hN : (N : k) ≠ 0)
    (t : k → ℂ)
    (htm : ∀ x y : k, x ^ N = 1 → y ^ N = 1 → t (x * y) = t x * t y)
    (hti : ∀ x y : k, x ^ N = 1 → y ^ N = 1 → t x = t y → x = y)
    {G ι : Type} [Group G] [DecidableEq ι] [MulAction G ι] (g : G) (hgN : g ^ N = 1)
    (Y : ι → Submodule k M) (hind : iSupIndep Y) (htop : iSup Y = ⊤) (f : Module.End k M)
    (hf : ∀ i, ∀ v ∈ Y i, f v ∈ Y (g • i)) (i0 : ι)
    (hl : 1 < Function.minimalPeriod (g • ·) i0) :
    WeightedEigenvalueCount N t (((Finset.range (Function.minimalPeriod (g • ·) i0)).image
      (fun j => g ^ j • i0)).sup Y) f = 0 := by
  classical
  set l := Function.minimalPeriod (g • ·) i0 with hldef
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  have hlN : l ∣ N := MulAction.pow_smul_eq_iff_minimalPeriod_dvd.mp (by rw [hgN, one_smul])
  have hlk : (l : k) ≠ 0 := by
    obtain ⟨c, hc⟩ := hlN
    intro h0
    apply hN
    rw [hc, Nat.cast_mul, h0, zero_mul]
  haveI : NeZero (l : k) := ⟨hlk⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k l
  have hζl : ζ ^ l = 1 := hζ.pow_eq_one
  have hζ1 : ζ ≠ 1 := hζ.ne_one hl
  have hζN : ζ ^ N = 1 := by
    obtain ⟨c, hc⟩ := hlN
    rw [hc, pow_mul, hζl, one_pow]
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hζl
    exact zero_ne_one hζl
  have key : ∀ a d : ℕ, g ^ (a + d) • i0 = g ^ a • i0 → ζ ^ (a + d) = ζ ^ a := by
    intro a d h
    rw [pow_add, mul_smul] at h
    have h2 : g ^ d • i0 = i0 := smul_left_cancel _ h
    have h3 : l ∣ d := MulAction.pow_smul_eq_iff_minimalPeriod_dvd.mp h2
    obtain ⟨c, hc⟩ := h3
    rw [pow_add, hc, pow_mul, hζl, one_pow, mul_one]
  have hper : ∀ a b : ℕ, g ^ a • i0 = g ^ b • i0 → ζ ^ a = ζ ^ b := by
    intro a b h
    rcases le_total a b with hab | hab
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      exact (key a d h.symm).symm
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      exact key b d h
  let c : ι → k := fun i => if h : ∃ j, g ^ j • i0 = i then ζ ^ (Nat.find h) else 1
  have hcO : ∀ j, c (g ^ j • i0) = ζ ^ j := by
    intro j
    have hex : ∃ j', g ^ j' • i0 = g ^ j • i0 := ⟨j, rfl⟩
    simp only [c, dif_pos hex]
    exact hper _ _ (Nat.find_spec hex)
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i
    simp only [c]
    split
    · exact pow_ne_zero _ hζ0
    · exact one_ne_zero
  obtain ⟨S, hSinj, hSc⟩ := exists_injective_end_smul_on_summands Y hind htop c hc0
  set O := (Finset.range l).image (fun j => g ^ j • i0) with hO
  have htζ := lift_root_of_unity_ne_one N t htm hti ζ hζN hζ1
  apply weightedEigenvalueCount_eq_zero_of_twisted_commute N hN0 t htm f S hSinj (O.sup Y) ?_ ζ hζN htζ ?_
  · have hle : O.sup Y ≤ (O.sup Y).comap S := by
      rw [Finset.sup_le_iff]
      intro i hi w hw
      rw [Submodule.mem_comap, hSc i w hw]
      exact Finset.le_sup (f := Y) hi ((Y i).smul_mem _ hw)
    exact fun v hv => hle hv
  · have hle : O.sup Y ≤ LinearMap.ker (S ∘ₗ f - ζ • (f ∘ₗ S)) := by
      rw [Finset.sup_le_iff]
      intro i hi w hw
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      have hgi : g • (g ^ j • i0) = g ^ (j + 1) • i0 := by rw [← mul_smul, pow_succ']
      have hfw := hf _ w hw
      rw [hgi] at hfw
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, hSc _ _ hfw, hSc _ w hw, map_smul, hcO, hcO, smul_smul, pow_succ',
        sub_self]
    intro v hv
    have := hle hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, sub_eq_zero] at this
    exact this

end G
end PadicSections
