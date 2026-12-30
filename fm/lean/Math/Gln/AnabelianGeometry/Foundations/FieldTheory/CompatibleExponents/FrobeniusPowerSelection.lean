import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompatibleExponents.Defs

noncomputable section

namespace PadicSections
namespace G
namespace RangeProductSelection

open KummerReductionSourceData

variable {K : Type} [Field K]

theorem range_prod (X : Src K) {ι : Type} (s : Finset ι) (u : ι → K)
    (hu : ∀ i ∈ s, u i ∈ Set.range (algebraMap X.k K)) :
    ∏ i ∈ s, u i ∈ Set.range (algebraMap X.k K) := by
  have : ∏ i ∈ s, u i ∈ (algebraMap X.k K).fieldRange :=
    Subfield.prod_mem _ (fun i hi => RingHom.mem_fieldRange.mpr (hu i hi))
  exact RingHom.mem_fieldRange.mp this

theorem range_mul (X : Src K) {x y : K} (hx : x ∈ Set.range (algebraMap X.k K))
    (hy : y ∈ Set.range (algebraMap X.k K)) : x * y ∈ Set.range (algebraMap X.k K) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, map_mul _ _ _⟩

theorem range_pow (X : Src K) {x : K} (hx : x ∈ Set.range (algebraMap X.k K)) (e : ℕ) :
    x ^ e ∈ Set.range (algebraMap X.k K) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a ^ e, map_pow _ _ _⟩

theorem sel {p : ℕ} (X : Src K) (hX : SrcAx p X) (hNF : ¬ Free X) :
    ∃ (h0 : K) (la : (n : ℕ) → ZMod n), h0 ≠ 0 ∧ FrobeniusIteratePowers.Compat la ∧ ∀ n, ∃ a : X.k, a ≠ 0 ∧
      algebraMap X.k K (X.cw 0) * (∏ jj : Fin X.J, X.h (Sum.inl (jj, 0)) ^ (qq X ^ (X.la jj n).val)) *
        ∏ i : Fin X.t, X.h (Sum.inr i) ^ (X.s i 0 n).val =
      algebraMap X.k K a * h0 ^ (qq X ^ (la n).val) := by
  obtain ⟨-, -, -, -, -, -, -, -, hh, hcw, hla, -⟩ := hX
  have hI : ∀ i, X.h (Sum.inr i) ∈ Set.range (algebraMap X.k K) := by
    intro i; by_contra h; exact hNF (Or.inl ⟨i, h⟩)
  have hne : ∀ (s : Finset (Idx X.J X.t)) (e : Idx X.J X.t → ℕ), ∏ i ∈ s, X.h i ^ e i ≠ 0 :=
    fun s e => Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hh i).1)
  have hcw0 : algebraMap X.k K (X.cw 0) ≠ 0 :=
    (map_ne_zero (algebraMap X.k K)).mpr (hcw 0)
  have fin : ∀ (C : K), C ≠ 0 → C ∈ Set.range (algebraMap X.k K) → ∃ a : X.k, a ≠ 0 ∧ algebraMap X.k K a = C := by
    rintro C hC ⟨a, rfl⟩
    exact ⟨a, fun h => hC (by rw [h, map_zero]), rfl⟩
  have hIp : ∀ n, ∏ i : Fin X.t, X.h (Sum.inr i) ^ (X.s i 0 n).val ∈ Set.range (algebraMap X.k K) :=
    fun n => range_prod X _ _ (fun i _ => range_pow X (hI i) _)
  have hIn : ∀ n, ∏ i : Fin X.t, X.h (Sum.inr i) ^ (X.s i 0 n).val ≠ 0 :=
    fun n => Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hh _).1)
  by_cases hex : ∃ j0, X.h (Sum.inl (j0, 0)) ∉ Set.range (algebraMap X.k K)
  · obtain ⟨j0, hj0⟩ := hex
    have hJ : ∀ jj, jj ≠ j0 → X.h (Sum.inl (jj, 0)) ∈ Set.range (algebraMap X.k K) := by
      intro jj hjj; by_contra h; exact hNF (Or.inr ⟨jj, j0, hjj, h, hj0⟩)
    refine ⟨X.h (Sum.inl (j0, 0)), X.la j0, (hh _).1, fun m n h1 h2 => hla j0 m n h1 h2, ?_⟩
    intro n
    set P := ∏ jj ∈ Finset.univ.erase j0, X.h (Sum.inl (jj, 0)) ^ (qq X ^ (X.la jj n).val)
    have hP : P ∈ Set.range (algebraMap X.k K) :=
      range_prod X _ _ (fun jj hjj => range_pow X (hJ jj (Finset.ne_of_mem_erase hjj)) _)
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hh _).1)
    obtain ⟨a, ha0, ha⟩ := fin (algebraMap X.k K (X.cw 0) * P * ∏ i : Fin X.t, X.h (Sum.inr i) ^ (X.s i 0 n).val)
      (mul_ne_zero (mul_ne_zero hcw0 hP0) (hIn n))
      (range_mul X (range_mul X ⟨_, rfl⟩ hP) (hIp n))
    refine ⟨a, ha0, ?_⟩
    rw [ha, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
    ring
  · push_neg at hex
    refine ⟨1, fun _ => 0, one_ne_zero, fun m n _ _ => by simp, ?_⟩
    intro n
    obtain ⟨a, ha0, ha⟩ := fin (algebraMap X.k K (X.cw 0) * (∏ jj : Fin X.J, X.h (Sum.inl (jj, 0)) ^ (qq X ^ (X.la jj n).val)) *
        ∏ i : Fin X.t, X.h (Sum.inr i) ^ (X.s i 0 n).val)
      (mul_ne_zero (mul_ne_zero hcw0 (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hh _).1))) (hIn n))
      (range_mul X (range_mul X ⟨_, rfl⟩ (range_prod X _ _ (fun jj _ => range_pow X (hex jj) _))) (hIp n))
    exact ⟨a, ha0, by rw [ha, one_pow, mul_one]⟩

end RangeProductSelection
end G
end PadicSections
