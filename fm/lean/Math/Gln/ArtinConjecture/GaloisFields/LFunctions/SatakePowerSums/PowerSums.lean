import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.SatakeShape
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.SatakeProduct
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.g1true
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW

variable {n : ℕ}

theorem diagonal_mem_UN (d : Fin (2 * n + 1) → ℂ) (hd : ∀ a, ‖d a‖ = 1) : Matrix.diagonal d ∈ ArtinGalois.AW.OddUnitaryGroup n := by
  show Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  show d a * (starRingEnd ℂ) (d a) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hd a]
  norm_num

theorem mkG_val (sp : Prop) (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (hU : M ∈ ArtinGalois.AW.OddUnitaryGroup n)
    (hG : (⟨M, hU⟩ : ArtinGalois.AW.OddUnitaryGroup n) ∈ ArtinGalois.AW.grp n sp) : (mkG n sp M).val.val = M := by
  rw [mkG, dif_pos ⟨hU, hG⟩]

theorem map_getD (s : Multiset ℂ) (hs : s.card = 2 * n + 1) :
    (Finset.univ : Finset (Fin (2 * n + 1))).val.map (fun a => s.toList.getD a.val 1) = s := by
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList s]
  congr 1
  apply List.ext_getElem
  · simp [hs]
  · intro i h1 h2
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]

theorem prod_getD (s : Multiset ℂ) (hs : s.card = 2 * n + 1) :
    ∏ a : Fin (2 * n + 1), s.toList.getD a.val 1 = s.prod :=
  congrArg Multiset.prod (map_getD s hs)

theorem sum_getD (s : Multiset ℂ) (hs : s.card = 2 * n + 1) (m : ℕ) :
    ∑ a : Fin (2 * n + 1), (s.toList.getD a.val 1) ^ m = (s.map (· ^ m)).sum := by
  conv_rhs => rw [← map_getD s hs, Multiset.map_map]
  rfl

theorem conj_sum {s : Multiset ℂ} (h : ∀ z ∈ s, ‖z‖ = 1) (m : ℕ) :
    (starRingEnd ℂ) (s.map (· ^ m)).sum = ((s.map (·⁻¹)).map (· ^ m)).sum := by
  rw [map_multiset_sum, Multiset.map_map, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun z hz => ?_)
  simp only [Function.comp_apply, map_pow]
  rw [Complex.inv_eq_conj (h z hz)]

def dfun (l : Fin n → ℂ) (a : Fin (2 * n + 1)) : ℂ :=
  if h0 : a.val = 0 then 1 else
    if hb : a.val ≤ n then l ⟨a.val - 1, by omega⟩ else (l ⟨2 * n - a.val, by have := a.isLt; omega⟩)⁻¹

theorem norm_dfun_eq_one (l : Fin n → ℂ) (h : ∀ j, ‖l j‖ = 1) (a : Fin (2 * n + 1)) : ‖dfun l a‖ = 1 := by
  unfold dfun
  split_ifs <;> simp [h]

theorem dfun_mul_dfun_eq_one (l : Fin n → ℂ) (h : ∀ j, ‖l j‖ = 1) (a b : Fin (2 * n + 1)) (hab : a.val + b.val = 2 * n + 1) :
    dfun l a * dfun l b = 1 := by
  have hne : ∀ j, l j ≠ 0 := fun j e => by simpa [e] using h j
  have ha := a.isLt
  have hb := b.isLt
  unfold dfun
  rw [dif_neg (show ¬ a.val = 0 by omega), dif_neg (show ¬ b.val = 0 by omega)]
  by_cases h1 : a.val ≤ n
  · rw [dif_pos h1, dif_neg (show ¬ b.val ≤ n by omega),
      show (⟨2 * n - b.val, by omega⟩ : Fin n) = ⟨a.val - 1, by omega⟩ from Fin.ext (by simp only; omega)]
    exact mul_inv_cancel₀ (hne _)
  · rw [dif_neg h1, dif_pos (show b.val ≤ n by omega),
      show (⟨2 * n - a.val, by omega⟩ : Fin n) = ⟨b.val - 1, by omega⟩ from Fin.ext (by simp only; omega)]
    exact inv_mul_cancel₀ (hne _)

theorem sum_dfun_pow (l : Fin n → ℂ) (m : ℕ) :
    ∑ a : Fin (2 * n + 1), dfun l a ^ m = 1 + ∑ j, (l j ^ m + ((l j)⁻¹) ^ m) := by
  let g : ℕ → ℂ := fun i => if h : i < 2 * n + 1 then dfun l ⟨i, h⟩ ^ m else 0
  have h1 : ∑ a : Fin (2 * n + 1), dfun l a ^ m = ∑ i ∈ Finset.range (2 * n + 1), g i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun a _ => by simp only [g]; rw [dif_pos a.isLt]
  have hA : ∀ j : Fin n, g (j.val + 1) = l j ^ m := by
    intro j
    have hj := j.isLt
    simp only [g, dfun]
    rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
    simp
  have hB : ∀ j : Fin n, g (n + (n - 1 - j.val) + 1) = ((l j)⁻¹) ^ m := by
    intro j
    have hj := j.isLt
    simp only [g, dfun]
    rw [dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
    congr 3
    exact Fin.ext (by simp only; omega)
  have h0 : g 0 = 1 := by simp [g, dfun]
  rw [h1, Finset.sum_range_succ', h0, show 2 * n = n + n from two_mul n, Finset.sum_range_add,
    ← Finset.sum_range_reflect (fun i => g (n + i + 1)), Finset.sum_add_distrib, add_comm]
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [hA, hB]

theorem pair_sum (l : Fin n → ℂ) (m : ℕ) :
    ((({1} : Multiset ℂ) + ∑ j, {l j, (l j)⁻¹}).map (· ^ m)).sum = 1 + ∑ j, (l j ^ m + ((l j)⁻¹) ^ m) := by
  rw [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton, one_pow]
  congr 1
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Multiset.map_add, Multiset.sum_add, ih]
    simp

theorem diagonal_dfun_mem_grp (sp : Prop) (hsp : ¬ sp) (l : Fin n → ℂ) (h : ∀ j, ‖l j‖ = 1) :
    ∃ hU : Matrix.diagonal (dfun l) ∈ ArtinGalois.AW.OddUnitaryGroup n, (⟨_, hU⟩ : ArtinGalois.AW.OddUnitaryGroup n) ∈ ArtinGalois.AW.grp n sp := by
  refine ⟨diagonal_mem_UN _ (norm_dfun_eq_one l h), ?_⟩
  show if sp then _ else _
  rw [if_neg hsp]
  refine ⟨?_, ?_⟩
  · show (Matrix.diagonal (dfun l))ᵀ * ArtinGalois.AW.DegenerateAlternatingMatrix n * Matrix.diagonal (dfun l) = ArtinGalois.AW.DegenerateAlternatingMatrix n
    rw [Matrix.diagonal_transpose]
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hab : a.val + b.val = 2 * n + 1
    · rw [mul_right_comm, dfun_mul_dfun_eq_one l h a b hab, one_mul]
    · have : ArtinGalois.AW.DegenerateAlternatingMatrix n a b = 0 := by simp [ArtinGalois.AW.DegenerateAlternatingMatrix, hab]
      rw [this, mul_zero, zero_mul]
  · show (Matrix.diagonal (dfun l)) *ᵥ _ = _
    funext a
    rw [Matrix.mulVec_diagonal]
    rcases eq_or_ne a 0 with rfl | ha
    · simp [dfun]
    · simp [ha]

end ArtinGaloisProofs.g1true
