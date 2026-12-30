import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.Basic
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RhoHeightWeight

variable {N : ℕ}

lemma partial_sum (d : Fin N → ℤ) (hd : ∑ a, d a = 0) :
    ∑ k : Fin N, ∑ c ∈ Finset.univ.filter (· ≤ k), d c = ∑ c : Fin N, -(c : ℤ) * d c := by
  have h1 : ∀ c : Fin N, (∑ k : Fin N, if c ≤ k then d c else 0) = ((N : ℤ) - c) * d c := by
    intro c
    rw [← Finset.sum_filter, Finset.filter_le_eq_Ici, Finset.sum_const, Fin.card_Ici, nsmul_eq_mul,
      Nat.cast_sub c.isLt.le]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun c _ => h1 c)]
  simp only [sub_mul, neg_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd, mul_zero, Finset.sum_neg_distrib, zero_sub]

lemma rho_height :
    ∑ a : Fin N, ∑ b : Fin N, max ((b : ℤ) - a) 0 = ∑ c : Fin N, -(c : ℤ) * ((N : ℤ) - 1 - 2 * c) := by
  have h1 : ∀ a b : Fin N,
      max ((b : ℤ) - a) 0 = (if a < b then (b : ℤ) else 0) - (if a < b then (a : ℤ) else 0) := by
    intro a b
    by_cases h : a < b
    · have h' : (a : ℕ) < (b : ℕ) := h
      rw [if_pos h, if_pos h, max_eq_left (show (0 : ℤ) ≤ (b : ℤ) - a by omega)]
    · have h' : ¬ (a : ℕ) < (b : ℕ) := h
      rw [if_neg h, if_neg h, max_eq_right (show (b : ℤ) - a ≤ 0 by omega), sub_zero]
  simp only [h1, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_gt_eq_Iio, Finset.filter_lt_eq_Ioi,
    Finset.sum_const, Finset.sum_const, Fin.card_Iio, Fin.card_Ioi, nsmul_eq_mul, nsmul_eq_mul,
    Nat.sub_sub, Nat.cast_sub (show 1 + (c : ℕ) ≤ N by omega)]
  push_cast
  ring

lemma core (T : Finset (Fin N × Fin N)) (d : Fin N → ℤ) (hd : ∑ a, d a = 0)
    (hp : ∀ c : Fin N, 0 ≤ ∑ a ∈ Finset.univ.filter (· ≤ c), d a)
    (he : ∀ c : Fin N, (∑ p ∈ T, ((if c = p.1 then (1 : ℤ) else 0) - (if c = p.2 then 1 else 0)))
      = (N : ℤ) - 1 - 2 * c + d c) :
    (∀ a b, a < b → (a, b) ∈ T) ∧ (∀ p ∈ T, ¬ p.2 < p.1) ∧ ∀ c, d c = 0 := by
  let g : Fin N × Fin N → ℤ := fun p => (p.2 : ℤ) - (p.1 : ℤ)
  have h1 : ∑ p ∈ T, g p
      = ∑ p : Fin N × Fin N, max (g p) 0 + ∑ k : Fin N, ∑ c ∈ Finset.univ.filter (· ≤ k), d c := by
    rw [Fintype.sum_prod_type, partial_sum d hd, rho_height, ← Finset.sum_add_distrib]
    simp only [← mul_add, ← he, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, g]
    ring
  have h2 : ∀ p : Fin N × Fin N, 0 ≤ max (g p) 0 - (if p ∈ T then g p else 0) := by
    intro p
    split_ifs <;> simp
  have h3 : ∑ p ∈ T, g p = ∑ p : Fin N × Fin N, (if p ∈ T then g p else 0) := by simp
  have h4 : 0 ≤ ∑ p : Fin N × Fin N, (max (g p) 0 - (if p ∈ T then g p else 0)) :=
    Finset.sum_nonneg fun p _ => h2 p
  have h5 : 0 ≤ ∑ k : Fin N, ∑ c ∈ Finset.univ.filter (· ≤ k), d c :=
    Finset.sum_nonneg fun k _ => hp k
  rw [Finset.sum_sub_distrib, ← h3] at h4
  have h6 : ∀ p, max (g p) 0 - (if p ∈ T then g p else 0) = 0 := fun p =>
    (Finset.sum_eq_zero_iff_of_nonneg fun q _ => h2 q).1
      (by rw [Finset.sum_sub_distrib, ← h3]; linarith) p (Finset.mem_univ p)
  have h7 : ∀ k, ∑ c ∈ Finset.univ.filter (· ≤ k), d c = 0 := fun k =>
    (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hp q).1 (by linarith) k (Finset.mem_univ k)
  refine ⟨fun a b hab => ?_, fun p hpT hlt => ?_, fun c => ?_⟩
  · by_contra hn
    have hab' : (a : ℕ) < (b : ℕ) := hab
    have := h6 (a, b)
    rw [if_neg hn, max_eq_left (show 0 ≤ g (a, b) by simp only [g]; omega)] at this
    simp only [g] at this
    omega
  · have hlt' : (p.2 : ℕ) < (p.1 : ℕ) := hlt
    have := h6 p
    rw [if_pos hpT, max_eq_right (show g p ≤ 0 by simp only [g]; omega)] at this
    simp only [g] at this
    omega
  · induction c using WellFoundedLT.induction with
    | _ c ih =>
      have := h7 c
      rwa [Finset.sum_eq_single_of_mem c (by simp) (fun a ha hne => ih a
        (lt_of_le_of_ne (Finset.mem_filter.1 ha).2 hne))] at this

end ArtinGaloisProofs.RhoHeightWeight

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem topWedgeWeightUnique_holds : ArtinGalois.HarmonicFormComparison.TopWedgeWeightUnique := by
  unfold ArtinGalois.HarmonicFormComparison.TopWedgeWeightUnique
  intro B D j ν ν' i X hX hdom heq
  have key : ∀ ι (hι : Phi D j ι),
      (∀ a b, a < b → (a, b) ∈ (Finset.univ.filter fun m => (X m).1.1 = ι).image fun m => (X m).2) ∧
      (∀ p ∈ (Finset.univ.filter fun m => (X m).1.1 = ι).image fun m => (X m).2, ¬ p.2 < p.1) ∧
      ∀ c, ν ι c - ν' ι c = 0 := by
    intro ι hι
    refine ArtinGaloisProofs.RhoHeightWeight.core _ (fun c => ν ι c - ν' ι c) (hdom ι hι).1 (hdom ι hι).2 fun c => ?_
    have hc := congrFun (heq ι hι) c
    simp only [Pi.add_apply, Finset.sum_apply, SumPositiveRoots] at hc
    rw [Finset.sum_image, Finset.sum_filter]
    · have hs : ∑ m, rootWeightOfIndex D j (X m) ι c = ∑ m, if (X m).1.1 = ι
          then (if c = (X m).2.1 then (1 : ℤ) else 0) - (if c = (X m).2.2 then 1 else 0) else 0 :=
        Finset.sum_congr rfl fun m _ => by simp only [rootWeightOfIndex, eq_comm (a := ι)]
      rw [← hs]
      linarith
    · intro m hm n hn hmn
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hm hn
      exact hX (Prod.ext (Subtype.ext (hm.trans hn.symm)) hmn)
  refine ⟨fun p hp => ?_, fun m => ?_, fun ι hι => funext fun c => ?_⟩
  · obtain ⟨m, hm, hmp⟩ := Finset.mem_image.1 ((key p.1.1 p.1.2).1 _ _ hp)
    exact ⟨m, Prod.ext (Subtype.ext (Finset.mem_filter.1 hm).2) hmp⟩
  · exact (key (X m).1.1 (X m).1.2).2.1 _
      (Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ m, rfl⟩, rfl⟩)
  · have := (key ι hι).2.2 c
    linarith

end ArtinGalois.HarmonicFormComparison
