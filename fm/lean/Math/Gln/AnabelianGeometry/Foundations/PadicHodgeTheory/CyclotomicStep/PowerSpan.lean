import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CyclotomicStep.AlmostOrthogonalBasis
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CyclotomicStep.TaylorShift
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem T3a_c2 (hG1 : G1) (M : ℕ) (hM : 1 ≤ M) (z : ℂ_[l])
    (hz : IsPrimitiveRoot z (l ^ (M + 1))) :
    ∀ x ∈ PadicCyclotomicLayer l (M + 1), ∃ a : ℕ → ℂ_[l], (∀ i, a i ∈ PadicCyclotomicLayer l M) ∧
      x = ∑ i ∈ Finset.range l, a i * z ^ i := by
  intro x hx
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  set K := l ^ (M - 1) * (l - 1) with hK
  have hKl : l ^ M * (l - 1) = l * K := by
    rw [hK, show M = (M - 1) + 1 by omega, pow_succ]; simp only [Nat.add_sub_cancel]; ring
  set π := z ^ l - 1 with hπ
  have hzmem : z ∈ PadicCyclotomicLayer l (M + 1) := T3a_root _ _ hz.pow_eq_one
  have hπM : π ∈ PadicCyclotomicLayer l M := by
    have : (z ^ l) ^ l ^ M = 1 := by rw [← pow_mul, ← pow_succ', hz.pow_eq_one]
    exact sub_mem (T3a_root _ _ this) (one_mem _)
  have hπn : ‖π‖ = ‖z - 1‖ ^ l := by
    have := T3a_Ppow hG1 M 1 hM z hz; rwa [pow_one] at this
  obtain ⟨c, hxc, -⟩ := T3a_bas hG1 M z hz (ι := Fin K × Fin l)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hKl]; ring)
    (fun p => π ^ (p.1 : ℕ) * (z - 1) ^ (p.2 : ℕ)) (fun p => ((l * (p.1 : ℕ) + (p.2 : ℕ) : ℕ) : ℤ))
    (fun p => mul_mem (pow_mem (sub_mem (pow_mem hzmem _) (one_mem _)) _)
      (pow_mem (sub_mem hzmem (one_mem _)) _))
    (fun p => by rw [norm_mul, norm_pow, norm_pow, hπn, zpow_natCast, ← pow_mul, pow_add])
    (fun p q t h => by
      have hKl' : ((l ^ M * (l - 1) : ℕ) : ℤ) = (l : ℤ) * (K : ℤ) := by rw [hKl]; push_cast; ring
      rw [hKl'] at h
      push_cast at h
      have h1 : ((p.2 : ℕ) : ℤ) = ((q.2 : ℕ) : ℤ) + (l : ℤ) * ((q.1 : ℕ) + (K : ℤ) * t - (p.1 : ℕ)) := by
        linear_combination h
      have e2 : (p.2 : ℕ) = (q.2 : ℕ) := nat_eq_of_lt_of_eq_add_mul l _ _ p.2.isLt q.2.isLt _ h1
      have h2 : ((p.1 : ℕ) : ℤ) = ((q.1 : ℕ) : ℤ) + (K : ℤ) * t := by
        have hl' : (l : ℤ) ≠ 0 := by exact_mod_cast hl0
        rw [e2] at h
        have : (l : ℤ) * ((p.1 : ℕ) : ℤ) = (l : ℤ) * (((q.1 : ℕ) : ℤ) + (K : ℤ) * t) := by
          linear_combination h
        exact mul_left_cancel₀ hl' this
      exact Prod.ext (fin_eq_of_eq_add_mul K p.1 q.1 t h2) (Fin.ext e2))
    x hx
  set b : ℕ → ℂ_[l] := fun i => if h : i < l then
    ∑ j : Fin K, algebraMap ℚ_[l] ℂ_[l] (c (j, ⟨i, h⟩)) * π ^ (j : ℕ) else 0 with hb
  have hbM : ∀ i, b i ∈ PadicCyclotomicLayer l M := by
    intro i; simp only [hb]; split_ifs
    · exact sum_mem fun j _ => mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem hπM _)
    · exact zero_mem _
  have hxb : x = ∑ i ∈ Finset.range l, b i * (z + -1) ^ i := by
    rw [hxc, Fintype.sum_prod_type_right, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hb, dif_pos i.isLt, Fin.eta, Finset.sum_mul, ← sub_eq_add_neg]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨fun s => ∑ i ∈ Finset.range l, b i * (-1) ^ (i - s) * (i.choose s : ℂ_[l]),
    fun s => T3a_shift_mem _ _ (neg_mem (one_mem _)) b hbM l s, ?_⟩
  rw [hxb, T3a_shift]

end PadicSections.G.SectionDatumSenTheory
