import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.LeadingTerm
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.InverseSeries
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {K : Type} [NormedCommRing K] (L : Lr r ℂ_[l] K)

theorem laurent_ext_of_co_eq {x y : K} (h : L.co x = L.co y) : x = y := by
  have h0 : ‖x - y‖ ≤ 0 := (L.nr (x - y) 0 le_rfl).2 (fun j i => by simp [map_sub, h])
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

theorem co_of_eq_of_bounded (f : LaurentCoefficientFamily r ℂ_[l]) (hb : ∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M)
    (ht : ∀ j, Tendsto (f j) atBot (nhds 0)) : L.co (L.of f) = f :=
  epsilon_spec ((L.rg f).2 ⟨hb, ht⟩)

theorem laurent_co_one (j : Fin (r + 1)) (i : ℤ) : L.co 1 j i = if i = 0 then 1 else 0 := by
  rw [← map_one L.c]; exact L.cs 1 j i

theorem tendsto_atBot_zero_of_eventually_zero (g : ℤ → ℂ_[l]) (b : ℤ) (h : ∀ i < b, g i = 0) : Tendsto g atBot (nhds 0) := by
  refine (tendsto_const_nhds (x := (0 : ℂ_[l]))).congr' ?_
  filter_upwards [eventually_lt_atBot b] with i hi
  exact (h i hi).symm

theorem co_mul_of_single_support {x y : K} (j : Fin (r + 1)) (i0 : ℤ) (h : ∀ i, i ≠ i0 → L.co x j i = 0) (n : ℤ) :
    L.co (x * y) j n = L.co x j i0 * L.co y j (n - i0) := by
  have h1 := L.mu x y j n
  have h2 : HasSum (fun i => L.co x j i * L.co y j (n - i)) (L.co x j i0 * L.co y j (n - i0)) :=
    hasSum_single i0 (fun i hi => by rw [h i hi, zero_mul])
  exact h1.unique h2
end

theorem isUnitOfNonzeroOnDiscs_of (hL1 : L1) : IsUnitOfNonzeroOnDiscs := by
  intro l _ r K _ L k' x hk hnz
  have : CompleteSpace K := (hL1 r ℂ_[l] K L).1.2.1
  obtain ⟨ρ, hρ0, hρ1, hlead⟩ := exists_leading_term_with_gap k'
  obtain ⟨⟨B, hB⟩, ht⟩ := (L.rg (L.co x)).1 ⟨x, rfl⟩
  have hL := fun j => hlead (L.co x j) (hk j) ⟨B, fun n => hB j n⟩ (ht j) (hnz j)
  choose i0 hi0 hmax hgap using hL
  set c : Fin (r + 1) → ℂ_[l] := fun j => L.co x j (i0 j) with hc
  have hcp : ∀ j, 0 < ‖c j‖ := fun j => norm_pos_iff.2 (hi0 j)
  set fm : LaurentCoefficientFamily r ℂ_[l] := fun j i => if i = i0 j then c j else 0 with hfm
  set fm' : LaurentCoefficientFamily r ℂ_[l] := fun j i => if i = -i0 j then (c j)⁻¹ else 0 with hfm'
  set fx : LaurentCoefficientFamily r ℂ_[l] := fun j i => L.co x j (i + i0 j) / c j with hfx
  set fp : LaurentCoefficientFamily r ℂ_[l] := fun j i => if 0 ≤ i then fx j i else 0 with hfp
  set fv : LaurentCoefficientFamily r ℂ_[l] := fun j i => if i < 0 then fx j i else 0 with hfv
  have hx1 : ∀ j i, ‖fx j i‖ ≤ 1 := fun j i => by
    rw [hfx, norm_div, div_le_one (hcp j)]; exact hmax j _
  have hx0 : ∀ j, fx j 0 = 1 := fun j => by
    simp only [hfx, zero_add]; exact div_self (hi0 j)
  obtain ⟨Q, hQ1, hQ⟩ : ∃ Q : Fin (r + 1) → ℕ → ℂ_[l], (∀ j n, ‖Q j n‖ ≤ 1) ∧
      ∀ j (n : ℕ), ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, fx j (ij.1 : ℤ) * Q j ij.2 = if n = 0 then 1 else 0 := by
    have : IsUltrametricDist ℂ_[l] := L.ul.1
    choose Q hQ1 hQ using fun j => exists_inverse_series_norm_le_one (fun n : ℕ => fx j (n : ℤ)) (by simpa using hx0 j) (fun n => hx1 j n)
    exact ⟨Q, hQ1, hQ⟩
  set fq : LaurentCoefficientFamily r ℂ_[l] := fun j i => if 0 ≤ i then Q j i.toNat else 0 with hfq
  have rm : L.co (L.of fm) = fm := co_of_eq_of_bounded L fm ⟨B, fun j i => by
      simp only [hfm]; split_ifs
      · exact hB j _
      · rw [norm_zero]; exact (norm_nonneg _).trans (hB j 0)⟩
    (fun j => tendsto_atBot_zero_of_eventually_zero (fm j) (i0 j) (fun i hi => by simp only [hfm]; rw [if_neg (by omega)]))
  have rm' : L.co (L.of fm') = fm' := co_of_eq_of_bounded L fm' ⟨∑ j, ‖(c j)⁻¹‖, fun j i => by
      simp only [hfm']; split_ifs
      · exact Finset.single_le_sum (f := fun j => ‖(c j)⁻¹‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      · rw [norm_zero]; exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)⟩
    (fun j => tendsto_atBot_zero_of_eventually_zero (fm' j) (-i0 j) (fun i hi => by simp only [hfm']; rw [if_neg (by omega)]))
  have tx : ∀ j, Tendsto (fx j) atBot (nhds 0) := fun j => by
    have := ((ht j).comp (tendsto_atBot_add_const_right _ (i0 j) tendsto_id)).div_const (c j)
    rw [zero_div] at this
    exact this
  have rx : L.co (L.of fx) = fx := co_of_eq_of_bounded L fx ⟨1, hx1⟩ tx
  have rp : L.co (L.of fp) = fp := co_of_eq_of_bounded L fp ⟨1, fun j i => by
      simp only [hfp]; split_ifs
      · exact hx1 j i
      · rw [norm_zero]; exact zero_le_one⟩
    (fun j => tendsto_atBot_zero_of_eventually_zero (fp j) 0 (fun i hi => by simp only [hfp]; rw [if_neg (by omega)]))
  have rv : L.co (L.of fv) = fv := co_of_eq_of_bounded L fv ⟨1, fun j i => by
      simp only [hfv]; split_ifs
      · exact hx1 j i
      · rw [norm_zero]; exact zero_le_one⟩
    (fun j => (tx j).congr' (by
      filter_upwards [eventually_lt_atBot (0 : ℤ)] with i hi
      simp only [hfv]; rw [if_pos hi]))
  have rq : L.co (L.of fq) = fq := co_of_eq_of_bounded L fq ⟨1, fun j i => by
      simp only [hfq]; split_ifs
      · exact hQ1 j _
      · rw [norm_zero]; exact zero_le_one⟩
    (fun j => tendsto_atBot_zero_of_eventually_zero (fq j) 0 (fun i hi => by simp only [hfq]; rw [if_neg (by omega)]))
  set m := L.of fm with hm
  set m' := L.of fm' with hm'
  set x' := L.of fx with hx'd
  set p := L.of fp with hpd
  set v := L.of fv with hvd
  set q := L.of fq with hqd
  have hmm : m * m' = 1 := by
    apply laurent_ext_of_co_eq L
    funext j n
    rw [co_mul_of_single_support L j (i0 j) (fun i hi => by rw [rm]; simp only [hfm]; rw [if_neg hi]) n,
      laurent_co_one, rm, rm']
    simp only [hfm, hfm']
    rw [if_pos trivial]
    by_cases hn : n = 0
    · subst hn; rw [if_pos (by ring), if_pos rfl]; exact mul_inv_cancel₀ (hi0 j)
    · rw [if_neg (by omega), if_neg hn, mul_zero]
  have hmx : m * x' = x := by
    apply laurent_ext_of_co_eq L
    funext j n
    rw [co_mul_of_single_support L j (i0 j) (fun i hi => by rw [rm]; simp only [hfm]; rw [if_neg hi]) n, rm, rx]
    simp only [hfm, hfx]
    rw [if_pos trivial, sub_add_cancel, mul_div_assoc']
    exact mul_div_cancel_left₀ _ (hi0 j)
  have hpq : p * q = 1 := by
    apply laurent_ext_of_co_eq L
    funext j n
    have h1 := L.mu p q j n
    rw [rp, rq] at h1
    have h2 := hasSum_int_of_antidiagonal_inverse (fun n : ℕ => fx j (n : ℤ)) (Q j) (hQ j) n
    have e : (fun i => fp j i * fq j (n - i)) = (fun i : ℤ => (if 0 ≤ i then fx j ((i.toNat : ℕ) : ℤ) else 0) *
        (if 0 ≤ n - i then Q j (n - i).toNat else 0)) := by
      funext i
      simp only [hfp, hfq]
      by_cases hi : 0 ≤ i
      · rw [if_pos hi, if_pos hi, Int.toNat_of_nonneg hi]
      · rw [if_neg hi, if_neg hi]
    rw [e] at h1
    rw [h1.unique h2, laurent_co_one]
  have hxpv : x' = p + v := by
    apply laurent_ext_of_co_eq L
    rw [map_add, rx, rp, rv]
    funext j i
    simp only [Pi.add_apply, hfp, hfv]
    by_cases hi : 0 ≤ i
    · rw [if_pos hi, if_neg (by omega), add_zero]
    · rw [if_neg hi, if_pos (by omega), zero_add]
  have hv : ‖v‖ ≤ ρ := (L.nr v ρ hρ0).2 (fun j i => by
    rw [rv]; simp only [hfv]; split_ifs with hi
    · have := hgap j (i + i0 j) (by omega)
      simp only [hfx]; rw [norm_div, div_le_iff₀ (hcp j)]; exact this
    · rw [norm_zero]; exact hρ0)
  have hq : ‖q‖ ≤ 1 := (L.nr q 1 zero_le_one).2 (fun j i => by
    rw [rq]; simp only [hfq]; split_ifs
    · exact hQ1 j _
    · rw [norm_zero]; exact zero_le_one)
  have hqv : ‖-(q * v)‖ < 1 := by
    rw [norm_neg]
    calc ‖q * v‖ ≤ ‖q‖ * ‖v‖ := norm_mul_le q v
      _ ≤ 1 * ρ := mul_le_mul hq hv (norm_nonneg _) zero_le_one
      _ < 1 := by rw [one_mul]; exact hρ1
  have hu : IsUnit (1 + q * v) := by
    have := isUnit_one_sub_of_norm_lt_one hqv
    rwa [sub_neg_eq_add] at this
  have hx2 : x' = p * (1 + q * v) := by
    rw [hxpv, mul_add, mul_one, ← mul_assoc, hpq, one_mul]
  rw [← hmx, hx2]
  exact (isUnit_iff_exists_inv.2 ⟨m', hmm⟩).mul ((isUnit_iff_exists_inv.2 ⟨q, hpq⟩).mul hu)
end PadicSections.G.LocalCurveModels
