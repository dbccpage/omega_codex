import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.BinomialExpansion
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]}
  {k : FinitePadicSubfield l} {ϖ : k.1} {q : ℕ} {R : Type} [NormedCommRing R]
variable (D : BmaxPeriodRing O sh k ϖ q R) (X : R)

theorem norm_uniformizer_pow_mul_le (hXi : ∀ y, ‖X * y‖ = ‖y‖) {d : ℕ} {z : R} (hz : IsPolyDegreeLE D X d z) (s : ℕ) :
    ‖D.al ϖ ^ s * z‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ s := by
  rw [← map_pow, (D.nr _).1]
  have e : ‖((ϖ ^ s : k.1) : ℂ_[l])‖ = ‖(ϖ : ℂ_[l])‖ ^ s := by push_cast; rw [norm_pow]
  rw [e]
  exact mul_le_of_le_one_right (by positivity) (norm_le_one_of_isPolyDegreeLE D X hXi hz)

theorem norm_le_uniformizer_pow_of_expansion {te : O →* D.A} {θ : R →+* ℂ_[l]} (hB : D.IsTeichmullerThetaPair te θ) {t : O} (ht : sh t = ϖ)
    (hX : D.al ϖ * X = D.al ϖ - te t) (hθX : θ X = 0) (hXi : ∀ y, ‖X * y‖ = ‖y‖)
    (N E : ℕ) (hNE : 2 * N ≤ E) (F w : R) (hF : ‖F - X ^ E * w‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ N) :
    ∀ n j, j + n = N → (∃ P : ℕ → R, (∀ s, IsPolyDegreeLE D X (2 * s) (P s)) ∧ ∃ y, ‖y‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ N ∧
      F = ∑ s ∈ Finset.Ico j N, D.al ϖ ^ s * P s + y) → ‖F‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ N := by
  have := D.uf.2.2.2
  have hϖ : ϖ ≠ 0 := D.uf.1.1
  have hϖc : (ϖ : ℂ_[l]) ≠ 0 := by exact_mod_cast hϖ
  have hρ0 : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.mpr hϖc
  have hρ1 : ‖(ϖ : ℂ_[l])‖ ≤ 1 := D.uf.1.2.1.le
  have hmono : ∀ a b : ℕ, a ≤ b → ‖(ϖ : ℂ_[l])‖ ^ b ≤ ‖(ϖ : ℂ_[l])‖ ^ a := fun a b h =>
    pow_le_pow_of_le_one hρ0.le hρ1 h
  have hsumle : ∀ (j : ℕ) (P : ℕ → R), (∀ s, IsPolyDegreeLE D X (2 * s) (P s)) →
      ‖∑ s ∈ Finset.Ico j N, D.al ϖ ^ s * P s‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ j := fun j P hP =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun s hs =>
      (norm_uniformizer_pow_mul_le D X hXi (hP s) s).trans (hmono j s (Finset.mem_Ico.mp hs).1)
  intro n
  induction n with
  | zero =>
    rintro j hj ⟨P, -, y, hy, hFe⟩
    simp only [add_zero] at hj
    subst hj
    rw [hFe, Finset.Ico_self, Finset.sum_empty, zero_add]; exact hy
  | succ n ih =>
    rintro j hj ⟨P, hP, y, hy, hFe⟩
    have hjN : j < N := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hjN] at hFe
    set Rest := ∑ s ∈ Finset.Ico (j + 1) N, D.al ϖ ^ s * P s with hRest
    have hRn : ‖Rest‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (j + 1) := hsumle (j + 1) P hP
    have hFn : ‖F‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ j := by
      rw [hFe]
      refine (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le ?_ (hy.trans (hmono _ _ hjN.le)))
      refine (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le (norm_uniformizer_pow_mul_le D X hXi (hP j) j) ?_)
      exact hRn.trans (hmono _ _ (Nat.le_succ j))
    have hXw : ‖X ^ E * w‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ j := by
      have e : X ^ E * w = F + (-(F - X ^ E * w)) := by ring
      rw [e]
      refine (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le hFn ?_)
      show ‖-(F - X ^ E * w)‖ ≤ _
      rw [norm_neg]; exact hF.trans (hmono _ _ hjN.le)
    have hpj0 : ϖ ^ j ≠ 0 := pow_ne_zero _ hϖ
    set w' := D.al (ϖ ^ j)⁻¹ * w with hw'def
    have hw' : w = D.al ϖ ^ j * w' := by
      rw [hw'def, ← mul_assoc, ← map_pow, ← map_mul, mul_inv_cancel₀ hpj0, map_one, one_mul]
    have key : D.al ϖ ^ j * (P j - X ^ E * w') = (F - X ^ E * w) + (-Rest) + (-y) := by
      rw [hFe, hw']; ring
    have hkn : ‖D.al ϖ ^ j * (P j - X ^ E * w')‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (j + 1) := by
      rw [key]
      refine (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le ?_ ?_)
      · refine (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le (hF.trans (hmono _ _ hjN)) ?_)
        show ‖-Rest‖ ≤ _
        rw [norm_neg]; exact hRn
      · show ‖-y‖ ≤ _
        rw [norm_neg]; exact hy.trans (hmono _ _ hjN)
    have hsmall : ‖P j - X ^ E * w'‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
      rw [← map_pow, (D.nr _).1] at hkn
      have e : ‖((ϖ ^ j : k.1) : ℂ_[l])‖ = ‖(ϖ : ℂ_[l])‖ ^ j := by push_cast; rw [norm_pow]
      rw [e, pow_succ] at hkn
      exact le_of_mul_le_mul_left hkn (by positivity)
    obtain ⟨z', hz', hPz⟩ := exists_isPolyDegreeLE_succ_eq_uniformizer_mul D X hB ht hX hθX hXi (hP j) (by omega) hsmall
    by_cases hj1 : j + 1 < N
    · refine ih (j + 1) (by omega) ⟨fun s => if s = j + 1 then P s + z' else P s, fun s => ?_, y, hy, ?_⟩
      · by_cases hs : s = j + 1
        · simp only [hs, if_true]
          exact isPolyDegreeLE_add D X (hP _) (isPolyDegreeLE_mono D X (by omega) hz')
        · simp only [hs, if_false]; exact hP s
      · rw [Finset.sum_eq_sum_Ico_succ_bot hj1]
        beta_reduce
        rw [if_pos rfl]
        have e2 : ∑ s ∈ Finset.Ico (j + 1 + 1) N, D.al ϖ ^ s * (if s = j + 1 then P s + z' else P s) =
            ∑ s ∈ Finset.Ico (j + 1 + 1) N, D.al ϖ ^ s * P s :=
          Finset.sum_congr rfl fun s hs => by
            rw [if_neg (by have := (Finset.mem_Ico.mp hs).1; omega)]
        rw [e2, hFe, hRest, Finset.sum_eq_sum_Ico_succ_bot hj1, hPz]
        ring
    · have hjN' : j + 1 = N := by omega
      refine ih (j + 1) (by omega) ⟨P, hP, D.al ϖ ^ N * z' + y, ?_, ?_⟩
      · refine (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le (norm_uniformizer_pow_mul_le D X hXi hz' N) hy)
      · have hE : Finset.Ico (j + 1) N = ∅ := by rw [hjN']; exact Finset.Ico_self N
        rw [hE, Finset.sum_empty, zero_add, hFe]
        rw [hRest, hE, Finset.sum_empty, hPz, ← hjN']
        ring
end
end PadicSections.G.HilbertFormsHodgeTate
