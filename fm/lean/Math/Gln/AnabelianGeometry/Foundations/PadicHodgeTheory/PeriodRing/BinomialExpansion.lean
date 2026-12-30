import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.BoundedDegreePolynomials
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]}
  {k : FinitePadicSubfield l} {ϖ : k.1} {q : ℕ} {R : Type} [NormedCommRing R]
variable (D : BmaxPeriodRing O sh k ϖ q R) (X : R)

theorem exists_isPolyDegreeLE_one_eq_uniformizer_mul {te : O →* D.A} {θ : R →+* ℂ_[l]} (hB : D.IsTeichmullerThetaPair te θ) {t : O} (ht : sh t = ϖ)
    (hX : D.al ϖ * X = D.al ϖ - te t) (c : D.A) (h : ‖(c : R)‖ ≤ ‖(ϖ : ℂ_[l])‖) :
    ∃ z, IsPolyDegreeLE D X 1 z ∧ (c : R) = D.al ϖ * z := by
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  have hϖc : (ϖ : ℂ_[l]) ≠ 0 := by exact_mod_cast D.uf.1.1
  have htne : (t : B) ≠ 0 := by intro h0; rw [h0, map_zero] at ht; exact hϖc ht.symm
  have hmem : c ∈ Ideal.span {b : D.A | ‖sh (D.pr b)‖ ≤ ‖(ϖ : ℂ_[l])‖} := by
    have := (D.idl c 1).mp (by simpa using h)
    simpa using this
  refine Submodule.span_induction (p := fun (c : D.A) _ => ∃ z, IsPolyDegreeLE D X 1 z ∧ (c : R) = D.al ϖ * z)
    ?_ ?_ ?_ ?_ hmem
  · intro b hb
    have hb0 : (D.pr b : B) / t ∈ O := by
      rw [hT.mem, map_div₀, ht, norm_div, div_le_one (norm_pos_iff.mpr hϖc)]; exact hb
    let b0 : O := ⟨_, hb0⟩
    have hpr : D.pr (b - te t * te b0) = 0 := by
      rw [map_sub, map_mul, (hB.1 t).1, (hB.1 b0).1, sub_eq_zero]
      apply Subtype.ext
      change (D.pr b : B) = (t : B) * ((D.pr b : B) / t)
      field_simp
    obtain ⟨a, haA, ha⟩ := (D.str.2.1 _).mp hpr
    have ha' : (b : R) - (te t : R) * (te b0 : R) = D.al ϖ * a := ha
    refine ⟨a + (te b0 : R) + (-(te b0 : R)) * X, ?_, by linear_combination ha' + (te b0 : R) * hX⟩
    refine isPolyDegreeLE_add D X (isPolyDegreeLE_mono D X (Nat.zero_le 1) (isPolyDegreeLE_add D X (isPolyDegreeLE_const D X ⟨a, haA⟩) (isPolyDegreeLE_const D X _))) ?_
    simpa using isPolyDegreeLE_mul D X (isPolyDegreeLE_const D X (-(te b0))) (isPolyDegreeLE_X D X)
  · exact ⟨0, isPolyDegreeLE_zero D X 1, by simp⟩
  · rintro x y - - ⟨zx, hzx, ex⟩ ⟨zy, hzy, ey⟩
    exact ⟨zx + zy, isPolyDegreeLE_add D X hzx hzy, by push_cast; rw [ex, ey, mul_add]⟩
  · rintro a x - ⟨zx, hzx, ex⟩
    refine ⟨(a : R) * zx, by simpa using isPolyDegreeLE_mul D X (isPolyDegreeLE_const D X a) hzx, ?_⟩
    rw [smul_eq_mul, Subring.coe_mul, ex]; ring

theorem norm_coeff_le_of_norm_sum_sub_le {te : O →* D.A} {θ : R →+* ℂ_[l]} (hB : D.IsTeichmullerThetaPair te θ) (hθX : θ X = 0)
    (hXi : ∀ y, ‖X * y‖ = ‖y‖) : ∀ (n E : ℕ) (c : ℕ → R) (w : R), n ≤ E → (∀ r, c r ∈ D.A) →
      ‖∑ r ∈ Finset.range n, c r * X ^ r - X ^ E * w‖ ≤ ‖(ϖ : ℂ_[l])‖ → ∀ r < n, ‖c r‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
  have := D.uf.2.2.2
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ r hr; omega
  | succ n ih =>
    intro E c w hE hc h r hr
    obtain ⟨E', rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
    rw [Finset.sum_range_succ'] at h
    have h0 : ‖c 0‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
      apply norm_le_uniformizer_of_norm_theta_le D hB ⟨c 0, hc 0⟩
      have h' := (hB.2.2 _).trans h
      simpa [map_sum, hθX] using h'
    have hrest : ‖∑ r ∈ Finset.range n, c (r + 1) * X ^ r - X ^ E' * w‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
      have e : X * (∑ r ∈ Finset.range n, c (r + 1) * X ^ r - X ^ E' * w) =
          (∑ r ∈ Finset.range n, c (r + 1) * X ^ (r + 1) + c 0 * X ^ 0 - X ^ (E' + 1) * w) + (-(c 0)) := by
        rw [mul_sub, Finset.mul_sum]
        simp only [pow_succ, pow_zero, mul_one]
        rw [show ∑ i ∈ Finset.range n, X * (c (i + 1) * X ^ i) = ∑ i ∈ Finset.range n, c (i + 1) * (X ^ i * X) from
          Finset.sum_congr rfl fun i _ => by ring]
        ring
      rw [← hXi, e]
      refine (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le h ?_)
      show ‖-(c 0)‖ ≤ _
      rw [norm_neg]; exact h0
    rcases r with _ | r
    · exact h0
    · exact ih E' (fun r => c (r + 1)) w (by omega) (fun r => hc _) hrest r (by omega)

theorem exists_isPolyDegreeLE_succ_eq_uniformizer_mul {te : O →* D.A} {θ : R →+* ℂ_[l]} (hB : D.IsTeichmullerThetaPair te θ) {t : O} (ht : sh t = ϖ)
    (hX : D.al ϖ * X = D.al ϖ - te t) (hθX : θ X = 0) (hXi : ∀ y, ‖X * y‖ = ‖y‖)
    {d E : ℕ} {z w : R} (hz : IsPolyDegreeLE D X d z) (hdE : d < E) (h : ‖z - X ^ E * w‖ ≤ ‖(ϖ : ℂ_[l])‖) :
    ∃ z', IsPolyDegreeLE D X (d + 1) z' ∧ z = D.al ϖ * z' := by
  obtain ⟨c, hc, rfl⟩ := exists_coeffs_of_isPolyDegreeLE D X hz
  have hcs := norm_coeff_le_of_norm_sum_sub_le D X hB hθX hXi (d + 1) E c w hdE hc h
  have ex : ∀ r, ∃ z, IsPolyDegreeLE D X 1 z ∧ (r < d + 1 → c r = D.al ϖ * z) := fun r => by
    by_cases hr : r < d + 1
    · obtain ⟨z, hz1, hz2⟩ := exists_isPolyDegreeLE_one_eq_uniformizer_mul D X hB ht hX ⟨c r, hc r⟩ (hcs r hr)
      exact ⟨z, hz1, fun _ => hz2⟩
    · exact ⟨0, isPolyDegreeLE_zero D X 1, fun h' => absurd h' hr⟩
  choose g hg1 hg2 using ex
  refine ⟨∑ r ∈ Finset.range (d + 1), g r * X ^ r, isPolyDegreeLE_sum D X _ _ _ fun r hr => ?_, ?_⟩
  · have hr' := Finset.mem_range.mp hr
    exact isPolyDegreeLE_mono D X (by omega) (isPolyDegreeLE_mul D X (hg1 r) (isPolyDegreeLE_pow D X (isPolyDegreeLE_X D X) r))
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr => by rw [hg2 r (Finset.mem_range.mp hr), mul_assoc]

theorem exists_isPolyDegreeLE_one_sub_pow_eq : ∀ n : ℕ, 2 ≤ n → ∃ Hh, IsPolyDegreeLE D X (n - 2) Hh ∧ (1 - X) ^ n = 1 - n * X + X ^ 2 * Hh := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, by simpa using isPolyDegreeLE_const D X 1, by push_cast; ring⟩
  | succ n hn ih =>
    obtain ⟨Hh, hH, e⟩ := ih
    refine ⟨(n : R) + Hh + (-(X * Hh)), ?_, by rw [pow_succ, e]; push_cast; ring⟩
    have hn' : (n : R) = ((n : D.A) : R) := by simp
    refine isPolyDegreeLE_add D X (isPolyDegreeLE_add D X ?_ (isPolyDegreeLE_mono D X (by omega) hH)) (isPolyDegreeLE_neg D X ?_)
    · rw [hn']; exact isPolyDegreeLE_mono D X (Nat.zero_le _) (isPolyDegreeLE_const D X _)
    · exact isPolyDegreeLE_mono D X (by omega) (isPolyDegreeLE_mul D X (isPolyDegreeLE_X D X) hH)
end
end PadicSections.G.HilbertFormsHodgeTate
