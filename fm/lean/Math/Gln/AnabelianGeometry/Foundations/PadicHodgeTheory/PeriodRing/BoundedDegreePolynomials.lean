import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.GeneratorPowerNorms
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]}
  {k : FinitePadicSubfield l} {ϖ : k.1} {q : ℕ} {R : Type} [NormedCommRing R]

def IsPolyDegreeLE (D : BmaxPeriodRing O sh k ϖ q R) (X : R) (d : ℕ) (z : R) : Prop :=
  ∃ P : Polynomial D.A, P.natDegree ≤ d ∧ z = Polynomial.eval₂ D.A.subtype X P

variable (D : BmaxPeriodRing O sh k ϖ q R) (X : R)

theorem isPolyDegreeLE_mono {d d' : ℕ} {z : R} (h : d ≤ d') (hz : IsPolyDegreeLE D X d z) : IsPolyDegreeLE D X d' z := by
  obtain ⟨P, hP, rfl⟩ := hz; exact ⟨P, hP.trans h, rfl⟩

theorem isPolyDegreeLE_add {d : ℕ} {z z' : R} (hz : IsPolyDegreeLE D X d z) (hz' : IsPolyDegreeLE D X d z') :
    IsPolyDegreeLE D X d (z + z') := by
  obtain ⟨P, hP, rfl⟩ := hz; obtain ⟨P', hP', rfl⟩ := hz'
  exact ⟨P + P', (Polynomial.natDegree_add_le _ _).trans (max_le hP hP'), by rw [Polynomial.eval₂_add]⟩

theorem isPolyDegreeLE_neg {d : ℕ} {z : R} (hz : IsPolyDegreeLE D X d z) : IsPolyDegreeLE D X d (-z) := by
  obtain ⟨P, hP, rfl⟩ := hz
  exact ⟨-P, by rw [Polynomial.natDegree_neg]; exact hP, by rw [Polynomial.eval₂_neg]⟩

theorem isPolyDegreeLE_zero (d : ℕ) : IsPolyDegreeLE D X d 0 := ⟨0, by simp, by simp⟩

theorem isPolyDegreeLE_sum {ι : Type} (s : Finset ι) (f : ι → R) (d : ℕ) (h : ∀ i ∈ s, IsPolyDegreeLE D X d (f i)) :
    IsPolyDegreeLE D X d (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using isPolyDegreeLE_zero D X d
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact isPolyDegreeLE_add D X (h a (Finset.mem_cons_self a s)) (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

theorem isPolyDegreeLE_mul {d d' : ℕ} {z z' : R} (hz : IsPolyDegreeLE D X d z) (hz' : IsPolyDegreeLE D X d' z') :
    IsPolyDegreeLE D X (d + d') (z * z') := by
  obtain ⟨P, hP, rfl⟩ := hz; obtain ⟨P', hP', rfl⟩ := hz'
  exact ⟨P * P', Polynomial.natDegree_mul_le.trans (add_le_add hP hP'), by rw [Polynomial.eval₂_mul]⟩

theorem isPolyDegreeLE_const (a : D.A) : IsPolyDegreeLE D X 0 (a : R) := ⟨Polynomial.C a, by simp, by simp⟩

theorem isPolyDegreeLE_X : IsPolyDegreeLE D X 1 X := ⟨Polynomial.X, Polynomial.natDegree_X_le, by simp⟩

theorem isPolyDegreeLE_pow {d : ℕ} {z : R} (hz : IsPolyDegreeLE D X d z) (m : ℕ) : IsPolyDegreeLE D X (d * m) (z ^ m) := by
  induction m with
  | zero => simpa using isPolyDegreeLE_const D X 1
  | succ m ih => rw [pow_succ, Nat.mul_succ]; exact isPolyDegreeLE_mul D X ih hz

theorem exists_coeffs_of_isPolyDegreeLE {d : ℕ} {z : R} (hz : IsPolyDegreeLE D X d z) :
    ∃ c : ℕ → R, (∀ r, c r ∈ D.A) ∧ z = ∑ r ∈ Finset.range (d + 1), c r * X ^ r := by
  obtain ⟨P, hP, rfl⟩ := hz
  exact ⟨fun r => (P.coeff r : R), fun r => (P.coeff r).2, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP) X⟩

theorem norm_le_one_of_isPolyDegreeLE (hXi : ∀ y, ‖X * y‖ = ‖y‖) {d : ℕ} {z : R} (hz : IsPolyDegreeLE D X d z) : ‖z‖ ≤ 1 := by
  have := D.uf.2.2.2
  obtain ⟨c, hc, rfl⟩ := exists_coeffs_of_isPolyDegreeLE D X hz
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun r _ => ?_
  rw [mul_comm, norm_pow_mul_of_norm_mul_eq X hXi]
  exact bmaxPeriodRing_norm_coe_le_one D ⟨c r, hc r⟩

theorem norm_le_uniformizer_of_norm_theta_le {te : O →* D.A} {θ : R →+* ℂ_[l]} (hB : D.IsTeichmullerThetaPair te θ) (c : D.A)
    (h : ‖θ c‖ ≤ ‖(ϖ : ℂ_[l])‖) : ‖(c : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
  have hpr : D.pr (c - te (D.pr c)) = 0 := by rw [map_sub, (hB.1 _).1, sub_self]
  obtain ⟨b, hbA, hb⟩ := (D.str.2.1 _).mp hpr
  have hθ : θ c = sh (D.pr c) + ϖ * θ b := by
    have e := congrArg θ hb
    have e2 : θ (c : R) - θ (te (D.pr c) : R) = ϖ * θ b := by
      rw [← map_sub, ← hB.2.1 ϖ, ← map_mul]; exact e
    rw [(hB.1 _).2] at e2
    linear_combination e2
  have hsh : ‖sh (D.pr c)‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
    have e : sh (D.pr c) = θ c + (-(ϖ * θ b)) := by rw [hθ]; ring
    rw [e]
    refine (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le h ?_)
    show ‖-((ϖ : ℂ_[l]) * θ b)‖ ≤ _
    rw [norm_neg, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hB.2.2 b).trans (bmaxPeriodRing_norm_coe_le_one D ⟨b, hbA⟩))
  have hmem : c ∈ Ideal.span {b : D.A | ‖sh (D.pr b)‖ ≤ ‖(ϖ : ℂ_[l])‖} ^ 1 := by
    rw [pow_one]; exact Ideal.subset_span hsh
  simpa using (D.idl c 1).mpr hmem
end
end PadicSections.G.HilbertFormsHodgeTate
