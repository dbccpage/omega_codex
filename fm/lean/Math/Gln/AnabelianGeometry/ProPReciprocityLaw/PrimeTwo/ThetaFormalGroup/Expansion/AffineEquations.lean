import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Expansion.Hensel

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Expansion
open MvPowerSeries ProP.Family
open ProP.Count (Mat)
open ProP.Comparison.Series (isBound_norm)

variable {ι : ℂ ≃+* ℂ_[2]} {g k n : ℕ} {Ω : Mat g ℂ} (M : Model ι Ω) {f u : (Fin (g + g) → ℂ) → ℂ}
  {κ : Type} {w : κ → (Fin (g + g) → ℂ) → ℂ} {P : MvPolynomial κ (Charts.integers ι)}

abbrev placeAlgebra (ι : ℂ ≃+* ℂ_[2]) : Algebra (Charts.integers ι) ℂ_[2] :=
  ((ι : ℂ →+* ℂ_[2]).comp (Charts.integers ι).subtype).toAlgebra

attribute [local instance] placeAlgebra

theorem norm_algebraMap_le (c : Charts.integers ι) : ‖algebraMap _ ℂ_[2] c‖ ≤ 1 := (Charts.mem_integers ι).1 c.2

theorem aeval_value (w : κ → (Fin (g + g) → ℂ) → ℂ) (P : MvPolynomial κ (Charts.integers ι)) (x) :
    P.aeval (fun i => ι (w i x)) = ι (P.aeval w x) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C]; rfl
  | _ => simp [*]

theorem supLE_aeval (hw : ∀ i, SupLE ι 1 (w i)) (P : MvPolynomial κ (Charts.integers ι)) : SupLE ι 1 (P.aeval w) :=
  fun x => aeval_value w P _ ▸ bound_aeval norm_algebraMap_le (isBound_norm ℂ_[2] ℂ_[2]) (hw · x) P

theorem aeval_mem (hw : ∀ i, w i ∈ ofDegree Ω 1) (hP : P.IsHomogeneous n) : P.aeval w ∈ ofDegree Ω n := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun d hd => (ofDegree Ω n).smul_mem (P.coeff d : ℂ) ?_
  rw [hP.degree_eq_sum_deg_support hd, ofDegree, Finset.sum_smul]
  exact SetLike.prod_mem_graded _ _ _ fun i _ => pow_mem_ofDegree (hw i) _

theorem series_aeval (hw : ∀ i, AnalyticAt ℂ (w i) 0) (P : MvPolynomial κ (Charts.integers ι)) :
    AnalyticAt ℂ (P.aeval w) 0 ∧ M.series (P.aeval w) = P.aeval fun i => M.series (w i) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply]; exact ⟨analyticAt_const, M.series_const c⟩
  | add P Q hP hQ => simp [hP.1.add hQ.1, M.series_add hP.1 hQ.1, hP.2, hQ.2]
  | mul_X P i hP => simp [hP.1.mul (hw i), M.series_mul hP.1 (hw i), hP.2]

def affine (k : ℕ) (f : (Fin (g + g) → ℂ) → ℂ) : MvPowerSeries (Fin g) ℂ_[2] :=
  M.series f * (M.series (M.form none))⁻¹ ^ k

theorem constantCoeff_affine (k f) : constantCoeff (affine M k f) = ι (f 0) := by
  simp [affine, constantCoeff_series, form_origin]

theorem affine_form (j) : affine M 1 (M.form j) = j.elim 1 X := by
  rw [affine, pow_one]
  cases j
  exacts [MvPowerSeries.mul_inv_cancel _ (by simp [constantCoeff_series, form_origin]), M.quotient_form _]

theorem quotient_mul_affine (k f) (hu : u 0 = 1) : M.quotient f u * affine M k u = affine M k f := by
  rw [quotient, affine, mul_assoc, ← mul_assoc _ (M.series u),
    MvPowerSeries.inv_mul_cancel _ (by simp [constantCoeff_series, hu]), one_mul, affine]

theorem quotient_pow (k f) : M.quotient f (M.form none ^ k) = affine M k f := by
  have one := affine_form M none
  rw [affine, pow_one] at one
  rw [← quotient_mul_affine M k f (u := M.form none ^ k) (by simp [form_origin]), affine,
    M.series_pow ((form_mem M _).1 0), ← mul_pow, one]
  simp

theorem affine_zero (k) : affine M k 0 = 0 := by simp [affine, Pi.zero_def, series_const]

theorem affine_mul (hf : f ∈ ofDegree Ω k) (hu : u ∈ ofDegree Ω n) :
    affine M (k + n) (f * u) = affine M k f * affine M n u := by
  simp only [affine, M.series_mul (hf.1 0) (hu.1 0)]
  ring

theorem affine_sub (hf : f ∈ ofDegree Ω k) (hu : u ∈ ofDegree Ω k) :
    affine M k (f - u) = affine M k f - affine M k u := by
  rw [eq_sub_iff_add_eq, affine, affine, ← add_mul, ← M.series_add ((sub_mem hf hu).1 0) (hu.1 0), sub_add_cancel, affine]

theorem affine_sum (hw : ∀ i, w i ∈ ofDegree Ω k) (c : κ → ℂ) (S : Finset κ) :
    affine M k (∑ i ∈ S, c i • w i) = ∑ i ∈ S, ι (c i) • affine M k (w i) := by
  have mem (i) := Submodule.smul_mem _ (c i) (hw i)
  induction S using Finset.cons_induction with
  | empty => exact affine_zero M k
  | cons i S _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    simp only [affine, M.series_add ((mem i).1 0) ((Submodule.sum_mem _ (t := S) fun j _ => mem j).1 0),
      M.series_smul ((hw i).1 0), smul_eq_C_mul]
    ring

theorem affine_aeval (hw : ∀ i, w i ∈ ofDegree Ω 1) (hP : P.IsHomogeneous n) :
    affine M n (P.aeval w) = P.aeval fun i => affine M 1 (w i) := by
  simp only [affine, pow_one, aeval_mul_of_isHomogeneous hP, (series_aeval M (fun i => (hw i).1 0) P).2]

structure Presentation where
  n : ℕ
  w : Option (Fin g) ⊕ Fin n → (Fin (g + g) → ℂ) → ℂ
  equation : Option (Fin g) ⊕ Fin n → MvPolynomial (Option (Fin g) ⊕ Fin n) (Charts.integers ι)
  degree : Option (Fin g) ⊕ Fin n → ℕ
  w_inl : ∀ j, w (.inl j) = M.form j
  isForm : ∀ i, ∃ s, w i = thetaForm Ω s
  generates : Generates ι Ω w
  homogeneous : ∀ i, (equation i).IsHomogeneous (degree i)
  aeval_eq : ∀ i, (equation i).aeval w = 0
  jacobian : ∀ i j, ((equation i).pderiv (.inr j)).aeval (fun k => ι (w k 0)) = if i = .inr j then 1 else 0

theorem mem_of_generates (h : Generates ι Ω w) (i) : w i ∈ ofDegree Ω 1 ∧ SupLE ι 1 (w i) :=
  (h _).1 (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_tangent {s} (hs : SupLE ι 1 (thetaForm Ω s)) : ∃ c : Option (Fin g) → ℂ, (∀ j, ‖ι (c j)‖ ≤ 1) ∧
    (thetaForm Ω s - ∑ j, c j • M.form j) 0 = 0 ∧ fderiv ℂ (thetaForm Ω s - ∑ j, c j • M.form j) 0 = 0 := by
  obtain ⟨c, hc, h⟩ := M.parameters.span (s - thetaForm Ω s 0 • M.r none)
    (by simpa using hs.sub ((M.parameters.integral none).smul hs.origin)) (by simp [M.parameters.value])
  exact ⟨(·.elim (thetaForm Ω s 0) c), Option.rec hs.origin hc, by simp [form_origin],
    by simpa [form, sub_sub] using h⟩

theorem nonempty_presentation (H : HasCoordinates ι Ω) : Nonempty (Presentation M) := by
  obtain ⟨n, s, hs⟩ := H.generators
  let w := Sum.elim M.form fun i => thetaForm Ω (s i)
  have gen : Generates ι Ω w := fun f => by
    rw [← hs, Set.Sum.elim_range, Submodule.span_union, sup_of_le_right]
    exact Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (hs _).2 ⟨form_mem M j, M.parameters.integral j⟩)
  have key (i : Option (Fin g) ⊕ Fin n) : ∃ (m : ℕ) (P : MvPolynomial _ (Charts.integers ι)), P.IsHomogeneous m ∧
      P.aeval w = 0 ∧ ∀ j, (P.pderiv (.inr j)).aeval (fun k => ι (w k 0)) = if i = .inr j then 1 else 0 := by
    obtain i | i := i
    · exact ⟨0, 0, MvPolynomial.isHomogeneous_zero .., by simp⟩
    obtain ⟨c, hc, h0, h1⟩ := exists_tangent M (mem_of_generates hs i).2
    rw [show thetaForm Ω (s i) - ∑ j, c j • M.form j = ∑ k, Sum.elim (-c) (if i = · then 1 else 0) k • w k by
      simp [w, sub_eq_neg_add, -Fintype.sum_option]] at h0 h1
    obtain ⟨m, P, hP, h, k⟩ := H.jacobian _ w gen _ (by simp [hc, apply_ite, ite_le_one]) h0 h1
    exact ⟨m, P, hP, h, fun j => by simp [aeval_value, k]⟩
  choose m P hP h k using key
  exact ⟨n, w, P, m, fun _ => rfl, Sum.rec (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩, gen, hP, h, k⟩

namespace Presentation
variable {M} (E : Presentation M)

theorem mem (i) : E.w i ∈ ofDegree Ω 1 := (mem_of_generates E.generates i).1

theorem integral (i) : SupLE ι 1 (E.w i) := (mem_of_generates E.generates i).2

theorem aeval_affine (i) : (E.equation i).aeval (fun j => affine M 1 (E.w j)) = 0 := by
  rw [← affine_aeval M E.mem (E.homogeneous i), E.aeval_eq, affine_zero]

end Presentation
end MainClauses.AnabelianReciprocity.ProP.Two.Model.Expansion
