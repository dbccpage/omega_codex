import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Zeros
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Characters
import Gln.GaussianModel.Foundations.Zeros.Margin.PositiveTrace

open Filter Complex MeasureTheory Set
open GaussianFoundations GaussianFoundations.Zeros QuaternionForms.Cone
open GaussianFoundations.SlidingFunctions.Consequences (transform)
open Automorphic (IsChar)
open scoped ContDiff Topology

noncomputable section
namespace GeneralLinearForms.B.pos
variable {Z : Flow}

theorem τ_sum (S : Spectrum Z) {ι : Type} {A : ι → Z → ℝ} (h : ∀ i, A i ∈ flowTestFunctions Z) (r : ι → ℝ) (s : Finset ι) : S.τ (∑ i ∈ s, r i • A i) = ∑ i ∈ s, r i * S.τ (A i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using S.isTrace.smul 0 (zero_mem _)
  | cons i s _ ih => rw [Finset.sum_cons, Finset.sum_cons, S.isTrace.add (Submodule.smul_mem _ _ (h i)) (sum_mem fun i _ => Submodule.smul_mem _ _ (h i)), S.isTrace.smul _ (h i), ih]

theorem integral_le {f : Z → ℝ} {g : ℝ → ℝ} (hg : Integrable g) (h0 : 0 ≤ f) (h : ∀ z, f z ≤ g (Z.pos z)) : ∫ z, f z ≤ ∫ ξ, g ξ := by
  have m := Z.measurePreserving_pos
  rw [← m.map_eq, integral_map m.aemeasurable (m.map_eq ▸ hg.1)]
  exact integral_mono_of_nonneg (.of_forall h0) (m.integrable_comp_of_integrable hg) (.of_forall h)

theorem hasSum_shift {N : ℕ} {n : Fin N → ℝ → ℕ} {f : ℝ → ℝ} {a t : Fin N → ℝ} (r : Fin N → ℝ) (h : ∀ i, HasSum (fun γ => n i γ * f (γ - t i)) (a i)) :
    HasSum (fun x => (∑ i, r i * n i (x + t i)) * f x) (∑ i, r i * a i) := by
  simp_rw [Finset.sum_mul, mul_assoc]
  exact hasSum_sum fun i _ => HasSum.mul_left _ (by simpa [Function.comp_def] using (Equiv.addRight (t i)).hasSum_iff.2 (h i))

end pos
open pos zeros

theorem s_pos : St_pos := fun ⟨c, hz⟩ ⟨c', hr⟩ Z κ S A ⟨⟨𝓔, _, hS⟩, _⟩ h => ⟨c + c', fun N d φ r t hφ h1 h0 => by
  have ok i := (h _ _ (hφ i)).1
  set B := ∑ i, |r i| * d i
  have := hz (fun x => ∑ i, r i * (A (φ i)).n (x + t i)) B (Finset.sum_nonneg fun _ _ => by positivity) ?_ fun b hb hc b0 => ?_
  · rw [(hasSum_shift r fun i => (ok i).ratio (t i)).tsum_eq] at this
    rw [add_mul, ← sub_le_iff_le_add, Finset.mul_sum _ _ c', ← Finset.sum_sub_distrib]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) this
    have := (neg_le_abs _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hr _ _ (t i) (ok i)) (abs_nonneg (r i))))
    linarith
  · refine (hasSum_shift (f := fun x => (1 + x ^ 2)⁻¹) (fun i => |r i|) fun i => ((ok i).sparse (t i)).hasSum).summable.of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    exact mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])) (by positivity)
  have sp i := (h _ _ (hφ i)).2 _ (smooth hb (t i)) (compact hc (t i))
  set F : Z → ℝ := fun u => ∑ i, r i * (φ i u * exp (-(t i * Z.pos u * I))).re
  have FB u : F u ≤ B := Finset.sum_le_sum fun i _ => (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left
    ((abs_re_le_norm _).trans (by simpa [norm_exp] using (hφ i).norm_le u)) (abs_nonneg _)))
  have e : ∑ i, r i • (fun z => (test b (t i) (Z.pos z) * φ i z).re) = fun z => F z * (b (Z.pos z) * Real.exp (-Z.pos z / 2)) := by
    ext z
    simp only [F, Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, smul_eq_mul, mul_assoc (r _), ← re_mul_ofReal, test]
    congr! 3
    push_cast
    rw [mul_left_comm, mul_assoc (φ _ _), ← exp_add, mul_assoc, mul_comm (φ _ _)]
    congr 3; ring
  have p : 0 ≤ fun z => F z * (b (Z.pos z) * Real.exp (-Z.pos z / 2)) := fun z => mul_nonneg (h0 z) (mul_nonneg (b0 _) (Real.exp_pos _).le)
  have M := GaussianFoundations.SlidingFunctions.Consequences.maximum_principle hS (sum_mem fun i _ => Submodule.smul_mem _ (r i) (sp i).1) (e ▸ p)
    (by rw [e]; simp [F, Z.pos_one, (hφ _).map_one, h1])
  rw [τ_sum S fun i => (sp i).1, e, Finset.mul_sum] at M
  rw [(hasSum_shift (f := fun x => ∫ ξ, b ξ * Real.cos (x * ξ)) r fun i => by simpa only [← re_transform hb hc (t i), sub_add_cancel] using (sp i).2).tsum_eq]
  have i1 := int hb hc (h := fun ξ => Real.exp (-ξ / 2)) (by fun_prop)
  have i2 := int hb hc (h := fun ξ => Real.exp (ξ / 2)) (by fun_prop)
  simp_rw [mul_left_comm (r _), mul_add, integral_add i1 i2, mul_add, ← integral_const_mul]
  refine M.trans (add_le_add (integral_le (i1.const_mul B) p fun z => ?_) (integral_le (i2.const_mul B) (fun z => mul_nonneg (Z.exp_pos z).le (p z)) fun z => ?_))
  · exact mul_le_mul_of_nonneg_right (FB z) (mul_nonneg (b0 _) (Real.exp_pos _).le)
  · rw [Flow.exp, mul_left_comm, mul_left_comm (Real.exp _), ← Real.exp_add, show Z.pos z + -Z.pos z / 2 = Z.pos z / 2 by ring]
    exact mul_le_mul_of_nonneg_right (FB z) (mul_nonneg (b0 _) (Real.exp_pos _).le)⟩

end GeneralLinearForms.B
