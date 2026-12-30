import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.InertiaGroupMean
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.PositiveDegreeCharacters
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.FieldOfMotives
import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.Char

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations QuaternionForms
open Automorphic (IsChar isChar_iff)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top
open Well

namespace Good
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {t : K →+* PadicAlgCl p} {v : Pl K}

theorem sp_eq {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) (Q : ℝ) (j : ℕ) (c : Lie.S3) : (a.map (sp Q j c)).sum = FunctorialLifts₂.ps j a :=
  congrArg _ (Multiset.map_congr rfl fun z hz => by simp [sp, h z hz, spinChar_zero])

theorem deg_pow {g : CompletionLanglandsSubgroup t} (h : WeilGroup.deg g.1.1 = primeDegreeK v) (j : ℕ) : WeilGroup.deg (g ^ j).1.1 = primeDegreeK v * j :=
  Local.Fields.deg_pow.trans (by rw [h, mul_comm])

theorem unr (o : IsOpen (CompletionLanglandsSubgroup t : Set (LG p))) (dg : Deg t v) {F : LG p → ℂ} {a : Multiset ℂ} (hF : IsChar a.card fun g : CompletionLanglandsSubgroup t => F g) (hL : HasArtinLFactor t v F a)
    (h : ∀ z ∈ a, ‖z‖ = 1) : Unr t v F a := by
  obtain ⟨ρ, c, e⟩ := isChar_iff.1 hF
  obtain ⟨_, ν, _, _, m⟩ := exists_mean o
  replace m := m v F a hL
  simp only [sp_eq h, ← e] at m
  obtain ⟨g₀, hg, d₀⟩ := dg.2
  lift g₀ to CompletionLanglandsSubgroup t using hg
  have back : ∀ B : Matrix _ _ ℂ, (∀ j : ℕ+, ((ρ g₀ ^ (j : ℕ)).val * B).trace = FunctorialLifts₂.ps j a) → B.trace = a.card := fun B hB => by
    simpa using Pos.back_sum (ρ g₀) B a id 1 h (by simpa [FunctorialLifts₂.ps] using hB)
  have tr : ∀ U : Matrix _ _ ℂ, (U * of fun i k => ∫ τ, (ρ (ι τ)).val i k ∂ν).trace = ∫ τ, (U * (ρ (ι τ)).val).trace ∂ν := fun U => by
    have int : ∀ i k, Integrable (fun τ => U i k * (ρ (ι τ)).val k i) ν := fun i k =>
      Factors.integrable ν (continuous_const.mul ((continuous_subtype_val.comp (c.comp continuous_ι)).matrix_elem k i))
    simp only [trace, diag, mul_apply, of_apply, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => int i k, integral_finsetSum _ fun k _ => int _ k,
      integral_const_mul]
  have one : ∀ τ, ρ (ι τ) = 1 := fun τ => by
    have b := back _ fun j => (tr _).trans (by simpa using m _ j (deg_pow d₀ j))
    rw [← one_mul (of _), tr] at b
    have n : ∀ τ, ‖(ρ (ι τ)).val.trace‖ ≤ a.card := fun τ => e _ ▸ hF.norm_le _
    have r := re_eq_zero ν (f := fun τ => a.card - (ρ (ι τ)).val.trace) (by fun_prop) (fun τ => by simpa using (re_le_norm _).trans (n τ))
      (by rw [integral_sub (integrable_const _) (Factors.integrable ν (by fun_prop))]; simpa [sub_eq_zero] using b.symm) τ
    simp only [sub_re, natCast_re, sub_eq_zero] at r
    refine SlidingFunctions.Consequences.eq_one_of_trace (Complex.ext r.symm ?_)
    simpa using (re_eq_norm.1 ((re_le_norm _).antisymm ((n τ).trans r.le))).2.symm
  simp only [map_mul, one, mul_one, integral_const, probReal_univ, one_smul] at m
  intro g hg j hj
  lift g to CompletionLanglandsSubgroup t using hg
  rw [← e]
  obtain rfl | hj' := j.eq_zero_or_pos
  · refine (back _ fun j => ?_).trans (by simp [FunctorialLifts₂.ps])
    simpa using m (g₀ ^ (j : ℕ) * g) j ((congrArg₂ (· + ·) (deg_pow d₀ j) hj).trans (by simp))
  · exact m g ⟨j, hj'⟩ hj
end Good

theorem s_good : St_good := by
  intro _ M R N W K _ _ Y γ hY p t v a hv ha
  obtain ⟨A, -, T, L⟩ := R K
  obtain ⟨wa, e⟩ := A.sat Y γ hY
  obtain ⟨φ, hφ⟩ := (M.aut K γ).1 wa
  obtain ⟨dg, s⟩ := ((N K).2 p t).2 v hv
  rw [W K φ γ hφ]
  have hL := e v a ha ▸ s φ γ hφ
  obtain ⟨b, hb, e⟩ := ha
  simp only [hY.1 _, neg_zero, Real.rpow_zero, ofReal_one, mul_one, Multiset.map_id'] at e
  refine Good.unr ((L p).1.isOpen t).1 dg ?_ hL fun z hz => ?_
  · convert isChar (L p).1 t (T.dim φ γ Y hφ hY).1
    rw [e, Multiset.card_sum]
    exact Finset.sum_congr rfl fun i _ => (hb i).1
  · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 (e ▸ hz)
    exact ((M.ev K).1 _).2.2.2.1 v _ (hb i) z hi

end GeneralLinearForms.Local
