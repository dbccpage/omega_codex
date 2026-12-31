import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.HenselRoots

namespace GeneralLinearForms.Proofs₂.IdelePowersNearOne
open NumberField IsDedekindDomain RamanujanSelberg GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis
open scoped Classical

theorem inf_root {k : Type} [Field k] [NumberField k] {r : ℕ} (hr : 0 < r) (e : EE k) (he : ‖e - 1‖ < 1) :
    ∃ f : EE k, f ^ r = e := by
  refine ⟨(fun w => e.1 w ^ ((r : ℝ)⁻¹), fun w => e.2 w ^ ((r : ℂ)⁻¹)), ?_⟩
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · have h1 : ‖(e - 1).1 w‖ < 1 := (norm_le_pi_norm _ w).trans_lt ((norm_fst_le _).trans_lt he)
    have h2 : (e - 1).1 w = e.1 w - 1 := rfl
    rw [h2, Real.norm_eq_abs, abs_lt] at h1
    simp only [Prod.pow_fst, Pi.pow_apply]
    exact Real.rpow_inv_natCast_pow (by linarith) hr.ne'
  · simp only [Prod.pow_snd, Pi.pow_apply]
    exact Complex.cpow_nat_inv_pow _ hr.ne'

theorem fin_root {k : Type} [Field k] [NumberField k] (B : AdeleComponentProperties k) {r : ℕ} (hr : 0 < r) (v : Pl k)
    (x : v.adicCompletion k) (hx : x = 1 ∨ ‖x - 1‖ < ‖(r : v.adicCompletion k)‖ ^ 2) :
    ∃ y : v.adicCompletion k, y ^ r = x ∧ ‖y‖ ≤ 1 := by
  have hu : ∀ a b : v.adicCompletion k, ‖a + b‖ ≤ max ‖a‖ ‖b‖ := fun a b => ((B.nrm v a).2.2 b).2
  rcases hx with rfl | hx
  · exact ⟨1, one_pow _, by simp⟩
  have hr' : ((r : ℕ) : v.adicCompletion k) ≠ 0 := by
    rw [← map_natCast (algebraMap k (v.adicCompletion k))]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hr.ne')
  obtain ⟨y, hy, hy1⟩ := hensel_pow hu hr' hx
  refine ⟨y, hy, ?_⟩
  have := hu 1 (y - 1)
  rw [add_sub_cancel] at this
  exact this.trans (max_le (by simp) hy1.le)

theorem main : GeneralLinearForms.AdelicAnalysis.St_bas → GeneralLinearForms.AdelicAnalysis.St_pow := by
  intro hB k _ _ r hr a ha hv
  have B := hB k
  obtain ⟨f, hf⟩ := inf_root hr (pinf a.val) ha
  choose y hy hy1 using fun v => fin_root B hr v (pv v a.val) (hv v)
  obtain ⟨x, hx1, hx2⟩ := B.ex f y (Filter.Eventually.of_forall hy1)
  have hxr : x ^ r = a.val := B.ext _ _ (by rw [map_pow, hx1, hf]) (fun v => by rw [map_pow, hx2, hy])
  have hxu : IsUnit x := (isUnit_pow_iff hr.ne').1 (hxr ▸ a.isUnit)
  exact ⟨hxu.unit, Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hxr])⟩

end GeneralLinearForms.Proofs₂.IdelePowersNearOne
