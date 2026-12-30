import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.RealDerivatives.InducedFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothWordDerivatives
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

theorem wd_cons (p : Fin n × Fin n) (w : List (Fin n × Fin n)) (f : GL (Fin n) ℝ → ℂ) :
    wd (p :: w) f = elementaryLieDerivative (MonoidHom.id _) p.1 p.2 (wd w f) := rfl

theorem smooth_wordDeriv₂ {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (w : List (Fin n × Fin n)) : IsSmoothOnRealGroup (wd w f) := by
  induction w with
  | nil => exact hf
  | cons p w ih => exact smooth_elemDeriv ih _ _

theorem wd_lin {f f' : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (hf' : IsSmoothOnRealGroup f') (c : ℂ) (w : List (Fin n × Fin n)) :
    wd w (c • f + f') = c • wd w f + wd w f' := by
  induction w with
  | nil => rfl
  | cons p w ih => rw [wd_cons, ih, dE_smul_add (smooth_wordDeriv₂ hf w) (smooth_wordDeriv₂ hf' w)]; rfl

theorem entry (A B : Matrix (Fin n) (Fin n) ℝ) (a b c d : Fin n) :
    (A * single a b 1 * B : Matrix (Fin n) (Fin n) ℝ) c d = A c a * B b d := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

theorem conj_formula {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (p : Fin n × Fin n) (g x : GL (Fin n) ℝ) :
    wd [p] (fun x => f (x * g)) x = ∑ c, ∑ d, ((g.inv c p.1 * g.val p.2 d : ℝ) : ℂ) * wd [(c, d)] f (x * g) := by
  obtain ⟨Φ, H⟩ := rep_one hf
  show elementaryLieDerivative (MonoidHom.id _) p.1 p.2 (fun x => f (x * g)) x = _
  rw [elemDeriv_eq_deriv]
  have := (H.chain (curve x g (single p.1 p.2 1))).deriv
  rw [this, ex_zero, mul_one, H.expand]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have e : (x * g).inv * (x.val * single p.1 p.2 1 * g.val) = g.inv * single p.1 p.2 1 * g.val := by
    show g.inv * x.inv * (x.val * single p.1 p.2 1 * g.val) = _
    rw [mul_assoc x.val, ← mul_assoc (g.inv * x.inv), mul_assoc g.inv, x.inv_val, mul_one, mul_assoc]
  rw [e, entry]
  rfl

theorem line {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (z : ℝ → GL (Fin n) ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (h : ∀ᶠ u in 𝓝 s, (z u).val = (z s).val + (u - s) • Y) :
    HasDerivAt (fun u => f (z u)) (∑ c, ∑ d, ((((z s).inv * Y) c d : ℝ) : ℂ) * wd [(c, d)] f (z s)) s := by
  obtain ⟨Φ, H⟩ := rep_one hf
  have h1 : HasDerivAt (fun u : ℝ => vl (z s) + (u - s) • uv Y) (uv Y) s := by
    simpa using (((hasDerivAt_id s).sub_const s).smul_const (uv Y)).const_add (vl (z s))
  have h2 : HasDerivAt (fun u => vl (z u)) (uv Y) s := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [h] with u hu
    show uv (z u).val = _
    rw [hu]; rfl
  have := H.chain h2
  rw [H.expand] at this
  exact this

theorem main : St_r1 := by
  intro n f hf
  obtain ⟨Φ, H⟩ := rep_one hf
  refine ⟨H.cont, smooth_comp_mul_right hf, fun f' c hf' => ⟨smooth_smul_add hf hf' c, wd_lin hf hf' c⟩, fun p => ⟨smooth_elemDeriv hf _ _, fun χ h => induced_elemDeriv h _ _, conj_formula hf p⟩,
    line hf⟩

end GeneralLinearForms.Proofs₂.SmoothWordDerivatives
