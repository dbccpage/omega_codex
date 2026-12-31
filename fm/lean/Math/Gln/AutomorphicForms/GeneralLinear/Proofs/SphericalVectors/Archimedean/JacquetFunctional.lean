import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanLocal

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section

namespace GeneralLinearForms.Proofs₂.ArchimedeanJacquetFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.SphericalVectors

lemma ident (a b : ℂ → ℂ) (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (c : ℝ)
    (h : ∀ s : ℂ, c < s.re → a s = b s) : a = b := by
  apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := ((c + 1 : ℝ) : ℂ))
    (fun z _ => ha.analyticAt z) (fun z _ => hb.analyticAt z)
  have ho : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ho.mem_nhds (show c < (((c + 1 : ℝ) : ℂ)).re by simp)] with s hs
  exact h s hs

lemma exists_bound_realGL {n : ℕ} (g : GL (Fin n) ℝ) : ∃ C, ConverseTheoremPreliminaries.HasEntriesBoundedBy C g := by
  refine ⟨∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖), fun a b => ?_⟩
  have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖))
      (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun b => (‖g.val a b‖ + ‖g.inv a b‖))
      (fun j _ => by positivity) (Finset.mem_univ b)
  have := norm_nonneg (g.val a b)
  have := norm_nonneg (g.inv a b)
  constructor <;> linarith

lemma mp_one (s : ℂ) : mp (1 : ℝ) s = 1 := by
  simp [mp, md]

theorem main : JacquetFunctionals.St_flat → JacquetFunctionals.ExponentListShiftRules → JacquetFunctionals.St_k2 → JacquetFunctionals.SimpleRootFunctionalEntire → SimpleRootFunctionalOnFixedVector → SphericalIdentityContinuation := by
  intro hfl hls hk2 hel h1 μ n p q ρ L hμ hpq hρ hpar f₀ hf₀ hfx
  obtain ⟨F, hHS, hF0, hFI, hFf⟩ := hfl ℝ n L (Pi.single p 1) f₀ hf₀
  obtain ⟨-, hk, hiw⟩ := hk2 ℝ n
  have hpq' : q ≠ p := by
    intro h; rw [h] at hpq; omega
  have hU1 : IsUnitaryGL (1 : GL (Fin n) ℝ) := by simp [IsUnitaryGL]
  have hfix : ∀ s, FxK (MonoidHom.id _) (F s) := by
    intro s o ho hd g
    obtain ⟨C, hC⟩ := exists_bound_realGL g
    obtain ⟨y, t, x, hy, hx, rfl, -⟩ := hiw g C hC
    have e := hfx o ho hd (y * dg t * x)
    simp only [MonoidHom.id_apply] at e ⊢
    rw [hFf s y t x hy hx, ← e, mul_assoc _ x o, hFf s y t (x * o) hy (hk x o hx ho).2.2]
  have hone : ∀ s, F s 1 = f₀ 1 := by
    intro s
    have hy : Uni (1 : GL (Fin n) ℝ) := by
      intro a b _; simp [Matrix.one_apply]
    have hd : dg (fun _ : Fin n => (1 : ℝˣ)) = 1 := by
      ext a b; simp [dg, Matrix.one_apply, Matrix.diagonal_apply]
    have := hFf s 1 (fun _ => 1) 1 hy hU1
    rw [hd] at this
    simpa [mp_one] using this
  have hg := fun s : ℂ => (hls n L (s • Pi.single p 1) 0 0 0).2.1
  set χ := L.getD p 0 - L.getD q 0 with hχ
  have hdif : ∀ s : ℂ, (auxiliaryItem₄ L (s • (Pi.single p 1 : Fin n → ℂ))).getD p 0 -
      (auxiliaryItem₄ L (s • (Pi.single p 1 : Fin n → ℂ))).getD q 0 = (χ.1, χ.2 + s * 1) := by
    intro s
    rw [hg s p, hg s q, hχ]
    ext
    · simp
    · simp [Pi.single_apply, hpq']; ring
  have key := ident (fun s => Ell μ p q ρ (χ.1, χ.2 + s * 1) (F s))
    (fun s => iL ℝ ((χ.1, χ.2 + s * 1) + (0, 1)) * f₀ 1)
    (hel ℝ μ n 0 p q ρ hμ hpq hρ L _ F hHS hFI χ.1 χ.2 1) ?_ (-χ.2.re) ?_
  · have := congrFun key 0
    simpa [hF0] using this
  · have hd : dd ℝ = 1 := Module.finrank_self ℝ
    simp only [iL, hd, if_true, Prod.fst_add, Prod.snd_add]
    refine Differentiable.mul_const ?_ _
    exact differentiable_Gammaℝ_inv.comp (by fun_prop)
  · intro s hs
    have := h1 μ n p q ρ (auxiliaryItem₄ L (s • Pi.single p 1)) hμ hpq hρ (by rw [hg s p, hg s q]; exact hpar)
      (by rw [hdif s]; simp; linarith) (F s) (hFI s) (hfix s)
    rw [hdif s, hone s] at this
    exact this

end GeneralLinearForms.Proofs₂.ArchimedeanJacquetFunctional
