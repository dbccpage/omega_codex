import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GlobalGodementJacquet

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorEulerProductBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k]

theorem eulMap (a : Multiset ℂ) (c X : ℂ) : eulerFactorPolynomial (a.map (c * ·)) X = eulerFactorPolynomial a (c * X) := by
  unfold eulerFactorPolynomial
  rw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp]; ring

theorem q_pos (v : Pl k) : 0 < q v := by
  have := HeightOneSpectrum.one_lt_absNorm v
  simp only [q]; exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)

theorem lsN (S : Finset (Pl k)) (γ : Sys k) (s : ℂ) (p : PlaceExponentPair k) : ‖ls S γ s p‖ = ‖ls S γ (s.re : ℝ) p‖ := by
  have hQ : 0 < Qp p := pow_pos (q_pos p.1) _
  unfold ls
  split_ifs
  · rfl
  · rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ, Complex.norm_cpow_eq_rpow_re_of_pos hQ]
    simp

theorem main : RankinSelbergIntegrals.St_log → TwistedEulerProductConvergence := by
  intro hlog k _ _ T a e n c σ h hσ
  obtain ⟨h1, h2⟩ := hlog k T fun u => (a u).map (e u * ·)
  have hb : ∀ u ∉ T, (((a u).map (e u * ·)).card ≤ n ∧ ∀ z ∈ (a u).map (e u * ·), ‖z‖ ≤ q u ^ c) := fun u hu =>
    ⟨by rw [Multiset.card_map]; exact (h u hu).1, fun z hz => by
      obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hz
      rw [norm_mul, (h u hu).2.1, one_mul]; exact (h u hu).2.2 z' hz'⟩
  have hsx := h1 n c ((c + 1 + σ) / 2) hb (by linarith)
  have hsσ := h1 n c σ hb hσ
  refine ⟨Real.exp (∑' p, ‖ls T (fun u => (a u).map (e u * ·)) (σ : ℝ) p‖), fun s hs => ?_⟩
  have := (h2 _ hsx).2.2 s (by rw [hs]; linarith)
  simp only [eulMap] at this
  refine ⟨_, this, Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 (((Complex.re_le_norm _).trans ?_))
  have e1 : (fun p => ‖ls T (fun u => (a u).map (e u * ·)) s p‖) = fun p => ‖ls T (fun u => (a u).map (e u * ·)) (σ : ℝ) p‖ := by
    funext p; rw [lsN, hs]
  rw [← e1] at hsσ ⊢
  exact norm_tsum_le_tsum_norm hsσ

end GeneralLinearForms.Proofs₂.GammaFactorEulerProductBound
