import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.Statement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.GammaDeterminesFactors
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
noncomputable section
open scoped Classical

namespace ArtinGaloisProofs.TensorFunctionalEquation
open ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers

theorem differentiable_inverseLFactor {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (Φ : x.W) : Differentiable ℂ (V.WeilDeligneLFactorInv Φ) := by
  obtain ⟨P, -, hP⟩ := ArtinGaloisProofs.GammaDeterminesLEpsilon.exists_polynomial_eval_zero_one_Linv_eq V Φ
  rw [show V.WeilDeligneLFactorInv Φ = fun s => P.eval ((x.q : ℂ) ^ (-s)) from funext hP]
  have hq : (x.q : ℂ) ≠ 0 := by
    have : Ideal.absNorm x.v.asIdeal ≠ 0 := fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast this
  exact (Polynomial.differentiable P).comp (differentiable_neg.const_cpow (Or.inl hq))

theorem norm_Linv_bounded_on_vertical_strip {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (Φ : x.W) (a b : ℝ) :
    ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖V.WeilDeligneLFactorInv Φ s‖ ≤ C := by
  obtain ⟨P, -, hP⟩ := ArtinGaloisProofs.GammaDeterminesLEpsilon.exists_polynomial_eval_zero_one_Linv_eq V Φ
  have hq : (0 : ℝ) < x.q := by
    have : Ideal.absNorm x.v.asIdeal ≠ 0 := fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  set M : ℝ := (x.q : ℝ) ^ (-a) + (x.q : ℝ) ^ (-b) with hM
  have hK : IsCompact (Metric.closedBall (0 : ℂ) M) := isCompact_closedBall 0 M
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (P.continuous.continuousOn)
  refine ⟨C, fun s ha hb => ?_⟩
  rw [hP]
  apply hC
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hq)]
  rw [Complex.neg_re]
  rcases le_total 1 (x.q : ℝ) with h1 | h1
  · have : (x.q : ℝ) ^ (-s.re) ≤ (x.q : ℝ) ^ (-a) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    have h0 : 0 ≤ (x.q : ℝ) ^ (-b) := Real.rpow_nonneg hq.le _
    linarith
  · have : (x.q : ℝ) ^ (-s.re) ≤ (x.q : ℝ) ^ (-b) := Real.rpow_le_rpow_of_exponent_ge hq h1 (by linarith)
    have h0 : 0 ≤ (x.q : ℝ) ^ (-a) := Real.rpow_nonneg hq.le _
    linarith

theorem cont_of (hM : ArtinGalois.AutomorphicHeckeAnalysis.Tf.Match) : ArtinGaloisProofs.TensorFunctionalEquation.Cont := by
  intro hP
  unfold ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk Tw n π hN hr i τ
  obtain ⟨a, ε, r, f, g, η, ⟨hL, hm, hg, -, hRS⟩, hnt, hmatch⟩ := hM hP k k' L K hS T gc hk Tw n π hN hr i τ
  have hf : ArtinGalois.Aut.Sph f.φ := hm.1.2.2.1
  obtain ⟨E, hE, hEo, -⟩ := (hP.1.rankinSelbergFinitePart₂ a ε r hL k f g η hf hg hRS).1 hnt
  have hllc : LocalCorrespondence.LLC := hP.1.llc
  let Φ : ∀ v : RamanujanSelberg.Pl k, (LocalCorrespondence.lf v).W := fun v => ((hllc.2.1.1 (LocalCorrespondence.lf v)).2.2).choose
  have hΦ : ArtinGalois.Par.IsGeometricFrobeniusFamily Φ := fun v => ((hllc.2.1.1 (LocalCorrespondence.lf v)).2.2).choose_spec
  have hshift : Differentiable ℂ (fun u : ℂ => 1 / 2 + u) := differentiable_const _ |>.add differentiable_id
  refine ⟨fun u => E (1 / 2 + u), hE.1.comp hshift, fun a' b' => ?_, fun u hu => ?_⟩
  · obtain ⟨C1, N1, h1⟩ := hEo (1 / 2 + a') (1 / 2 + b')
    refine ⟨C1, N1, fun s ha hb => ?_⟩
    have hs1 : 1 / 2 + a' ≤ (1 / 2 + s).re := by simp; linarith
    have hs2 : (1 / 2 + s).re ≤ 1 / 2 + b' := by simp; linarith
    have := h1 (1 / 2 + s) hs1 hs2
    simpa using this
  · have hs : 1 < (1 / 2 + u).re := by simp; linarith
    obtain ⟨x', hx', hEx⟩ := hE.2 Φ hΦ (1 / 2 + u) hs
    have hxx := (hmatch Φ hΦ u hu).unique hx'
    show E (1 / 2 + u) = _
    rw [hEx, hxx]
    simp

end ArtinGaloisProofs.TensorFunctionalEquation

namespace ArtinGaloisProofs.TensorFunctionalEquation
open ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers
def FEx : Prop := FamilyFunctionalEquationHypotheses → ForallTwistData fun _ _ _ _ _ _ _ _ _ T gc => ∀ (Tw : Tower2 _) n π, Tw.N = 2 * n + 1 →
  (ArtinGalois.PW.base T).rank π < Tw.N → ∀ i τ, ∃ G G' : ℂ → ℂ, Differentiable ℂ G ∧ Differentiable ℂ G' ∧
    (∀ u : ℂ, 1 / 2 < u.re → G u = PartialRankinSelbergEulerProduct T Tw n gc i τ π u ∧ G' u = PartialRankinSelbergEulerProduct T Tw n gc i τ (ArtinGalois.PW.conjugateDualForm π) u) ∧
    ∀ u : ℂ, u.re ≤ 0 → G u = eps Tw i π u * gam Tw π u * G' (-u)
end ArtinGaloisProofs.TensorFunctionalEquation

namespace ArtinGaloisProofs.TensorFunctionalEquation
open ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers

theorem eq_of_agree {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ u : ℂ, 1 / 2 < u.re → f u = g u) : f = g := by
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hga : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have hev : f =ᶠ[nhds (1 : ℂ)] g := by
    have hopen : IsOpen {u : ℂ | 1 / 2 < u.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (1 / 2 : ℝ) < (1 : ℂ).re by norm_num)] with u hu
    exact h u hu
  funext z
  exact hfa.eqOn_of_preconnected_of_eventuallyEq hga isPreconnected_univ (Set.mem_univ 1) hev (Set.mem_univ z)

theorem functionalEquation_of_exists (hX : ArtinGaloisProofs.TensorFunctionalEquation.FEx) : ArtinGaloisProofs.TensorFunctionalEquation.TensorFamilyFunctionalEquation := by
  intro hP
  unfold ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk Tw n π hN hr i τ g g' hg hg' hagree u hu
  obtain ⟨G, G', hG, hG', hGa, hFE⟩ := hX hP k k' L K hS T gc hk Tw n π hN hr i τ
  have e1 : g = G := eq_of_agree hg hG fun u hu => (hagree u hu).1.trans (hGa u hu).1.symm
  have e2 : g' = G' := eq_of_agree hg' hG' fun u hu => (hagree u hu).2.trans (hGa u hu).2.symm
  subst e1 e2
  exact hFE u hu
end ArtinGaloisProofs.TensorFunctionalEquation
