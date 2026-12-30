import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.QuadraticCharacter
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZariskiDensityLaurent
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.BaseChange.IsobaricConcatenation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticCharacterExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

open GeneralLinearForms.Proofs₂.ParameterBaseChange (ind_eq ev_of)

theorem no_pole (H G : ℂ → ℂ) (u : ℝ) (hH : DifferentiableOn ℂ H {s | 0 < s.re}) (hG : DifferentiableOn ℂ G {s | 0 < s.re})
    (hne : H (1 + u * I) ≠ 0) (h : ∀ s : ℂ, 2 < s.re → G s = H s / (s - 1 - u * I)) : False := by
  have hO : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hD : DifferentiableOn ℂ (fun s => (s - 1 - u * I) * G s - H s) {s | 0 < s.re} :=
    (((differentiable_id.sub_const 1).sub_const _).differentiableOn.mul hG).sub hH
  have hA := hD.analyticOnNhd hO
  have hz : (fun s => (s - 1 - u * I) * G s - H s) =ᶠ[𝓝 (3 : ℂ)] 0 := by
    have h3 : {s : ℂ | 2 < s.re} ∈ 𝓝 (3 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by show (2 : ℝ) < (3 : ℂ).re; norm_num)
    filter_upwards [h3] with s hs
    have hs' : 2 < s.re := hs
    have hs0 : s - 1 - u * I ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    show (s - 1 - u * I) * G s - H s = 0
    rw [h s hs', mul_div_cancel₀ _ hs0, sub_self]
  have h1 := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_halfSpace_re_gt 0).isPreconnected
    (show (3 : ℂ) ∈ {s : ℂ | 0 < s.re} by show (0 : ℝ) < (3 : ℂ).re; norm_num) hz
    (show (1 + u * I : ℂ) ∈ {s : ℂ | 0 < s.re} by show (0 : ℝ) < (1 + u * I : ℂ).re; simp)
  have h2 : ((1 + u * I : ℂ) - 1 - u * I) * G (1 + u * I) - H (1 + u * I) = 0 := h1
  rw [add_sub_cancel_left, sub_self, zero_mul, zero_sub, neg_eq_zero] at h2
  exact hne h2

theorem zeta_pole (hG3 : RankinSelbergIntegrals.St_G3) (htr : GammaMultiplicativity.St_triv) (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) :
    ∃ (H : ℂ → ℂ) (u : ℝ), DifferentiableOn ℂ H {s | 0 < s.re} ∧ H (1 + u * I) ≠ 0 ∧
      IsEuler S (fun _ => eulerFactorPolynomial {1}) (fun s => H s / (s - 1 - u * I)) := by
  obtain ⟨o, -, ho, -⟩ := htr k
  obtain ⟨H, hd, hn, h⟩ := hG3 k o o S SatakeSystemBackground.one SatakeSystemBackground.one (fun v _ => ho v) (fun v _ => ho v)
  have e : (fun v : Pl k => eulerFactorPolynomial (ten (SatakeSystemBackground.one v) ((SatakeSystemBackground.one v).map (·⁻¹)))) = fun _ => eulerFactorPolynomial {1} := by
    funext v; simp [ten, SatakeSystemBackground.one]
  rcases h with ⟨u, -, hE⟩ | ⟨hno, -⟩
  · exact ⟨H, u, hd, hn _ (by simp), e ▸ hE⟩
  · exact absurd ⟨0, fun v _ => by simp [SatakeSystemBackground.one, qs]⟩ hno

theorem exists_off (hG3 : RankinSelbergIntegrals.St_G3) (htr : GammaMultiplicativity.St_triv) (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) : ∃ v, v ∉ S := by
  by_contra hall
  have : IsEmpty {v // v ∉ S} := ⟨fun v => hall ⟨v.1, v.2⟩⟩
  obtain ⟨H, u, hd, hne, hE⟩ := zeta_pole hG3 htr k S
  exact no_pole H (fun _ => 1) u hd (differentiableOn_const 1) hne fun s hs => HasProd.unique hasProd_empty (hE s hs)

theorem nthRoots_one_one : Polynomial.nthRoots 1 (1 : ℂ) = {1} := by
  rw [IsPrimitiveRoot.one.nthRoots_eq (one_pow 1)]; simp

theorem nthRoots_two_one₂ : Polynomial.nthRoots 2 (1 : ℂ) = {1, -1} := by
  rw [(IsPrimitiveRoot.neg_one 0 (by norm_num)).nthRoots_eq (one_pow 2)]
  simp [Multiset.range_succ]
  exact Multiset.pair_comm _ _

section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem ind_split (v : Pl k) (h : Split K v) : ind K (SatakeSystemBackground.one : Sys K) v = {1, 1} := by
  obtain ⟨w, w', hne, hf, h1, h1'⟩ := h
  rw [ind_eq _ v {w, w'} (by intro x; simp [hf]), Finset.sum_pair hne, h1, h1']
  simp [SatakeSystemBackground.one, nthRoots_one_one]

theorem ind_inert (v : Pl k) (h : Inert K v) : ind K (SatakeSystemBackground.one : Sys K) v = {1, -1} := by
  obtain ⟨w, hf, h1⟩ := h
  rw [ind_eq _ v {w} (by intro x; simp [hf]), Finset.sum_singleton, h1]
  simp [SatakeSystemBackground.one, nthRoots_two_one₂]
end

end GeneralLinearForms.Proofs₂.QuadraticCharacterExistence
