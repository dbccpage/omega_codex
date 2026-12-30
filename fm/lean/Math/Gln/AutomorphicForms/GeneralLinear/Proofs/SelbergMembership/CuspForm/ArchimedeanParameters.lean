import Gln.AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.CuspForm.CriticalLineReflection
import Gln.AutomorphicForms.GeneralLinear.Proofs.FunctionalEquationLevel.GammaFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_one
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.SelbergMembership GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem EL_sum_eq_prod {ι : Type} (T : Finset ι) (L : ι → Multiset CharacterEntry) : GaussianGammaProductLeft ℝ (∑ i ∈ T, L i) = fun s => ∏ i ∈ T, GaussianGammaProductLeft ℝ (L i) s := by
  funext s
  induction T using Finset.induction_on with
  | empty => simp [GaussianGammaProductLeft]
  | insert i T hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]; simp [GaussianGammaProductLeft]

theorem ER_sum_eq_prod {ι : Type} (T : Finset ι) (L : ι → Multiset CharacterEntry) : GaussianGammaProductRight ℝ (∑ i ∈ T, L i) = fun s => ∏ i ∈ T, GaussianGammaProductRight ℝ (L i) s := by
  funext s
  induction T using Finset.induction_on with
  | empty => simp [GaussianGammaProductRight]
  | insert i T hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]; simp [GaussianGammaProductRight]

theorem analyticOrderAt_le_of_mul_eq_mul {H K F G : ℂ → ℂ} (hH : Differentiable ℂ H) (hK : Differentiable ℂ K) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (h : ∀ s, H s * F s = K s * G s) (s : ℂ) (h0 : H s ≠ 0) :
    analyticOrderAt G s ≤ analyticOrderAt F s := by
  have e : H * F = K * G := funext h
  have h1 := analyticOrderAt_mul (hH.analyticAt s) (hF.analyticAt s)
  rw [e, analyticOrderAt_mul (hK.analyticAt s) (hG.analyticAt s), (hH.analyticAt s).analyticOrderAt_eq_zero.2 h0, zero_add] at h1
  rw [← h1]; exact le_add_self

theorem nz {H H₀ : ℂ → ℂ} {p : ℂ} {m : ℕ} (hp : p.re = 1) (hH : Differentiable ℂ H) (h₀ : DifferentiableOn ℂ H₀ {s | 0 < s.re}) (h : ∀ s : ℂ, 2 < s.re → H s = H₀ s / (s - p) ^ m)
    (s : ℂ) (hs : 0 < s.re) (hn : H₀ s ≠ 0) : H s ≠ 0 := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have a1 : AnalyticOnNhd ℂ (fun s => H s * (s - p) ^ m) {s | 0 < s.re} := fun z _ => (by fun_prop : Differentiable ℂ fun s => H s * (s - p) ^ m).analyticAt z
  have := a1.eqOn_of_preconnected_of_eventuallyEq (h₀.analyticOnNhd ho) (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 3) (by simp) (by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (2 : ℝ) < (3 : ℂ).re by simp; norm_num)] with z hz
    have : z - p ≠ 0 := fun e => by have := congrArg Complex.re e; simp [hp] at this; linarith
    rw [h z hz]; field_simp) hs
  intro e
  simp only [e, zero_mul] at this
  exact hn this.symm

theorem analyticOrderAt_gamma_factor_le (hq : NumberFieldPlaces.St_q1) (h3 : NumberFieldPlaces.St_q3) (ok : RankinSelbergIntegrals.St_ok0) (heb : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay) (hz : WhittakerExponentBound.CharacterValuesInfinite) (hGA : ArchimedeanParameters.GodementJacquetRamifiedTwist) (hdir : Rq.St_dir) (hpf : PairGroupings.CuspidalPairFactorData)
    {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (μ : Measure ℝ) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (f : Form k) (S : Finset (Pl k)) (a : Sys k) (L : (k →+* ℂ) → List CharacterEntry) (hSD : IsSelfDualMeasure μ) (hPar : Par f S a) (hL : IsArchimedeanParameterList μ A f L)
    (s : ℂ) (hs : 1 ≤ s.re) : analyticOrderAt (GaussianGammaProductLeft ℝ (∑ i, (L i : Multiset CharacterEntry))) s ≤ analyticOrderAt (GaussianGammaProductRight ℝ (∑ i, (L i : Multiset CharacterEntry))) s := by
  obtain ⟨M, T, hEx, hST⟩ := LevelGammaFactors.exT hq h3 k S
  have hParT : Par f T a := fun v hv => hPar v fun h => hv (hST h)
  obtain ⟨j₀, hj⟩ := hGA k ℝ _ A μ hSD M T f a L hEx hParT hL
  obtain ⟨ζ, j, hjj, χ, hχ, -⟩ := (hz M (M + 1) j₀ hEx.1 (by have := hEx.1; omega) (by simp)).1.nonempty
  obtain ⟨H, H', c, b, dH, dH', hc, hE, -, fe⟩ := hj j hjj χ hχ
  have hM : M ≠ 0 := by have := hEx.1; omega
  have hcu := hdir k _ χ T (pow_ne_zero _ hM) fun v hv hm => hv ((hEx.2 v).2 (v.isPrime.mem_of_pow_mem (2 * j) (by exact_mod_cast hm)))
  obtain ⟨H₀, u, m, ⟨-, d₀, hE₀⟩, -, hn⟩ := hpf satakeSystemTheory ok k T a _ ⟨f, hParT⟩ hcu
  have d1 : Differentiable ℂ fun s => H' (1 - s) := dH'.comp (by fun_prop)
  refine analyticOrderAt_le_of_mul_eq_mul (K := fun s => c * exp (b * s) * H' (1 - s)) dH (by fun_prop) (heb ℝ _).2.1 (heb ℝ _).1 (fun s => by rw [EL_sum_eq_prod, ER_sum_eq_prod]; exact fe s) s ?_
  refine nz (p := 1 + u * I) (m := m) (by simp) dH d₀ (fun z hz => ?_) s (by linarith) (hn s hs)
  rw [← sub_sub]
  refine (hE z hz).unique ?_
  convert hE₀ z hz using 4 with v
  simp only [SatakeSystemBackground.ten, SatakeSystemBackground.ch, Multiset.map_singleton, DeepCharacters.dc, Multiset.bind_singleton]

theorem hzL (hq : NumberFieldPlaces.St_q1) (hU : SatakeUniqueness.SatakeParametersUnique₂) (hinf : ArchimedeanParameters.RealInfinitesimalCharacterUnique) {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (μ : Measure ℝ) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (f g : Form k) (L : (k →+* ℂ) → List CharacterEntry) (hSD : IsSelfDualMeasure μ)
    (hA : ∀ (n : ℕ) (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ), (jA A τ : GL (Fin n) ℝ →* G k n) = infinitePlaceEmbedding _ e) (hL : IsArchimedeanParameterList μ A f L) (hS : Same f g) (τ : k →+* ℂ) (l : Multiset ℂ)
    (hl : RamanujanSelberg.HasInfinitesimalCharacter τ g.φ l) : l = (L τ : Multiset CharacterEntry).map Prod.snd := by
  haveI := (hq k).2.1
  have hg : Eigen g := hS.mono fun v ⟨a, _, h⟩ => ⟨a, h⟩
  refine hinf k A μ g L τ l hSD hA hg ?_ hl
  obtain ⟨w, a, h1, h2⟩ := hS.exists
  have hn : f.n = g.n := by rw [← h1.1, h2.1]
  obtain ⟨n, pos, φf, hf⟩ := f
  obtain ⟨n', pos', φg, hg'⟩ := g
  simp only at hn
  subst hn
  refine ⟨hL.1, fun φ hφ => hL.2 φ ?_⟩
  obtain ⟨hc, hSg, hM⟩ := hφ
  refine ⟨hc, ?_, hM⟩
  filter_upwards [hS, hSg] with u ⟨a, x1, x2⟩ ⟨a', x3, x4⟩
  have : a = a' := hU k ⟨n, pos', φg, hg'⟩ u a a' x2 x3
  exact ⟨a, x1, this ▸ x4⟩

end GeneralLinearForms.Proofs₂.SelbergMembership_one
