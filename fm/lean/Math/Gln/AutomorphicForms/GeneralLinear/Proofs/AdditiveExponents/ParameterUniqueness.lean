import Gln.AutomorphicForms.GeneralLinear.AdditiveExponents.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.Conjugate

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ExponentParameterUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.LocalParameterUniqueness₂ GeneralLinearForms.Proofs₂.ParameterListConjugation

theorem rAs : rA ℝ = Prod.snd := funext fun x => by simp [rA, dd]
theorem rBs : rB ℝ = Prod.snd := funext fun x => by simp [rB, dd]

theorem vec (hmod : ArchimedeanModels.PrincipalSeriesModelExists) (hcs : ArchimedeanParameters.St_cs) (hnz : ArchimedeanParameters.WhittakerAtOneNonvanishing) (hμ : ProductsFromTransfers.LebesgueMeasureSelfDual) {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k]
    (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (f : Form k) (hf : Eigen f) : ∃ v : G k f.n → ℂ, InCuspidalClass f v ∧ IsSmoothAtInfinity₄ A v ∧ ∃ g₀, v g₀ ≠ 0 := by
  obtain ⟨S, a, hp⟩ := eig_par hf
  obtain ⟨M, 𝒰, _, hCS, hne, _⟩ := hcs k f S a hp
  obtain ⟨L₁, _, κ, ⟨y₀, hy₀, hκ⟩, hm⟩ := hmod k ℝ volume _ A 1 f M 𝒰 hμ (Or.inl rfl) hCS hne
  have hc0 : (((1 : ℤ) : ℝ)) ≠ 0 := by simp
  choose F hF hF1 using fun j => hnz ℝ volume hμ f.n (((1 : ℤ) : ℝ)) (L₁ j) hc0
  obtain ⟨v, hv𝒰, _, hSmA, hco⟩ := hm F hF
  have hv0 : v ≠ 0 := by
    intro e
    have t := hco y₀ 1 hy₀
    rw [e] at t
    have z : co (((1 : ℤ) : k)) 0 (⇑(0 : AdelicBoundedContinuous k f.n)) (y₀ * jE 1) = 0 := by
      rw [BoundedContinuousFunction.coe_zero]; unfold co; rw [fourier_coeff_zero_eq_zero]; rfl
    rw [z] at t
    refine mul_ne_zero hκ (Finset.prod_ne_zero_iff.2 fun w _ => ?_) t.symm
    rw [map_one]; exact hF1 w
  refine ⟨v, (hCS.2 v hv𝒰).1.resolve_left hv0, hSmA, ?_⟩
  by_contra hc; push Not at hc
  exact hv0 (BoundedContinuousFunction.ext hc)

theorem main : NumberFieldPlaces.St_q1 → ConverseTheoremPreliminaries.St_base → SatakeUniqueness.SatakeParametersUnique₂ → ProductsFromTransfers.LebesgueMeasureSelfDual → ArchimedeanParameters.St_cs → ArchimedeanModels.PrincipalSeriesModelExists → ArchimedeanParameters.WhittakerAtOneNonvanishing → ArchimedeanParameters.ArchimedeanExponentsDependOnClass → AdditiveExponents.ExponentsOfRelatedForms := by
  intro hq1 _ hsat hμ hcs hmod hnz hisU k _ _ _ _ A f g L L' τ hL hL'
  haveI : Infinite (Pl k) := (hq1 k).2.1
  refine ⟨fun hfg => ?_, fun H => ?_⟩
  · have := (hisU k ℝ volume _ A f g L L' hμ (hfg.mono fun u ⟨a, h, _⟩ => ⟨a, h⟩) hfg hL hL' τ).1
    rw [rAs] at this
    exact this.symm
  obtain ⟨v, ⟨hcu, hsame, hlev⟩, hSmA, g₀, hg₀⟩ := vec hmod hcs hnz hμ A f (H.mono fun u ⟨a, h, _⟩ => ⟨a, h⟩)
  obtain ⟨n, fp, fφ, fc⟩ := f
  obtain ⟨m, gp, gφ, gc⟩ := g
  have hnm : n = m := by
    obtain ⟨u, a, h1, h2⟩ := H.exists
    exact h1.1.symm.trans ((Multiset.card_map _ _).symm.trans h2.1)
  subst hnm
  have hClg : InCuspidalClass ⟨n, gp, gφ, gc⟩ fun x => conj (v x) := by
    refine ⟨GeneralLinearForms.Proofs₂.ConjugateCuspForms.cusp_conj _ hcu, ?_, ?_⟩
    · filter_upwards [H, hsame] with u ⟨a, a1, a2⟩ ⟨b, b1, b2⟩
      have : a = b := hsat k ⟨n, fp, fφ, fc⟩ u a b a1 b1
      exact ⟨_, a2, this ▸ GeneralLinearForms.Proofs₂.ConjugateCuspForms.sat_conj u _ b b2⟩
    · obtain ⟨M₂, m1, m2⟩ := hlev
      exact ⟨M₂, m1, fun y x hy => congrArg conj (m2 y x hy)⟩
  have i1 := ((hL'.2 _ hClg τ).2 (smooth_conj₃ A v hSmA)).1
  have i2 : InfAt (jA A τ) (fun x => conj (v x)) (((L τ : Multiset CharacterEntry).map (rB ℝ)).map conj) := ((hL.2 v ⟨hcu, hsame, hlev⟩ τ).2 hSmA).2
  have e := inf_uniq (jA A τ) (fun x => conj (v x)) g₀ (by simpa using hg₀) _ _ i1 i2
  rw [rAs, rBs] at e
  exact e

end GeneralLinearForms.Proofs₂.ExponentParameterUniqueness
