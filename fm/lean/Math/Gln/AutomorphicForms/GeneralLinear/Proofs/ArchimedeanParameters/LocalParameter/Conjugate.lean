import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.Conjugates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ParameterListConjugation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.LocalParameterUniqueness₂

section
variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem lie_conj {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (X : Matrix (Fin n) (Fin n) 𝕜) (φ : H → ℂ) : lie j X (fun g => conj (φ g)) = fun g => conj (lie j X φ g) := by
  funext g
  unfold lie
  exact deriv.star (f := fun t : ℝ => φ (g * j (Matrix.isUnit_exp ((t : 𝕜) • X)).unit)) (x := 0)

theorem wd_conj (A : UniformInfinitePlaces k 𝕜 ι) (w : List (ι × Fin n × Fin n × Bool)) (v : G k n → ℂ) : archVectorFieldWord A w (fun g => conj (v g)) = fun g => conj (archVectorFieldWord A w v g) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    show lie _ _ (archVectorFieldWord A w fun g => conj (v g)) = fun g => conj (lie _ _ (archVectorFieldWord A w v) g)
    rw [ih, lie_conj]

theorem smooth_conj₃ (A : UniformInfinitePlaces k 𝕜 ι) (v : G k n → ℂ) (h : IsSmoothAtInfinity₄ A v) : IsSmoothAtInfinity₄ A fun g => conj (v g) := by
  intro w
  rw [wd_conj]
  obtain ⟨h1, ⟨C, h2⟩, h3⟩ := h w
  refine ⟨Complex.continuous_conj.comp h1, ⟨C, fun g => by rw [RCLike.norm_conj]; exact h2 g⟩, fun i g => ?_⟩
  obtain ⟨Φ, a1, a2⟩ := h3 i g
  exact ⟨fun x => conj (Φ x), Complex.conjCLE.contDiff.comp_contDiffOn a1, fun x => congrArg conj (a2 x)⟩
end

theorem main : RankinSelbergIntegrals.St_herm → ArchimedeanExponentsOfDual → ArchimedeanExponentsDependOnClass → ConjugateVectorFactored → ArchimedeanModels.PrincipalSeriesModelExists → St_cs → WhittakerAtOneNonvanishing → ArchimedeanWhittaker.St_wf → SatakeUniqueness.SatakeParametersUnique₂ → NumberFieldPlaces.St_q1 → ComplexExponentsNegativeConjugate := by
  intro hherm hilD _ _ hmod hcs hnz _ _ _ k _ _ _ _ ι _ A μ f L hμ hf hL w
  obtain ⟨S, a, hp⟩ := eig_par hf
  obtain ⟨M, 𝒰, _, hCS, hne, _⟩ := hcs k f S a hp
  obtain ⟨L₁, _, κ, ⟨y₀, hy₀, hκ⟩, hm⟩ := hmod k ℂ μ ι A 1 f M 𝒰 hμ (Or.inl rfl) hCS hne
  have hc0 : (((1 : ℤ) : ℂ)) ≠ 0 := by simp
  choose F hF hF1 using fun j => hnz ℂ μ hμ f.n (((1 : ℤ) : ℂ)) (L₁ j) hc0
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
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, v g₀ ≠ 0 := by
    by_contra hc; push_neg at hc
    exact hv0 (BoundedContinuousFunction.ext hc)
  obtain ⟨hcu, hsame, hlev⟩ := (hCS.2 v hv𝒰).1.resolve_left hv0
  let g : Form k := ⟨f.n, f.pos, fun x => conj (f.φ x), GeneralLinearForms.Proofs₂.ConjugateCuspForms.cusp_conj _ f.cusp⟩
  have hdual : ∀ᶠ u in cofinite, ∃ a, Sat u f.φ a ∧ Sat u g.φ (a.map (·⁻¹)) := by
    refine hf.mono fun u ⟨a, ha⟩ => ⟨a, ha, ?_⟩
    have h1 := GeneralLinearForms.Proofs₂.ConjugateCuspForms.sat_conj u _ a ha
    have h2 := hherm k f u a ha
    have h3 : a.map conj = a.map (·⁻¹) := by
      conv_rhs => rw [← h2]
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun z _ => by simp
    rw [← h3]; exact h1
  have hg : Eigen g := hdual.mono fun u ⟨a, _, ha⟩ => ⟨_, ha⟩
  obtain ⟨S', a', hp'⟩ := eig_par hg
  obtain ⟨M', 𝒰', _, hCS', hne', _⟩ := hcs k g S' a' hp'
  obtain ⟨Lb, hLb, _⟩ := hmod k ℂ μ ι A 1 g M' 𝒰' hμ (Or.inl rfl) hCS' hne'
  have hD := hilD k ℂ ι A μ f g L Lb hμ hL hLb hdual w
  have hClg : InCuspidalClass g fun x => conj (v x) := by
    refine ⟨GeneralLinearForms.Proofs₂.ConjugateCuspForms.cusp_conj _ hcu, ?_, ?_⟩
    · exact hsame.mono fun u ⟨b, b1, b2⟩ => ⟨_, GeneralLinearForms.Proofs₂.ConjugateCuspForms.sat_conj u _ b b1, GeneralLinearForms.Proofs₂.ConjugateCuspForms.sat_conj u _ b b2⟩
    · obtain ⟨M₂, m1, m2⟩ := hlev
      exact ⟨M₂, m1, fun y x hy => congrArg conj (m2 y x hy)⟩
  have i1 := ((hLb.2 _ hClg w).2 (smooth_conj₃ A v hSmA)).1
  have i2 : InfAt (jA A w) (fun x => conj (v x)) (((L w : Multiset CharacterEntry).map (rB ℂ)).map conj) := ((hL.2 v ⟨hcu, hsame, hlev⟩ w).2 hSmA).2
  have e := inf_uniq (jA A w) (fun x => conj (v x)) g₀ (by simpa using hg₀) _ _ i1 i2
  rw [hD.1] at e
  have e2 := congrArg (Multiset.map conj) e
  have c1 : Multiset.map conj (Multiset.map conj ((L w : Multiset CharacterEntry).map (rB ℂ))) = (L w : Multiset CharacterEntry).map (rB ℂ) := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id ((L w : Multiset CharacterEntry).map (rB ℂ))]
    exact Multiset.map_congr rfl fun z _ => by simp
  rw [c1] at e2
  rw [← e2, Multiset.map_map, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun z _ => by simp [Function.comp]

end GeneralLinearForms.Proofs₂.ParameterListConjugation
