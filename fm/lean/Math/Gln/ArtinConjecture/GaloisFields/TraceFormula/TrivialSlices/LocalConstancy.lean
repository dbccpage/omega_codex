import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.GenericInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section Qs
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)

theorem nhds_ball {K : Type} [NormedField K] {N : ℕ} {V : Set (Matrix (Fin N) (Fin N) K)} (hV : V ∈ 𝓝 (1 : Matrix (Fin N) (Fin N) K)) :
    ∃ ε > 0, ∀ M : Matrix (Fin N) (Fin N) K, (∀ i j, ‖(M - 1) i j‖ < ε) → M ∈ V := by
  have hV' : (V : Set (Fin N → Fin N → K)) ∈ @nhds (Fin N → Fin N → K) _ (1 : Matrix (Fin N) (Fin N) K) := hV
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hV'
  refine ⟨ε, hε, fun M hM => hb ?_⟩
  show @dist (Fin N → Fin N → K) _ M (1 : Matrix (Fin N) (Fin N) K) < ε
  refine (dist_pi_lt_iff hε).2 fun i => (dist_pi_lt_iff hε).2 fun j => ?_
  rw [dist_eq_norm]
  exact hM i j

theorem isUnit_det_GL {K : Type} [Field K] {N : ℕ} (u : GL (Fin N) K) : IsUnit u.val.det :=
  (Matrix.isUnit_iff_isUnit_det _).1 u.isUnit

theorem act_val {N : ℕ} (w : RamanujanSelberg.Pl k) (y a : RamanujanSelberg.G k N) :
    (cpt w (g.act y a)).val = (cpt w a).val⁻¹ * (cpt w y).val * (cpt w (g.bar a)).val := by
  rw [ArtinGaloisProofs.ThetaSpectralExpansion.act_cpt, Units.val_mul, Units.val_mul, Matrix.coe_units_inv]

theorem exists_act_invariant_near_one_split (hC : ConjStd) {N : ℕ} (v : (places k).V) (hsp : (places k).split v)
    (Φ : Matrix (Fin N) (Fin N) (g.Qs v hsp).x.K → ℂ)
    (hV : ∃ V ∈ 𝓝 (1 : Matrix (Fin N) (Fin N) (g.Qs v hsp).x.K), ∀ s g₁ g₂, g₁ ∈ V → g₂ ∈ V → IsUnit g₁.det → IsUnit g₂.det →
      Φ (g₁⁻¹ * s * g₂) = Φ s) :
    ∃ ε > 0, ∀ (y a : RamanujanSelberg.G k N), (∀ i j, ‖((cpt (g.Qs v hsp).w a).val - 1) i j‖ < ε) →
      (∀ i j, ‖((cpt (conjOf (g.Qs v hsp).w) a).val - 1) i j‖ < ε) →
      Φ (cpt (g.Qs v hsp).w (g.act y a)).val = Φ (cpt (g.Qs v hsp).w y).val := by
  obtain ⟨V, hV, hΦ⟩ := hV
  obtain ⟨ε, hε, hb⟩ := nhds_ball (K := (g.Qs v hsp).w.adicCompletion k) hV
  refine ⟨ε, hε, fun y a h1 h2 => ?_⟩
  rw [act_val]
  refine hΦ _ _ _ (hb _ h1) (hb _ fun i j => ?_) (isUnit_det_GL _) (isUnit_det_GL _)
  rw [cpt_bar_sub_norm g hC]
  exact h2 i j

theorem c_sigma (v : (places k).V) (hin : ¬ (places k).split v) (x : RamanujanSelberg.Ad k) :
    pw (g.Qi v hin).w (g.c x) = (g.Qi v hin).σ (pw (g.Qi v hin).w x) := by
  have h1 : pw (g.Qi v hin).w (g.c x) = (ArtinGaloisProofs.a12_conj.sig g.c x.2) (g.Qi v hin).w := by
    show (g.c x).2 (g.Qi v hin).w = _
    rw [ArtinGaloisProofs.a12_conj.c_eq g.c g.hc x]
    change (0 + ArtinGaloisProofs.a12_conj.sig g.c x.2) (g.Qi v hin).w = _
    rw [zero_add]
  rw [h1]
  have := AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.equalizer (f := algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k))
    (g := fun y : FiniteAdeleRing (𝓞 k) k => (ArtinGaloisProofs.a12_conj.sig g.c y) (g.Qi v hin).w)
    (h := fun y : FiniteAdeleRing (𝓞 k) k => (g.Qi v hin).σ (y (g.Qi v hin).w))
    ((AutomorphicRepresentationsGL.ev_cont _).comp (ArtinGaloisProofs.a12_conj.sig_cont g.c g.hc))
    ((g.Qi v hin).cont.comp (AutomorphicRepresentationsGL.ev_cont _))
    (funext fun a => by
      simp only [Function.comp]
      rw [ArtinGaloisProofs.a12_conj.sig_alg g.c g.hc]
      have e := (g.Qi v hin).ext a
      rw [g.hG] at e
      exact e.symm)
  exact congrFun this x.2

theorem exists_act_invariant_near_one_inert (hC : ConjStd) {N : ℕ} (v : (places k).V) (hin : ¬ (places k).split v)
    (Φ : Matrix (Fin N) (Fin N) (g.Qi v hin).x.K → ℂ)
    (hV : ∃ V ∈ 𝓝 (1 : Matrix (Fin N) (Fin N) (g.Qi v hin).x.K), ∀ s g₁, g₁ ∈ V → Φ ((g.Qi v hin).act s g₁) = Φ s) :
    ∃ ε > 0, ∀ (y a : RamanujanSelberg.G k N), (∀ i j, ‖((cpt (g.Qi v hin).w a).val - 1) i j‖ < ε) →
      Φ (cpt (g.Qi v hin).w (g.act y a)).val = Φ (cpt (g.Qi v hin).w y).val := by
  obtain ⟨V, hV, hΦ⟩ := hV
  obtain ⟨ε, hε, hb⟩ := nhds_ball (K := (g.Qi v hin).w.adicCompletion k) hV
  refine ⟨ε, hε, fun y a h1 => ?_⟩
  have hbar : (cpt (g.Qi v hin).w (g.bar a)).val = (g.Qi v hin).entrywiseConjugate (cpt (g.Qi v hin).w a).val := by
    refine Matrix.ext fun i j => ?_
    rw [cpt_bar_entry]
    exact c_sigma g v hin _
  rw [act_val, hbar]
  exact hΦ _ _ (hb _ h1)

end Qs
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
