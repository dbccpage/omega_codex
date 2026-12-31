import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonTransport.LocalFactors
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalEquationTransport

section gen
variable {x y : LocalCorrespondence.LF} {e : y.K ≃+* x.K}

theorem feJ (h : Good e) (D : LocalCorrespondence.Ms x) {n m : ℕ} (σ : LocalCorrespondence.Irr x n) (ρ : LocalCorrespondence.Irr y m) (P Pd f : ℂ → ℂ) :
    LocalCorrespondence.HasLocalFactors y {Ψ : (ℂ → ℂ) × (ℂ → ℂ) | ∃ W ∈ (pI e h.c σ).Wh (pD h D).ψ, ∃ W' ∈ ρ.Wh (pD h D).ψ⁻¹,
      Ψ = (LocalCorrespondence.RankinSelbergIntegralLowerRank (pD h D) 0 W W', LocalCorrespondence.RankinSelbergIntegralLowerRank (pD h D) (n - m - 1) (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde W)) (LocalCorrespondence.tilde W'))} P Pd f ↔
    LocalCorrespondence.HasLocalFactors x {Ψ | ∃ W ∈ σ.Wh D.ψ, ∃ W' ∈ (pI e.symm h.cs ρ).Wh D.ψ⁻¹,
      Ψ = (LocalCorrespondence.RankinSelbergIntegralLowerRank D 0 W W', LocalCorrespondence.RankinSelbergIntegralLowerRank D (n - m - 1) (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde W)) (LocalCorrespondence.tilde W'))} P Pd f := by
  rw [zetaPairSet_pullback h D σ ρ, functionalEquation_eq_of_q_eq h.q]

theorem functional_equation_transport (h : Good e) (D : LocalCorrespondence.Ms x) {k : ℕ} (σ : LocalCorrespondence.Irr x (k + 1)) (ρ : LocalCorrespondence.Irr y (k + 1)) (P Pd f : ℂ → ℂ) :
    LocalCorrespondence.HasLocalFactors y {Ψ : (ℂ → ℂ) × (ℂ → ℂ) | ∃ W ∈ (pI e h.c σ).Wh (pD h D).ψ, ∃ W' ∈ ρ.Wh (pD h D).ψ⁻¹, ∃ φ,
      IsLocallyConstant φ ∧ HasCompactSupport φ ∧ Ψ = (LocalCorrespondence.RankinSelbergIntegralEqualRank (pD h D) W W' φ,
        LocalCorrespondence.RankinSelbergIntegralEqualRank (pD h D) (LocalCorrespondence.tilde W) (LocalCorrespondence.tilde W') (LocalCorrespondence.hat (pD h D) φ))} P Pd f ↔
    LocalCorrespondence.HasLocalFactors x {Ψ | ∃ W ∈ σ.Wh D.ψ, ∃ W' ∈ (pI e.symm h.cs ρ).Wh D.ψ⁻¹, ∃ φ, IsLocallyConstant φ ∧
      HasCompactSupport φ ∧ Ψ = (LocalCorrespondence.RankinSelbergIntegralEqualRank D W W' φ, LocalCorrespondence.RankinSelbergIntegralEqualRank D (LocalCorrespondence.tilde W) (LocalCorrespondence.tilde W') (LocalCorrespondence.hat D φ))} P Pd f := by
  rw [equalRankZetaPairSet_pullback h D σ ρ, functionalEquation_eq_of_q_eq h.q]

theorem le_iff (h : Good e) (D : LocalCorrespondence.Ms x) {n m : ℕ} (σ : LocalCorrespondence.Irr x n) (ρ : LocalCorrespondence.Irr y m) (P Pd ε : ℂ → ℂ) :
    LocalCorrespondence.HasLocalLAndEpsilonFactors (pD h D) (pI e h.c σ) ρ P Pd ε ↔ LocalCorrespondence.HasLocalLAndEpsilonFactors D σ (pI e.symm h.cs ρ) P Pd ε := by
  constructor
  · intro H ωx hωx
    have hc : ρ.IsCentralCharacter (ωx.comp (Units.map e.toRingHom.toMonoidHom)) := (cc_iff h ρ ωx _ fun z => rfl).1 hωx
    have hm1 : (ωx.comp (Units.map e.toRingHom.toMonoidHom)) (-1) = ωx (-1) := by
      show ωx (Units.map _ (-1)) = _
      congr 1; exact Units.ext (by simp)
    obtain ⟨H1, H2⟩ := H _ hc
    rw [hm1] at H1 H2
    refine ⟨fun hmn => (feJ h D σ ρ P Pd _).1 (H1 hmn), fun k hn hm => ?_⟩
    subst hn; subst hm
    exact (functional_equation_transport h D σ ρ P Pd _).1 (H2 k rfl rfl)
  · intro H ωy hωy
    have hc : (pI e.symm h.cs ρ).IsCentralCharacter (ωy.comp (Units.map e.symm.toRingHom.toMonoidHom)) :=
      (cc_iff h ρ _ ωy fun z => by
        show ωy (Units.map _ (Units.map _ z)) = _
        congr 1; exact Units.ext (e.symm_apply_apply _)).2 hωy
    have hm1 : (ωy.comp (Units.map e.symm.toRingHom.toMonoidHom)) (-1) = ωy (-1) := by
      show ωy (Units.map _ (-1)) = _
      congr 1; exact Units.ext (by simp)
    obtain ⟨H1, H2⟩ := H _ hc
    rw [hm1] at H1 H2
    refine ⟨fun hmn => (feJ h D σ ρ P Pd _).2 (H1 hmn), fun k hn hm => ?_⟩
    subst hn; subst hm
    exact (functional_equation_transport h D σ ρ P Pd _).2 (H2 k rfl rfl)

theorem eps_eq (h : Good e) (D : LocalCorrespondence.Ms x) {n m : ℕ} (σ : LocalCorrespondence.Irr x n) (ρ : LocalCorrespondence.Irr y m) (s : ℂ) :
    ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon (pD h D) (pI e h.c σ) ρ s = ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D σ (pI e.symm h.cs ρ) s := by
  have hL : (fun P Pd ε => LocalCorrespondence.HasLocalLAndEpsilonFactors (pD h D) (pI e h.c σ) ρ P Pd ε ∧ ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors y P Pd ε) =
      (fun P Pd ε => LocalCorrespondence.HasLocalLAndEpsilonFactors D σ (pI e.symm h.cs ρ) P Pd ε ∧ ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd ε) := by
    funext P Pd ε
    rw [le_iff h, nf_eq h.q]
  let f : ((ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → Prop) → ℂ := fun L =>
    if hh : ∃ P Pd ε : ℂ → ℂ, L P Pd ε then hh.choose_spec.choose_spec.choose s else 0
  show f (fun P Pd ε => LocalCorrespondence.HasLocalLAndEpsilonFactors (pD h D) (pI e h.c σ) ρ P Pd ε ∧ ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors y P Pd ε) =
    f (fun P Pd ε => LocalCorrespondence.HasLocalLAndEpsilonFactors D σ (pI e.symm h.cs ρ) P Pd ε ∧ ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd ε)
  rw [hL]
end gen

theorem eps_iso {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m r : ℕ} (τ : LocalCorrespondence.Irr x m) (σ σ' : LocalCorrespondence.Irr x r)
    (hT : ArtinGaloisProofs.ConjugateCompletionIso.IsIsomorphicIrrep σ σ') (s : ℂ) :
    ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ s = ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ' s := by
  have hL : LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ = LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ' := by
    funext P Pd ε
    exact propext ⟨ArtinGaloisProofs.ConjugateCompletionIso.le_imp D τ σ σ' hT,
      ArtinGaloisProofs.ConjugateCompletionIso.le_imp D τ σ' σ (ArtinGaloisProofs.ConjugateCompletionIso.isIsomorphicIrrep_symm hT)⟩
  let f : ((ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → Prop) → ℂ := fun L =>
    if hh : ∃ P Pd ε : ℂ → ℂ, L P Pd ε ∧ ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd ε then hh.choose_spec.choose_spec.choose s else 0
  show f (LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ) = f (LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ')
  rw [hL]
end ArtinGaloisProofs.LocalEquationTransport
