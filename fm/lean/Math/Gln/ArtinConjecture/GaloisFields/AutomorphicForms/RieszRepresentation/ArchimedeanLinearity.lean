import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.NormalizedMassChain
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RieszRepresentation.Orthogonality
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.RieszArchimedeanLinearity
open ArtinGaloisProofs.RieszContinuousBounded
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

section core
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ}
  {Tw : Tower2 k}

theorem c_lin (S : Sys T Tw n gc g κ O) (hV : (g.Z (2 * n + 1)).μ ((g.Z (2 * n + 1)).D ∩ determinantSlab₂) < ⊤)
    (V : Submodule ℂ (ArF k (2 * n + 1))) (c : ArF k (2 * n + 1) → ArF k (2 * n + 1) → ℂ)
    {i : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i} {π : Form k} (hM : Match T gc Tw n i τ π)
    (hR : ∀ Wi ∈ V, ∀ Wf, InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → ∃ φ, IsVectorOfMember τ φ ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ ∧ WhittakerFactorsOverFinitePlaces g φ Wi Wf)
    (hZ : ∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → (∀ x, (g.Z _).WhittakerCoefficientAt φ x = 0) → φ = 0)
    (hcl : ∀ (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (a : ℂ), IsVectorOfMember τ φ → IsVectorOfMember τ φ' → IsVectorOfMember τ (φ - a • φ'))
    (hN : ∀ φ φ' Wi Wi' Wf Wf', IsVectorOfMember τ φ → IsVectorOfMember τ φ' →
      TrK τ φ → TrK τ φ' → WhittakerFactorsOverFinitePlaces g φ Wi Wf → WhittakerFactorsOverFinitePlaces g φ' Wi' Wf' → InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf' →
      peterssonProduct g φ φ' = c Wi Wi' * (PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π : ℂ) * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, localKirillovProductSameMeasure g v Wf Wf')
    (Wf0 Wf1 : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ)
    (h0 : InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf0) (h1 : InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf1)
    (hne : (PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π : ℂ) * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, localKirillovProductSameMeasure g v Wf0 Wf1 ≠ 0)
    {m : ℕ} (a : Fin m → ℂ) (Ws : Fin m → ArF k (2 * n + 1)) (hWs : ∀ j, Ws j ∈ V)
    (Wi' : ArF k (2 * n + 1)) (hWi' : Wi' ∈ V) :
    c (∑ j, a j • Ws j) Wi' = ∑ j, a j * c (Ws j) Wi' := by
  have hW₀ : ∑ j, a j • Ws j ∈ V := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hWs j)
  choose φs hφs using fun j => hR (Ws j) (hWs j) Wf0 h0
  obtain ⟨φ₀, h0s, h0g, h0f⟩ := hR _ hW₀ Wf0 h0
  obtain ⟨φ'', h''s, h''g, h''f⟩ := hR Wi' hWi' Wf1 h1
  have hcb : ∀ j, IsContinuousBounded₂ (φs j) := fun j => continuousBounded_of_inSp (hφs j).1
  have hΔ : φ₀ - ∑ j ∈ Finset.univ, a j • φs j = 0 := by
    apply hZ
    · exact inSp_sub_sum_smul hcl h0s _ a φs fun j _ => (hφs j).1
    · intro x
      rw [whittakerCoeff_sub _ (continuousBounded_of_inSp h0s) (isContinuousBounded_sum _ _ fun j _ => isContinuousBounded_smul _ (hcb j)), whittakerCoeff_sum_smul _ _ a φs (fun j _ => hcb j),
        h0f x]
      simp only [fun j => (hφs j).2.2 x]
      rw [Finset.sum_apply, Finset.sum_mul]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, sub_self]
  have e : φ₀ = ∑ j, a j • φs j := sub_eq_zero.1 hΔ
  have hp := petersson_sum_smul_left g hV a φs hcb (continuousBounded_of_inSp h''s)
  rw [← e, hN φ₀ φ'' _ _ _ _ h0s h''s (trK_of h0s h0g) (trK_of h''s h''g) h0f h''f h0 h1] at hp
  simp only [fun j => hN (φs j) φ'' _ _ _ _ (hφs j).1 h''s (trK_of (hφs j).1 (hφs j).2.1) (trK_of h''s h''g)
    (hφs j).2.2 h''f h0 h1] at hp
  have hp' : c (∑ j, a j • Ws j) Wi' * ((PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π : ℂ) * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, localKirillovProductSameMeasure g v Wf0 Wf1) =
      (∑ j, a j * c (Ws j) Wi') * ((PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π : ℂ) * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, localKirillovProductSameMeasure g v Wf0 Wf1) := by
    rw [Finset.sum_mul]; simp only [← mul_assoc]; rw [hp]
    exact Finset.sum_congr rfl fun j _ => by ring
  exact mul_right_cancel₀ hne hp'

theorem arch_core (S : Sys T Tw n gc g κ O) (hV : (g.Z (2 * n + 1)).μ ((g.Z (2 * n + 1)).D ∩ determinantSlab₂) < ⊤)
    (hHO : ∀ (i : ArtinGalois.PW.Fam Tw) (τ τ' : ArtinGalois.PW.Mem Tw i) (ψ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), τ' ≠ τ → IsVectorOfMember τ' ψ →
      IsVectorOfMember τ φ → peterssonProduct g ψ φ = 0)
    (hP : ∀ i, ∃ ψ : ArtinGalois.PW.Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ,
      (∀ τ, IsVectorOfMember τ (ψ τ) ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (ψ τ)) ∧ ∀ x, g.θ (S.Φ i 0) x = ∑ᶠ τ, ψ τ x)
    (V : Submodule ℂ (ArF k (2 * n + 1))) (c : ArF k (2 * n + 1) → ArF k (2 * n + 1) → ℂ)
    (C : ℂ) (I : ArF k (2 * n + 1) → ℂ)
    (hT : ∀ i (τ : ArtinGalois.PW.Mem Tw i),
      (∀ Wi ∈ V, ∀ Wf, InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → ∃ φ, IsVectorOfMember τ φ ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ ∧ WhittakerFactorsOverFinitePlaces g φ Wi Wf) ∧
      (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ → ∃ (m : ℕ) (φs : Fin m → RamanujanSelberg.G k (2 * n + 1) → ℂ)
        (Ws : Fin m → ArF k (2 * n + 1)) (Wfs : Fin m → ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ),
        φ = ∑ j, φs j ∧ ∀ j, IsVectorOfMember τ (φs j) ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (φs j) ∧ Ws j ∈ V ∧ InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ (Wfs j) ∧
          WhittakerFactorsOverFinitePlaces g (φs j) (Ws j) (Wfs j)) ∧
      (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → (∀ x, (g.Z _).WhittakerCoefficientAt φ x = 0) → φ = 0) ∧
      (∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → peterssonProduct g φ φ = 0 → φ = 0) ∧
      (∀ (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (a : ℂ), IsVectorOfMember τ φ → IsVectorOfMember τ φ' → IsVectorOfMember τ (φ - a • φ')))
    (hN : ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ φ' Wi Wi' Wf Wf', Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsVectorOfMember τ φ' →
      TrK τ φ → TrK τ φ' → WhittakerFactorsOverFinitePlaces g φ Wi Wf → WhittakerFactorsOverFinitePlaces g φ' Wi' Wf' → InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf' →
      peterssonProduct g φ φ' = c Wi Wi' * (PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π : ℂ) * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, localKirillovProductSameMeasure g v Wf Wf')
    (hL : ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ →
      WhittakerFactorsOverFinitePlaces g φ Wi Wf → InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf →
      peterssonProduct g (g.θ (S.Φ i 0)) φ = C * conj (PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0) * I Wi *
        ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locInt g v (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi Wf) :
    (∃ W₀ ∈ V, ∀ Wi ∈ V, c W₀ Wi = I Wi) ∨
      ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), Match T gc Tw n i τ π → IsVectorOfMember τ φ →
        IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ → peterssonProduct g (g.θ (S.Φ i 0)) φ = 0 := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hl, hr⟩ := hcon
  push Not at hr
  obtain ⟨i, τ, π, φ₁, hM, h1s, h1g, h1ne⟩ := hr
  obtain ⟨ψ, hψ, hθ⟩ := hP i
  have hor := orth_step S hV hHO ψ (fun t => (hψ t).1) hθ τ
  obtain ⟨hR, hD, hZ, -, hcl⟩ := hT i τ
  obtain ⟨m₁, φ1s, W1s, Wf1s, e1, h1j⟩ := hD φ₁ h1s h1g
  have hs1 : peterssonProduct g (ψ τ) φ₁ ≠ 0 := by rw [← hor φ₁ h1s]; exact h1ne
  rw [e1, petersson_sum_right g hV _ _ (fun j _ => continuousBounded_of_inSp (h1j j).1) (continuousBounded_of_inSp (hψ τ).1)] at hs1
  obtain ⟨j₁, -, hj₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs1
  obtain ⟨hsa, hga, hWa, hma, hfa⟩ := h1j j₁
  have hpa : peterssonProduct g (g.θ (S.Φ i 0)) (φ1s j₁) ≠ 0 := by rw [hor _ hsa]; exact hj₁
  rw [hL i τ π _ _ _ hM hsa hga hfa hma] at hpa
  have hK : C * conj (PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hpa)
  have hLst : ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locInt g v (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi (Wf1s j₁) ≠ 0 := right_ne_zero_of_mul hpa
  have hden : C * conj (PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0) * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locInt g v (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi (Wf1s j₁) ≠ 0 :=
    mul_ne_zero hK hLst
  obtain ⟨m, ψs, Vs, Wfs, eψ, hψj⟩ := hD (ψ τ) (hψ τ).1 (hψ τ).2
  have key : ∀ (φ'' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (Wi' : ArF k (2 * n + 1)), IsVectorOfMember τ φ'' → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ'' →
      WhittakerFactorsOverFinitePlaces g φ'' Wi' (Wf1s j₁) → peterssonProduct g (ψ τ) φ'' = ∑ j, c (Vs j) Wi' *
        ((PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π : ℂ) * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, localKirillovProductSameMeasure g v (Wfs j) (Wf1s j₁)) := by
    intro φ'' Wi' hs'' hg'' hf''
    rw [eψ, petersson_sum_left g hV _ _ (fun j _ => continuousBounded_of_inSp (hψj j).1) (continuousBounded_of_inSp hs'')]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hN i τ π (ψs j) φ'' (Vs j) Wi' (Wfs j) (Wf1s j₁) hM (hψj j).1 hs'' (trK_of (hψj j).1 (hψj j).2.1)
      (trK_of hs'' hg'') (hψj j).2.2.2.2 hf'' (hψj j).2.2.2.1 hma, mul_assoc]
  have hka := key _ _ hsa hga hfa
  rw [hka] at hj₁
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj₁
  have hne0 := right_ne_zero_of_mul hj₀
  set a : Fin m → ℂ := fun j => (PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π : ℂ) * (∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, localKirillovProductSameMeasure g v (Wfs j) (Wf1s j₁)) /
    (C * conj (PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0) * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locInt g v (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi (Wf1s j₁)) with ha
  have hVs : ∀ j, Vs j ∈ V := fun j => (hψj j).2.2.1
  apply hl
  refine ⟨∑ j, a j • Vs j, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hVs j), fun Wi' hWi' => ?_⟩
  obtain ⟨φ'', hs'', hg'', hf''⟩ := hR Wi' hWi' (Wf1s j₁) hma
  rw [c_lin S hV V c hM hR hZ hcl (fun φ φ' Wi Wi' Wf Wf' => hN i τ π φ φ' Wi Wi' Wf Wf' hM) (Wfs j₀) (Wf1s j₁)
    (hψj j₀).2.2.2.1 hma hne0 a Vs hVs Wi' hWi']
  have eq1 := hL i τ π φ'' Wi' (Wf1s j₁) hM hs'' hg'' hf'' hma
  rw [hor φ'' hs'', key φ'' Wi' hs'' hg'' hf''] at eq1
  have eq2 : ∑ j, a j * c (Vs j) Wi' = (∑ j, c (Vs j) Wi' *
      ((PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π : ℂ) * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, localKirillovProductSameMeasure g v (Wfs j) (Wf1s j₁))) /
      (C * conj (PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0) * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locInt g v (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi (Wf1s j₁)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha]; ring
  rw [eq2, eq1, div_eq_iff hden]
  ring
end core
end ArtinGaloisProofs.RieszArchimedeanLinearity
