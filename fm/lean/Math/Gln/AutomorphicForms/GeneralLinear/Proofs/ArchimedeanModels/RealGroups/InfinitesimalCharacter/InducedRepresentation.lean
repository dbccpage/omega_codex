import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliEigenvalue

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.InfinitesimalCharacterTransport
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]

theorem lie_tr (j : GL (Fin n) 𝕜 →* H) (X : Matrix (Fin n) (Fin n) 𝕜) (φ : H → ℂ) (g : H) (x : GL (Fin n) 𝕜) :
    lie j X φ (g * j x) = lie (MonoidHom.id _) X (fun y => φ (g * j y)) x := by
  simp only [lie, MonoidHom.id_apply, map_mul, mul_assoc]

theorem complexField_translate (j : GL (Fin n) 𝕜 →* H) (a b : Fin n) (φ : H → ℂ) (g : H) (x : GL (Fin n) 𝕜) :
    elementaryLieDerivative j a b φ (g * j x) = elementaryLieDerivative (MonoidHom.id _) a b (fun y => φ (g * j y)) x := by
  simp only [elementaryLieDerivative, lie_tr]

theorem fold_tr (j : GL (Fin n) 𝕜 →* H) (σ : Equiv.Perm (Fin n)) (u : ℂ) (φ : H → ℂ) (g : H) (l : List (Fin n)) : ∀ x : GL (Fin n) 𝕜,
    l.foldr (fun b f x => elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) φ (g * j x) =
    l.foldr (fun b f x => elementaryLieDerivative (MonoidHom.id _) (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) (fun y => φ (g * j y)) x := by
  induction l with
  | nil => intro x; rfl
  | cons b l ih =>
    intro x
    simp only [List.foldr_cons]
    rw [complexField_translate, ih x]
    congr 2
    funext y; exact ih y

theorem cap_tr (j : GL (Fin n) 𝕜 →* H) (u : ℂ) (φ : H → ℂ) (g : H) (x : GL (Fin n) 𝕜) :
    capelli j u φ (g * j x) = capelli (MonoidHom.id _) u (fun y => φ (g * j y)) x := by
  simp only [capelli, fold_tr]

theorem smoothAt_translate₂ (j : GL (Fin n) 𝕜 →* H) (φ : H → ℂ) (h : SmoothAt j φ) (g : H) : SmoothAt (MonoidHom.id _) (fun y => φ (g * j y)) := by
  intro x
  obtain ⟨Φ, h1, h2⟩ := h (g * j x)
  exact ⟨Φ, h1, fun y => by simp only [MonoidHom.id_apply, map_mul, ← mul_assoc]; exact h2 y⟩

theorem smoothAt_conj₂ (j : GL (Fin n) 𝕜 →* H) (φ : H → ℂ) (h : SmoothAt j φ) : SmoothAt j (fun g => conj (φ g)) := by
  intro g
  obtain ⟨Φ, h1, h2⟩ := h g
  exact ⟨fun x => conj (Φ x), Complex.conjCLE.contDiff.comp_contDiffOn h1, fun y => congrArg (starRingEnd ℂ) (h2 y)⟩

theorem groupIntegral_conj₂ [MeasurableSpace 𝕜] (μ : Measure 𝕜) (F : GL (Fin n) 𝕜 → ℂ) : GeneralLinearIntegral μ (fun x => conj (F x)) = conj (GeneralLinearIntegral μ F) := by
  unfold GeneralLinearIntegral
  rw [← integral_conj]
  congr 1; funext x
  simp only [ex0]
  split_ifs <;> simp

theorem core [MeasurableSpace 𝕜] [BorelSpace 𝕜] (hW : ArchimedeanModels.CapelliEigenvalueViaKernels) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (l : Multiset ℂ) (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ)
    (S : (GL (Fin n) 𝕜 → ℂ) → Prop) (hsm : SmoothAt j w)
    (hS : ∀ φ, S φ → SmoothAt (MonoidHom.id _) φ ∧ ∀ u g, capelli (MonoidHom.id _) u φ g = (l.map (u + ·)).prod * φ g)
    (hk : ∀ F, IsRapidlyIntegrableKernel μ F → IsRapidlyIntegrableKernel μ (fun x => conj (F x)) → (∀ φ, S φ → ∀ g, ArchimedeanModels.Rb μ (MonoidHom.id _) F φ g = 0) → ∀ g, ArchimedeanModels.Rb μ j F w g = 0) :
    ∀ u g, capelli j u w g = (l.map (u + ·)).prod * w g := by
  obtain ⟨𝓕, h1, h2⟩ := hW 𝕜 μ n l hμ
  intro u g
  have h3 := ((h2 _ (smoothAt_translate₂ j w hsm g)).2 fun F hF x => by
    have := hk F (h1 F hF).1 (h1 F hF).2 (fun φ hφ => (h2 φ (hS φ hφ).1).1 (hS φ hφ).2 F hF) (g * j x)
    simpa only [ArchimedeanModels.Rb, MonoidHom.id_apply, map_mul, mul_assoc] using this) u 1
  rw [← cap_tr] at h3
  simpa using h3

theorem main : PrincipalSeriesInfinitesimalCharacter → AnnihilatorOfPrincipalSeriesKillsClass → ArchimedeanModels.CapelliEigenvalueViaKernels → ModelInfinitesimalCharacters := by
  intro hI hT hW k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 c L hSD hc hCS hM hL v hv hs i
  have hsm : SmoothAt (jA A i) v := (hs []).2.2 i
  refine ⟨⟨by simp [hL i], hsm, ?_⟩, ⟨by simp [hL i], smoothAt_conj₂ _ _ hsm, ?_⟩⟩
  · refine core hW μ hSD.1 _ (jA A i) v (fun φ => φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := f.n) (L i)) hsm
      (fun φ hφ => ((hI 𝕜 f.n (L i) (hL i) φ hφ).1).2) ?_
    intro F hF _ h0 g
    exact hT k 𝕜 μ ι A f M 𝒰 c L i F hSD hc hCS hM hL hF h0 v hv g
  · refine core hW μ hSD.1 _ (jA A i) (fun g => conj (v g)) (fun ψ => ∃ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := f.n) (L i), ψ = fun g => conj (φ g)) (smoothAt_conj₂ _ _ hsm) ?_ ?_
    · rintro ψ ⟨φ, hφ, rfl⟩
      exact ((hI 𝕜 f.n (L i) (hL i) φ hφ).2).2
    · intro F _ hF h0 g
      have h1 := hT k 𝕜 μ ι A f M 𝒰 c L i (fun x => conj (F x)) hSD hc hCS hM hL hF (fun φ hφ g => by
        have := h0 _ ⟨φ, hφ, rfl⟩ g
        have e : ArchimedeanModels.Rb μ (MonoidHom.id _) (fun x => conj (F x)) φ g = conj (ArchimedeanModels.Rb μ (MonoidHom.id _) F (fun g => conj (φ g)) g) := by
          simp only [ArchimedeanModels.Rb]; rw [← groupIntegral_conj₂]; simp
        rw [e, this, map_zero]) v hv g
      have e : ArchimedeanModels.Rb μ (jA A i) F (fun g => conj (v g)) g = conj (cJ μ A i (fun x => conj (F x)) v g) := by
        simp only [ArchimedeanModels.Rb, cJ]; rw [← groupIntegral_conj₂]; simp
      rw [e, h1, map_zero]

end GeneralLinearForms.Proofs₂.InfinitesimalCharacterTransport
