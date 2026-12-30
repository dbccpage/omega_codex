import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ContinuousInParameter
set_option autoImplicit false
open NumberField MeasureTheory Complex
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.RamifiedPlacesEpsilonPart
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor ArtinGalois.AutomorphicHeckeAnalysis.EpsilonOnSParameter


section loc
variable {x : LocalCorrespondence.LF}

theorem iso_e {n : ℕ} {τ τ' : LocalCorrespondence.Irr x n} (h : τ.Iso τ') :
    ∃ e : τ.V ≃ₗ[ℂ] τ'.V, ∀ g a, τ'.π g (e a) = e (τ.π g a) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun g a => by simpa using he g a⟩

theorem whittakerModel_subset_of_linearEquiv {n : ℕ} (τ τ' : LocalCorrespondence.Irr x n) (e : τ.V ≃ₗ[ℂ] τ'.V) (he : ∀ g a, τ'.π g (e a) = e (τ.π g a))
    (ψ : AddChar x.K Circle) : τ.Wh ψ ⊆ τ'.Wh ψ := by
  rintro W ⟨Λ, a, hΛ, rfl⟩
  refine ⟨Λ ∘ₗ e.symm.toLinearMap, e a, ?_, ?_⟩
  · intro u hu1 hu2 b
    have hb : τ'.π u b = e (τ.π u (e.symm b)) := by
      conv_lhs => rw [← e.apply_symm_apply b]
      exact he u (e.symm b)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hb, LinearEquiv.symm_apply_apply]
    exact hΛ u hu1 hu2 (e.symm b)
  · funext g
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, LinearEquiv.symm_apply_apply]

theorem whittakerModel_congr_iso₂ {n : ℕ} {τ τ' : LocalCorrespondence.Irr x n} (h : τ.Iso τ') (ψ : AddChar x.K Circle) : τ.Wh ψ = τ'.Wh ψ := by
  obtain ⟨e, he⟩ := iso_e h
  have h2 : ∀ g a, τ.π g (e.symm a) = e.symm (τ'.π g a) := fun g a => by
    apply e.injective
    rw [← he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact Set.Subset.antisymm (whittakerModel_subset_of_linearEquiv τ τ' e he ψ) (whittakerModel_subset_of_linearEquiv τ' τ e.symm h2 ψ)

theorem iso_cast {n k : ℕ} {τ τ' : LocalCorrespondence.Irr x n} (h : τ.Iso τ') (hk : n = k) :
    (hk ▸ τ : LocalCorrespondence.Irr x k).Iso (hk ▸ τ') := by
  subst hk; exact h

theorem le_eq {n m : ℕ} (D : LocalCorrespondence.Ms x) {τ τ' : LocalCorrespondence.Irr x n} (σ : LocalCorrespondence.Irr x m) (h : τ.Iso τ') :
    LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ = LocalCorrespondence.HasLocalLAndEpsilonFactors D τ' σ := by
  funext P Pd ε
  unfold LocalCorrespondence.HasLocalLAndEpsilonFactors
  have h1 := whittakerModel_congr_iso₂ h D.ψ
  have h2 : ∀ k (hk : n = k + 1), (hk ▸ τ : LocalCorrespondence.Irr x (k + 1)).Wh D.ψ = (hk ▸ τ' : LocalCorrespondence.Irr x (k + 1)).Wh D.ψ :=
    fun k hk => whittakerModel_congr_iso₂ (iso_cast h hk) D.ψ
  simp only [h1, h2]

def gv (p : (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → Prop) (s : ℂ) : ℂ :=
  if h : ∃ P Pd ε : ℂ → ℂ, p P Pd ε then h.choose_spec.choose_spec.choose s else 0

theorem rankinSelbergEpsilon_eq_chosenValue {n m : ℕ} (D : LocalCorrespondence.Ms x) (τ : LocalCorrespondence.Irr x n) (σ : LocalCorrespondence.Irr x m) (s : ℂ) :
    rankinSelbergEpsilon D τ σ s = gv (fun P Pd ε => LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ P Pd ε ∧ IsNormalizedLocalFactors x P Pd ε) s := rfl

theorem eps_iso {n m : ℕ} (D : LocalCorrespondence.Ms x) {τ τ' : LocalCorrespondence.Irr x n} (σ : LocalCorrespondence.Irr x m) (h : τ.Iso τ') (s : ℂ) :
    rankinSelbergEpsilon D τ σ s = rankinSelbergEpsilon D τ' σ s := by
  rw [rankinSelbergEpsilon_eq_chosenValue, rankinSelbergEpsilon_eq_chosenValue, le_eq D σ h]

theorem cancel_left {n : ℕ} (B : GL (Fin n) ℂ) {M N : Matrix (Fin n) (Fin n) ℂ} (h : B.val * M = B.val * N) :
    M = N := by
  have := congrArg (fun Z => (B⁻¹).val * Z) h
  simpa [← Matrix.mul_assoc] using this

theorem wd_dual {n : ℕ} {V V' U U' : LocalCorrespondence.WD x n} (hV : V.Iso V') (hU : V.IsDual U) (hU' : V'.IsDual U') :
    U.Iso U' := by
  obtain ⟨X, hXN, hXρ⟩ := hV
  obtain ⟨B, hBN, hBρ⟩ := hU
  obtain ⟨B', hB'N, hB'ρ⟩ := hU'
  set Xi : Matrix (Fin n) (Fin n) ℂ := (X⁻¹ : GL (Fin n) ℂ).val with hXi
  have hXX : X.val * Xi = 1 := X.mul_inv
  have hXX' : Xi * X.val = 1 := X.inv_mul
  let Tt : GL (Fin n) ℂ := ⟨Xiᵀ, X.valᵀ, by rw [← Matrix.transpose_mul, hXX, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, hXX', Matrix.transpose_one]⟩
  let Y : GL (Fin n) ℂ := B'⁻¹ * Tt * B
  have key : B'.val * Y.val = Xiᵀ * B.val := by
    simp only [Y, Units.val_mul, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]; rfl
  have ha : ∀ (W W' : LocalCorrespondence.WD x n) (C : GL (Fin n) ℂ), (∀ w, (W.ρ w)ᵀ * C.val * W'.ρ w = C.val) →
      ∀ w, C.val * W'.ρ w = (W.ρ w⁻¹)ᵀ * C.val := by
    intro W W' C hC w
    have hw : (W.ρ w⁻¹)ᵀ * (W.ρ w)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
    calc C.val * W'.ρ w = ((W.ρ w⁻¹)ᵀ * (W.ρ w)ᵀ) * C.val * W'.ρ w := by rw [hw, Matrix.one_mul]
      _ = (W.ρ w⁻¹)ᵀ * ((W.ρ w)ᵀ * C.val * W'.ρ w) := by simp only [Matrix.mul_assoc]
      _ = (W.ρ w⁻¹)ᵀ * C.val := by rw [hC w]
  have hb : ∀ A A' : Matrix (Fin n) (Fin n) ℂ, A' * X.val = X.val * A → A'ᵀ * Xiᵀ = Xiᵀ * Aᵀ := by
    intro A A' hA
    have : Xi * A' = A * Xi := by
      calc Xi * A' = Xi * A' * (X.val * Xi) := by rw [hXX, Matrix.mul_one]
        _ = Xi * (A' * X.val) * Xi := by simp only [Matrix.mul_assoc]
        _ = Xi * (X.val * A) * Xi := by rw [hA]
        _ = (Xi * X.val) * A * Xi := by simp only [Matrix.mul_assoc]
        _ = A * Xi := by rw [hXX', Matrix.one_mul]
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, this]
  refine ⟨Y, ?_, fun w => ?_⟩
  · apply cancel_left B'
    have hc : B'.val * U'.N = -((V'.N)ᵀ * B'.val) := (neg_eq_iff_eq_neg.mpr hB'N).symm
    have hc0 : B.val * U.N = -((V.N)ᵀ * B.val) := (neg_eq_iff_eq_neg.mpr hBN).symm
    calc B'.val * (U'.N * Y.val) = (B'.val * U'.N) * Y.val := by rw [Matrix.mul_assoc]
      _ = -((V'.N)ᵀ * (B'.val * Y.val)) := by rw [hc, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(((V'.N)ᵀ * Xiᵀ) * B.val) := by rw [key, Matrix.mul_assoc]
      _ = -(Xiᵀ * ((V.N)ᵀ * B.val)) := by rw [hb _ _ hXN, Matrix.mul_assoc]
      _ = Xiᵀ * (B.val * U.N) := by rw [hc0, Matrix.mul_neg]
      _ = (B'.val * Y.val) * U.N := by rw [key, Matrix.mul_assoc]
      _ = B'.val * (Y.val * U.N) := by rw [Matrix.mul_assoc]
  · apply cancel_left B'
    calc B'.val * (U'.ρ w * Y.val) = (B'.val * U'.ρ w) * Y.val := by rw [Matrix.mul_assoc]
      _ = (V'.ρ w⁻¹)ᵀ * (B'.val * Y.val) := by rw [ha V' U' B' hB'ρ w, Matrix.mul_assoc]
      _ = ((V'.ρ w⁻¹)ᵀ * Xiᵀ) * B.val := by rw [key, Matrix.mul_assoc]
      _ = Xiᵀ * ((V.ρ w⁻¹)ᵀ * B.val) := by rw [hb _ _ (hXρ w⁻¹), Matrix.mul_assoc]
      _ = Xiᵀ * (B.val * U.ρ w) := by rw [ha V U B hBρ w]
      _ = (B'.val * Y.val) * U.ρ w := by rw [key, Matrix.mul_assoc]
      _ = B'.val * (Y.val * U.ρ w) := by rw [Matrix.mul_assoc]

theorem irr_dual {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) {n : ℕ}
    {τ₁ τ₁' τ₂ τ₂' : LocalCorrespondence.Irr x n} (h1 : τ₁.Iso τ₁') (h2 : τ₁.IsDual τ₂) (h2' : τ₁'.IsDual τ₂') : τ₂.Iso τ₂' := by
  have hl := hL.2.2
  exact (hl.inj x n τ₂ τ₂').2
    (wd_dual ((hl.inj x n τ₁ τ₁').1 h1) (hl.dual x n τ₁ τ₂ h2) (hl.dual x n τ₁' τ₂' h2'))
end loc

theorem continuous_dite_choose_of_forall {X : Type} [TopologicalSpace X] (P : X → ℂ → Prop) (d : ℂ) (h : ∀ a b, P a b) :
    Continuous (fun a => if hy : ∃ b, P a b then hy.choose else d) := by
  have : P = fun _ _ => True := funext fun a => funext fun b => propext ⟨fun _ => trivial, fun _ => h a b⟩
  subst this
  exact continuous_const

theorem cont_uniq {X : Type} [TopologicalSpace X] (P : X → ℂ → Prop) (d : ℂ) (Y : X → ℂ) (hY : Continuous Y)
    (h1 : ∀ a, P a (Y a)) (h2 : ∀ a b, P a b → b = Y a) :
    Continuous (fun a => if hy : ∃ b, P a b then hy.choose else d) := by
  have : (fun a => if hy : ∃ b, P a b then hy.choose else d) = Y := by
    funext a
    rw [dif_pos ⟨Y a, h1 a⟩]
    exact h2 a _ (Exists.choose_spec _)
  rw [this]; exact hY
end ArtinGaloisProofs.RamifiedPlacesEpsilonPart
