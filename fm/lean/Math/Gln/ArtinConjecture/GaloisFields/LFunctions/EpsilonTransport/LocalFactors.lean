import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonTransport.ZetaIntegrals
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalEquationTransport

theorem inv_comp {A B : Type} [AddCommGroup A] [AddCommGroup B] (ψ : AddChar B Circle) (f : A →+ B) :
    (ψ.compAddMonoidHom f)⁻¹ = ψ⁻¹.compAddMonoidHom f := by
  ext a; simp

theorem functionalEquation_eq_of_q_eq {x y : LocalCorrespondence.LF} (hq : x.q = y.q) : LocalCorrespondence.HasLocalFactors x = LocalCorrespondence.HasLocalFactors y := by
  have hQ : LocalCorrespondence.Quot x = LocalCorrespondence.Quot y := by
    funext P Ψ e'; unfold LocalCorrespondence.Quot; rw [hq]
  funext I P Pd ε; unfold LocalCorrespondence.HasLocalFactors; rw [hQ]

theorem nf_eq {x y : LocalCorrespondence.LF} (hq : x.q = y.q) : ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x = ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors y := by
  funext P Pd ε; unfold ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors; rw [hq]

section gen
variable {x y : LocalCorrespondence.LF} {e : y.K ≃+* x.K}

theorem zetaIntegral_pullback (h : Good e) (D : LocalCorrespondence.Ms x) {n m : ℕ} (j : ℕ) (W : x.G n → ℂ) (W' : x.G m → ℂ) :
    LocalCorrespondence.RankinSelbergIntegralLowerRank (pD h D) j (fun g => W (mG e n g)) (fun g => W' (mG e m g)) = LocalCorrespondence.RankinSelbergIntegralLowerRank D j W W' :=
  funext (zetaIntegral_pullback_apply h D j W W')

theorem equalRankZetaIntegral_pullback (h : Good e) (D : LocalCorrespondence.Ms x) {n : ℕ} (W W' : x.G (n + 1) → ℂ) (φ : (Fin (n + 1) → x.K) → ℂ) :
    LocalCorrespondence.RankinSelbergIntegralEqualRank (pD h D) (fun g => W (mG e _ g)) (fun g => W' (mG e _ g)) (fun v => φ (fun i => e (v i))) =
      LocalCorrespondence.RankinSelbergIntegralEqualRank D W W' φ :=
  funext (equalRankZetaIntegral_pullback_apply h D W W' φ)

theorem zetaIntegral_pullback_left (h : Good e) (D : LocalCorrespondence.Ms x) {n m : ℕ} (j : ℕ) (W : x.G n → ℂ) (W' : y.G m → ℂ) :
    LocalCorrespondence.RankinSelbergIntegralLowerRank (pD h D) j (fun g => W (mG e n g)) W' = LocalCorrespondence.RankinSelbergIntegralLowerRank D j W (fun g => W' (mG e.symm m g)) := by
  have := zetaIntegral_pullback_apply h D j W (fun g => W' (mG e.symm m g))
  simp only [mG_symm_apply_apply] at this
  exact funext this

theorem equalRankZetaIntegral_pullback_left (h : Good e) (D : LocalCorrespondence.Ms x) {n : ℕ} (W : x.G (n + 1) → ℂ) (W' : y.G (n + 1) → ℂ)
    (φ : (Fin (n + 1) → x.K) → ℂ) :
    LocalCorrespondence.RankinSelbergIntegralEqualRank (pD h D) (fun g => W (mG e _ g)) W' (fun v => φ (fun i => e (v i))) =
      LocalCorrespondence.RankinSelbergIntegralEqualRank D W (fun g => W' (mG e.symm _ g)) φ := by
  have := equalRankZetaIntegral_pullback_apply h D W (fun g => W' (mG e.symm _ g)) φ
  simp only [mG_symm_apply_apply] at this
  exact funext this

theorem pairJ (h : Good e) (D : LocalCorrespondence.Ms x) {n m : ℕ} (W : x.G n → ℂ) (W' : y.G m → ℂ) :
    ((LocalCorrespondence.RankinSelbergIntegralLowerRank (pD h D) 0 (fun g => W (mG e n g)) W',
      LocalCorrespondence.RankinSelbergIntegralLowerRank (pD h D) (n - m - 1) (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde (fun g => W (mG e n g)))) (LocalCorrespondence.tilde W')) :
        (ℂ → ℂ) × (ℂ → ℂ)) =
    (LocalCorrespondence.RankinSelbergIntegralLowerRank D 0 W (fun g => W' (mG e.symm m g)),
      LocalCorrespondence.RankinSelbergIntegralLowerRank D (n - m - 1) (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde W)) (LocalCorrespondence.tilde (fun g => W' (mG e.symm m g)))) := by
  rw [tilde_comp e W, wnm_comp_mG e m (LocalCorrespondence.tilde W), tilde_comp e.symm W', zetaIntegral_pullback_left, zetaIntegral_pullback_left]

theorem equalRankZetaPair_pullback (h : Good e) (D : LocalCorrespondence.Ms x) {k : ℕ} (W : x.G (k + 1) → ℂ) (W' : y.G (k + 1) → ℂ)
    (φ : (Fin (k + 1) → x.K) → ℂ) :
    ((LocalCorrespondence.RankinSelbergIntegralEqualRank (pD h D) (fun g => W (mG e _ g)) W' (fun v => φ (fun i => e (v i))),
      LocalCorrespondence.RankinSelbergIntegralEqualRank (pD h D) (LocalCorrespondence.tilde (fun g => W (mG e _ g))) (LocalCorrespondence.tilde W')
        (LocalCorrespondence.hat (pD h D) (fun v => φ (fun i => e (v i))))) : (ℂ → ℂ) × (ℂ → ℂ)) =
    (LocalCorrespondence.RankinSelbergIntegralEqualRank D W (fun g => W' (mG e.symm _ g)) φ,
      LocalCorrespondence.RankinSelbergIntegralEqualRank D (LocalCorrespondence.tilde W) (LocalCorrespondence.tilde (fun g => W' (mG e.symm _ g))) (LocalCorrespondence.hat D φ)) := by
  rw [tilde_comp e W, tilde_comp e.symm W', hat_comp h D φ, equalRankZetaIntegral_pullback_left, equalRankZetaIntegral_pullback_left]

theorem addChar_pullbackMeasureData (h : Good e) (D : LocalCorrespondence.Ms x) : (pD h D).ψ = D.ψ.compAddMonoidHom e.toAddMonoidHom := rfl

theorem psi_inv (h : Good e) (D : LocalCorrespondence.Ms x) :
    D.ψ⁻¹ = ((pD h D).ψ⁻¹).compAddMonoidHom e.symm.toAddMonoidHom := by
  rw [addChar_pullbackMeasureData, inv_comp]; ext a; simp

theorem zetaPairSet_pullback (h : Good e) (D : LocalCorrespondence.Ms x) {n m : ℕ} (σ : LocalCorrespondence.Irr x n) (ρ : LocalCorrespondence.Irr y m) :
    {Ψ : (ℂ → ℂ) × (ℂ → ℂ) | ∃ W ∈ (pI e h.c σ).Wh (pD h D).ψ, ∃ W' ∈ ρ.Wh (pD h D).ψ⁻¹,
      Ψ = (LocalCorrespondence.RankinSelbergIntegralLowerRank (pD h D) 0 W W', LocalCorrespondence.RankinSelbergIntegralLowerRank (pD h D) (n - m - 1) (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde W)) (LocalCorrespondence.tilde W'))} =
    {Ψ | ∃ W ∈ σ.Wh D.ψ, ∃ W' ∈ (pI e.symm h.cs ρ).Wh D.ψ⁻¹,
      Ψ = (LocalCorrespondence.RankinSelbergIntegralLowerRank D 0 W W', LocalCorrespondence.RankinSelbergIntegralLowerRank D (n - m - 1) (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde W)) (LocalCorrespondence.tilde W'))} := by
  ext Ψ
  constructor
  · rintro ⟨W, hW, W', hW', rfl⟩
    rw [addChar_pullbackMeasureData] at hW
    obtain ⟨W₀, hW₀, rfl⟩ := pI_inv e h.c σ D.ψ W hW
    have hV := comp_mapGL_mem_whittakerModel_pullback e.symm h.cs ρ _ W' hW'
    rw [← psi_inv] at hV
    have := pairJ h D W₀ W'
    exact ⟨W₀, hW₀, fun g => W' (mG e.symm m g), hV, this⟩
  · rintro ⟨W, hW, V, hV, rfl⟩
    rw [psi_inv h D] at hV
    obtain ⟨W'', hW'', rfl⟩ := pI_inv e.symm h.cs ρ _ V hV
    have hW1 := comp_mapGL_mem_whittakerModel_pullback e h.c σ D.ψ W hW
    rw [← addChar_pullbackMeasureData h D] at hW1
    have := (pairJ h D W W'').symm
    exact ⟨fun g => W (mG e n g), hW1, W'', hW'', this⟩

theorem equalRankZetaPairSet_pullback (h : Good e) (D : LocalCorrespondence.Ms x) {k : ℕ} (σ : LocalCorrespondence.Irr x (k + 1)) (ρ : LocalCorrespondence.Irr y (k + 1)) :
    {Ψ : (ℂ → ℂ) × (ℂ → ℂ) | ∃ W ∈ (pI e h.c σ).Wh (pD h D).ψ, ∃ W' ∈ ρ.Wh (pD h D).ψ⁻¹, ∃ φ, IsLocallyConstant φ ∧
      HasCompactSupport φ ∧ Ψ = (LocalCorrespondence.RankinSelbergIntegralEqualRank (pD h D) W W' φ, LocalCorrespondence.RankinSelbergIntegralEqualRank (pD h D) (LocalCorrespondence.tilde W) (LocalCorrespondence.tilde W')
        (LocalCorrespondence.hat (pD h D) φ))} =
    {Ψ | ∃ W ∈ σ.Wh D.ψ, ∃ W' ∈ (pI e.symm h.cs ρ).Wh D.ψ⁻¹, ∃ φ, IsLocallyConstant φ ∧
      HasCompactSupport φ ∧ Ψ = (LocalCorrespondence.RankinSelbergIntegralEqualRank D W W' φ, LocalCorrespondence.RankinSelbergIntegralEqualRank D (LocalCorrespondence.tilde W) (LocalCorrespondence.tilde W') (LocalCorrespondence.hat D φ))} := by
  let H : (Fin (k + 1) → y.K) ≃ₜ (Fin (k + 1) → x.K) := Homeomorph.piCongrRight fun _ => hE h
  ext Ψ
  constructor
  · rintro ⟨W, hW, W', hW', φ, hl, hs, rfl⟩
    rw [addChar_pullbackMeasureData] at hW
    obtain ⟨W₀, hW₀, rfl⟩ := pI_inv e h.c σ D.ψ W hW
    have hV := comp_mapGL_mem_whittakerModel_pullback e.symm h.cs ρ _ W' hW'
    rw [← psi_inv] at hV
    have hφ : φ = fun v => (fun u => φ (fun i => e.symm (u i))) (fun i => e (v i)) :=
      funext fun v => by simp only [e.symm_apply_apply]
    have hl' : IsLocallyConstant (fun u : Fin (k + 1) → x.K => φ (fun i => e.symm (u i))) :=
      hl.comp_continuous H.symm.continuous
    have hs' : HasCompactSupport (fun u : Fin (k + 1) → x.K => φ (fun i => e.symm (u i))) :=
      hs.comp_homeomorph H.symm
    have := equalRankZetaPair_pullback h D W₀ W' (fun u => φ (fun i => e.symm (u i)))
    rw [← hφ] at this
    exact ⟨W₀, hW₀, fun g => W' (mG e.symm _ g), hV, fun u => φ (fun i => e.symm (u i)), hl', hs', this⟩
  · rintro ⟨W, hW, V, hV, φ, hl, hs, rfl⟩
    rw [psi_inv h D] at hV
    obtain ⟨W'', hW'', rfl⟩ := pI_inv e.symm h.cs ρ _ V hV
    have hW1 := comp_mapGL_mem_whittakerModel_pullback e h.c σ D.ψ W hW
    rw [← addChar_pullbackMeasureData h D] at hW1
    have hl' : IsLocallyConstant (fun v : Fin (k + 1) → y.K => φ (fun i => e (v i))) :=
      hl.comp_continuous H.continuous
    have hs' : HasCompactSupport (fun v : Fin (k + 1) → y.K => φ (fun i => e (v i))) :=
      hs.comp_homeomorph H
    have := (equalRankZetaPair_pullback h D W W'' φ).symm
    exact ⟨fun g => W (mG e _ g), hW1, W'', hW'', fun v => φ (fun i => e (v i)), hl', hs', this⟩
end gen
end ArtinGaloisProofs.LocalEquationTransport
