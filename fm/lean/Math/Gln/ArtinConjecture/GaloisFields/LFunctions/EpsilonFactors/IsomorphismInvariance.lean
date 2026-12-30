import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValues
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.EpsilonContinuity

def G {x : LocalCorrespondence.LF} (L : (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → Prop) (s : ℂ) : ℂ :=
  if h : ∃ P Pd ε : ℂ → ℂ, L P Pd ε ∧ ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd ε then h.choose_spec.choose_spec.choose s else 0

theorem eps_G {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (τ : LocalCorrespondence.Irr x n) (σ : LocalCorrespondence.Irr x m) (s : ℂ) :
    ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ s = G (x := x) (fun P Pd ε => LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ P Pd ε) s := rfl

theorem eps_eq_of_LE {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (τ : LocalCorrespondence.Irr x n) (σ σ' : LocalCorrespondence.Irr x m)
    (h : ∀ P Pd ε, LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ P Pd ε ↔ LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ' P Pd ε) (s : ℂ) :
    ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ s = ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ' s := by
  have key : (fun P Pd ε => LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ P Pd ε) = (fun P Pd ε => LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ' P Pd ε) := by
    funext P Pd ε; exact propext (h P Pd ε)
  rw [eps_G, eps_G, key]

theorem localEquation_of_rank_lt {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (τ : LocalCorrespondence.Irr x n) (σ : LocalCorrespondence.Irr x m) (hnm : n < m)
    (P Pd ε : ℂ → ℂ) : LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ P Pd ε := by
  intro ω _
  refine ⟨fun h => absurd h (by omega), fun k h h' => absurd (h.trans h'.symm) (by omega)⟩

theorem eps_const_of_lt {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (τ : LocalCorrespondence.Irr x n) (σ σ' : LocalCorrespondence.Irr x m) (hnm : n < m)
    (s : ℂ) : ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ s = ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ' s :=
  eps_eq_of_LE D τ σ σ' (fun P Pd ε => ⟨fun _ => localEquation_of_rank_lt D τ σ' hnm P Pd ε, fun _ => localEquation_of_rank_lt D τ σ hnm P Pd ε⟩) s

end ArtinGaloisProofs.EpsilonContinuity

namespace ArtinGaloisProofs.EpsilonContinuity

theorem ev_zero {x : LocalCorrespondence.LF} {n : ℕ} (M : Matrix (Fin n) (Fin n) x.K) : LocalCorrespondence.ev (fun _ : x.G n => (0 : ℂ)) M = 0 := by
  unfold LocalCorrespondence.ev; split_ifs <;> rfl

theorem unipotentQuotientIntegral_zero₂ {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} : LocalCorrespondence.iwasawaIntegral₂ D (fun _ : x.G m => (0 : ℂ)) = 0 := by
  unfold LocalCorrespondence.iwasawaIntegral₂
  simp [ev_zero]

theorem zetaIntegral_zero_left {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (j : ℕ) (W' : x.G m → ℂ) (s : ℂ) :
    LocalCorrespondence.RankinSelbergIntegralLowerRank D j (fun _ : x.G n => (0 : ℂ)) W' s = 0 := by
  unfold LocalCorrespondence.RankinSelbergIntegralLowerRank
  simp only [ev_zero, MeasureTheory.integral_zero, zero_mul]
  exact unipotentQuotientIntegral_zero₂ D

theorem equalRankZetaIntegral_zero_left {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {k : ℕ} (W' : x.G (k + 1) → ℂ) (φ : (Fin (k + 1) → x.K) → ℂ)
    (s : ℂ) : LocalCorrespondence.RankinSelbergIntegralEqualRank D (fun _ : x.G (k + 1) => (0 : ℂ)) W' φ s = 0 := by
  unfold LocalCorrespondence.RankinSelbergIntegralEqualRank
  simp only [zero_mul]
  exact unipotentQuotientIntegral_zero₂ D

theorem not_functionalEquation_of_fst_eq_zero₂ {x : LocalCorrespondence.LF} (I : Set ((ℂ → ℂ) × (ℂ → ℂ))) (hI : ∀ Ψ ∈ I, Ψ.1 = 0) (P Pd ε : ℂ → ℂ) :
    ¬ LocalCorrespondence.HasLocalFactors x I P Pd ε := by
  rintro ⟨⟨Ψ, hΨ, hq⟩, -⟩
  have h0 : Submodule.span ℂ (Prod.fst '' I) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨Ψ', hΨ', rfl⟩
    exact hI Ψ' hΨ'
  rw [h0, Submodule.mem_bot] at hΨ
  subst hΨ
  obtain ⟨c, hc⟩ := hq.2
  have := hc ((c + 1 : ℝ) : ℂ) (by simp)
  simp at this

theorem no_LE {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (τ : LocalCorrespondence.Irr x n) (σ : LocalCorrespondence.Irr x m)
    (hW : ∀ W ∈ τ.Wh D.ψ, W = 0) (hmn : m ≤ n) (hn : 0 < n) (ω : x.Kˣ →* ℂˣ) (hω : σ.IsCentralCharacter ω)
    (P Pd ε : ℂ → ℂ) : ¬ LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ P Pd ε := by
  intro hL
  rcases Nat.lt_or_eq_of_le hmn with hlt | heq
  · refine not_functionalEquation_of_fst_eq_zero₂ _ ?_ P Pd _ ((hL ω hω).1 hlt)
    rintro Ψ ⟨W, hWm, W', -, rfl⟩
    rw [hW W hWm]
    funext s
    exact zetaIntegral_zero_left D 0 W' s
  · subst heq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    refine not_functionalEquation_of_fst_eq_zero₂ _ ?_ P Pd _ ((hL ω hω).2 k rfl rfl)
    rintro Ψ ⟨W, hWm, W', -, φ, -, -, rfl⟩
    rw [hW W hWm]
    funext s
    exact equalRankZetaIntegral_zero_left D W' φ s

theorem eps_zero {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (τ : LocalCorrespondence.Irr x n) (σ : LocalCorrespondence.Irr x m)
    (hW : ∀ W ∈ τ.Wh D.ψ, W = 0) (hmn : m ≤ n) (hn : 0 < n) (hcc : ∃ ω, σ.IsCentralCharacter ω) (s : ℂ) :
    ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ s = 0 := by
  obtain ⟨ω, hω⟩ := hcc
  unfold ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon
  rw [dif_neg]
  rintro ⟨P, Pd, ε, hL, -⟩
  exact no_LE D τ σ hW hmn hn ω hω P Pd ε hL

end ArtinGaloisProofs.EpsilonContinuity

namespace ArtinGaloisProofs.EpsilonContinuity

theorem localEquation_of_rank_ne {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (τ : LocalCorrespondence.Irr x n) (σ : LocalCorrespondence.Irr x m) (h1 : ¬ m < n)
    (h2 : ∀ k, n = k + 1 → m ≠ k + 1) (P Pd ε : ℂ → ℂ) : LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ P Pd ε := by
  intro ω _
  exact ⟨fun h => absurd h h1, fun k h h' => absurd h' (h2 k h)⟩

theorem eps_form {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (τ : LocalCorrespondence.Irr x n) (σ : LocalCorrespondence.Irr x m) :
    (∀ s, ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ s = 0) ∨
      ∃ (c : ℂ) (j : ℤ), c ≠ 0 ∧ ∀ s, ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ s = c * ((x.q : ℂ) ^ (-s)) ^ j := by
  by_cases h : ∃ P Pd ε : ℂ → ℂ, LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ P Pd ε ∧ ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd ε
  · right
    obtain ⟨c, j, hc, hε⟩ := h.choose_spec.choose_spec.choose_spec.2.2.2
    refine ⟨c, j, hc, fun s => ?_⟩
    unfold ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon
    rw [dif_pos h]
    exact hε s
  · left
    intro s
    unfold ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon
    rw [dif_neg h]

end ArtinGaloisProofs.EpsilonContinuity

namespace ArtinGaloisProofs.EpsilonContinuity

theorem whittakerModel_subset_of_equiv {x : LocalCorrespondence.LF} {m : ℕ} {σ σ' : LocalCorrespondence.Irr x m} (e : σ.V ≃ₗ[ℂ] σ'.V)
    (he : ∀ g a, σ'.π g (e a) = e (σ.π g a)) (ψ : AddChar x.K Circle) : σ.Wh ψ ⊆ σ'.Wh ψ := by
  rintro W ⟨Λ, a, hΛ, rfl⟩
  refine ⟨Λ.comp e.symm.toLinearMap, e a, fun u hu hd b => ?_, ?_⟩
  · have h1 : σ'.π u b = e (σ.π u (e.symm b)) := by rw [← he, LinearEquiv.apply_symm_apply]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, h1, LinearEquiv.symm_apply_apply]
    exact hΛ u hu hd _
  · funext g
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, he, LinearEquiv.symm_apply_apply]

theorem cc_sub {x : LocalCorrespondence.LF} {m : ℕ} {σ σ' : LocalCorrespondence.Irr x m} (e : σ.V ≃ₗ[ℂ] σ'.V)
    (he : ∀ g a, σ'.π g (e a) = e (σ.π g a)) (ω : x.Kˣ →* ℂˣ) (h : σ.IsCentralCharacter ω) : σ'.IsCentralCharacter ω := by
  intro z b
  have h1 : b = e (e.symm b) := (LinearEquiv.apply_symm_apply e b).symm
  rw [h1, he, h z, LinearEquiv.map_smul]

theorem iso_data {x : LocalCorrespondence.LF} {m : ℕ} {σ σ' : LocalCorrespondence.Irr x m} (h : σ.Iso σ') :
    ∃ e : σ.V ≃ₗ[ℂ] σ'.V, (∀ g a, σ'.π g (e a) = e (σ.π g a)) ∧ ∀ g b, σ.π g (e.symm b) = e.symm (σ'.π g b) := by
  obtain ⟨e, he⟩ := h
  have he' : ∀ g a, σ'.π g (e a) = e (σ.π g a) := fun g a => by
    rw [he g a]; simp
  refine ⟨e, he', fun g b => ?_⟩
  have := he' g (e.symm b)
  rw [LinearEquiv.apply_symm_apply] at this
  rw [this, LinearEquiv.symm_apply_apply]

theorem whittakerModel_eq_of_iso₃ {x : LocalCorrespondence.LF} {m : ℕ} {σ σ' : LocalCorrespondence.Irr x m} (h : σ.Iso σ') (ψ : AddChar x.K Circle) :
    σ.Wh ψ = σ'.Wh ψ := by
  obtain ⟨e, he, he'⟩ := iso_data h
  exact Set.Subset.antisymm (whittakerModel_subset_of_equiv e he ψ) (whittakerModel_subset_of_equiv e.symm he' ψ)

theorem cc_iso {x : LocalCorrespondence.LF} {m : ℕ} {σ σ' : LocalCorrespondence.Irr x m} (h : σ.Iso σ') (ω : x.Kˣ →* ℂˣ) :
    σ.IsCentralCharacter ω ↔ σ'.IsCentralCharacter ω := by
  obtain ⟨e, he, he'⟩ := iso_data h
  exact ⟨cc_sub e he ω, cc_sub e.symm he' ω⟩

theorem iso_cast {x : LocalCorrespondence.LF} {m m' : ℕ} {σ σ' : LocalCorrespondence.Irr x m} (hm : m = m') (h : σ.Iso σ') :
    (hm ▸ σ : LocalCorrespondence.Irr x m').Iso (hm ▸ σ' : LocalCorrespondence.Irr x m') := by
  subst hm; exact h

theorem le_iso {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (τ : LocalCorrespondence.Irr x n) {σ σ' : LocalCorrespondence.Irr x m} (h : σ.Iso σ')
    (h' : σ'.Iso σ) (P Pd ε : ℂ → ℂ) : LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ P Pd ε → LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ' P Pd ε := by
  intro H ω hω
  obtain ⟨H1, H2⟩ := H ω ((cc_iso h ω).2 hω)
  refine ⟨fun hlt => ?_, fun k hk hk' => ?_⟩
  · have := H1 hlt
    rwa [whittakerModel_eq_of_iso₃ h] at this
  · have := H2 k hk hk'
    rwa [whittakerModel_eq_of_iso₃ (iso_cast hk' h)] at this

theorem iso_symm {x : LocalCorrespondence.LF} {m : ℕ} {σ σ' : LocalCorrespondence.Irr x m} (h : σ.Iso σ') : σ'.Iso σ := by
  obtain ⟨e, he, he'⟩ := iso_data h
  exact ⟨e.symm, fun g b => by rw [he']; simp⟩

theorem eps_iso {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (τ : LocalCorrespondence.Irr x n) {σ σ' : LocalCorrespondence.Irr x m} (h : σ.Iso σ')
    (s : ℂ) : ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ s = ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ' s :=
  eps_eq_of_LE D τ σ σ' (fun P Pd ε => ⟨le_iso D τ h (iso_symm h) P Pd ε, le_iso D τ (iso_symm h) h P Pd ε⟩) s

end ArtinGaloisProofs.EpsilonContinuity
