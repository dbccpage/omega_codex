import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerAverage.Uniqueness
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPairEmbedding
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.SplitMirabolicAverage

section loc
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem whittaker_isLocallyConstant {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ) : IsLocallyConstant W := by
  obtain ⟨U, hU, hU1, hWU⟩ := (good_of_mem hW).2
  refine (IsLocallyConstant.iff_exists_open W).2 fun g => ?_
  refine ⟨(fun g' => g⁻¹ * g') ⁻¹' U, hU.preimage (continuous_const.mul continuous_id), by simpa using hU1, ?_⟩
  intro g' hg'
  have := hWU g (g⁻¹ * g') hg'
  rwa [mul_inv_cancel_left] at this

theorem row_mem {σ₁ : LocalCorrespondence.Irr x n} {ψ ψ' ψ'' : AddChar x.K Circle} (hc : Continuous ψ) (hψ : ψ ≠ 1)
    {V₀ : Set (Matrix (Fin n) (Fin n) x.K)} {P0 : Subgroup (x.G n)} {ψ1 ψ2 : x.G n → ℂ}
    (hP1 : IsCompactMirabolicDatum ψ' V₀ P0 ψ1) (hP2 : IsCompactMirabolicDatum ψ'' V₀ P0 ψ2) {μ0 : Measure (x.G n)} (hH : IsHaarProbabilityOnSubgroup P0 μ0)
    (K2 : x.G n → x.G n → ℂ) (hK1 : ∀ c₂, (fun c₁ => K2 c₁ c₂) ∈ σ₁.Wh ψ)
    (hKi : ∃ U₁ U₂ : Subgroup (x.G n), IsOpen (U₁ : Set (x.G n)) ∧ IsOpen (U₂ : Set (x.G n)) ∧
      ∀ c₁ c₂, ∀ p₁ ∈ U₁, ∀ p₂ ∈ U₂, K2 (c₁ * p₁) (c₂ * p₂) = K2 c₁ c₂) (c₂ : x.G n) :
    (fun c₁ => characterAverageTwoVariables μ0 ψ1 ψ2 K2 c₁ c₂) ∈ σ₁.Wh ψ := by
  have : IsProbabilityMeasure μ0 := hH.1
  obtain ⟨U₁, U₂, hU₁, hU₂, hinv⟩ := hKi
  have hin : (fun a₁ => characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 a₁ a₂) c₂) ∈ σ₁.Wh ψ :=
    int_fam_mem hc hψ (H := K2) hK1 hU₂ U₂.one_mem (fun a y k hk => by
      have := hinv a y 1 U₁.one_mem k hk; rwa [mul_one] at this) μ0 hP2.1 hH.2.1 hP2.2.2.2.2.1 c₂
  exact mirabolicAverage_mem_whittaker hc hψ hP1 hH hin

theorem col_mem {σ₂ : LocalCorrespondence.Irr x n} {ψ ψ' ψ'' : AddChar x.K Circle} (hc : Continuous ψ) (hψ : ψ ≠ 1)
    {V₀ : Set (Matrix (Fin n) (Fin n) x.K)} {P0 : Subgroup (x.G n)} {ψ1 ψ2 : x.G n → ℂ}
    (hP1 : IsCompactMirabolicDatum ψ' V₀ P0 ψ1) (hP2 : IsCompactMirabolicDatum ψ'' V₀ P0 ψ2) {μ0 : Measure (x.G n)} (hH : IsHaarProbabilityOnSubgroup P0 μ0)
    (K2 : x.G n → x.G n → ℂ) (hK2 : ∀ c₁, (fun c₂ => K2 c₁ c₂) ∈ σ₂.Wh ψ)
    (hKi : ∃ U₁ U₂ : Subgroup (x.G n), IsOpen (U₁ : Set (x.G n)) ∧ IsOpen (U₂ : Set (x.G n)) ∧
      ∀ c₁ c₂, ∀ p₁ ∈ U₁, ∀ p₂ ∈ U₂, K2 (c₁ * p₁) (c₂ * p₂) = K2 c₁ c₂) (c₁ : x.G n) :
    (fun c₂ => characterAverageTwoVariables μ0 ψ1 ψ2 K2 c₁ c₂) ∈ σ₂.Wh ψ := by
  have : IsProbabilityMeasure μ0 := hH.1
  obtain ⟨U₁, U₂, hU₁, hU₂, hinv⟩ := hKi
  have hH' : ∀ y, (fun b => characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 y a₂) b) ∈ σ₂.Wh ψ := fun y => mirabolicAverage_mem_whittaker hc hψ hP2 hH (hK2 y)
  have := int_fam_mem hc hψ (H := fun b y => characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 y a₂) b) hH' hU₁ U₁.one_mem
    (fun a y k hk => by
      show characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 (y * k) a₂) a = characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 y a₂) a
      congr 1; funext a₂
      have := hinv y a₂ k hk 1 U₂.one_mem; rwa [mul_one] at this) μ0 hP1.1 hH.2.1 hP1.2.2.2.2.1 c₁
  exact this

theorem row_equiv {ψ ψ' ψ'' : AddChar x.K Circle} {σ₁ : LocalCorrespondence.Irr x n}
    {V₀ : Set (Matrix (Fin n) (Fin n) x.K)} {P0 : Subgroup (x.G n)} {ψ1 ψ2 : x.G n → ℂ}
    (hP1 : IsCompactMirabolicDatum ψ' V₀ P0 ψ1) (hP2 : IsCompactMirabolicDatum ψ'' V₀ P0 ψ2) {μ0 : Measure (x.G n)} (hH : IsHaarProbabilityOnSubgroup P0 μ0)
    (K2 : x.G n → x.G n → ℂ) (hrow : ∀ c₂, (fun a₁ => characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 a₁ a₂) c₂) ∈ σ₁.Wh ψ)
    (c₁ c₂ p : x.G n) (hp : p ∈ P0) :
    characterAverageTwoVariables μ0 ψ1 ψ2 K2 (c₁ * p) c₂ = (ψ1 p)⁻¹ * characterAverageTwoVariables μ0 ψ1 ψ2 K2 c₁ c₂ :=
  mirabolicAverage_mul_right hP1 hH (whittaker_isLocallyConstant (hrow c₂)).continuous c₁ hp

theorem col_equiv {ψ ψ' ψ'' : AddChar x.K Circle} {σ₂ : LocalCorrespondence.Irr x n}
    {V₀ : Set (Matrix (Fin n) (Fin n) x.K)} {P0 : Subgroup (x.G n)} {ψ1 ψ2 : x.G n → ℂ}
    (hP1 : IsCompactMirabolicDatum ψ' V₀ P0 ψ1) (hP2 : IsCompactMirabolicDatum ψ'' V₀ P0 ψ2) {μ0 : Measure (x.G n)} (hH : IsHaarProbabilityOnSubgroup P0 μ0)
    (K2 : x.G n → x.G n → ℂ) (hK2 : ∀ c₁, (fun c₂ => K2 c₁ c₂) ∈ σ₂.Wh ψ)
    (c₁ c₂ q : x.G n) (hq : q ∈ P0) :
    characterAverageTwoVariables μ0 ψ1 ψ2 K2 c₁ (c₂ * q) = (ψ2 q)⁻¹ * characterAverageTwoVariables μ0 ψ1 ψ2 K2 c₁ c₂ := by
  unfold characterAverageTwoVariables
  have e : ∀ a₁, characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 a₁ a₂) (c₂ * q) = (ψ2 q)⁻¹ * characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 a₁ a₂) c₂ :=
    fun a₁ => mirabolicAverage_mul_right hP2 hH (whittaker_isLocallyConstant (hK2 a₁)).continuous c₂ hq
  simp only [e]
  unfold characterAverageSubgroup
  rw [← integral_const_mul]
  congr 1; funext p; ring
end loc

section tens
variable {x : LocalCorrespondence.LF} {r' : ℕ}

theorem tensor (D : LocalCorrespondence.Ms x) (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K)) (P0 : Subgroup (x.G (r' + 1)))
    (ψ0 : x.G (r' + 1) → ℂ) (μ0 : Measure (x.G (r' + 1))) (hP1 : IsCompactMirabolicDatum D.ψ V₀ P0 ψ0)
    (hP2 : IsCompactMirabolicDatum D.ψ⁻¹ V₀ P0 (fun g => (ψ0 g)⁻¹)) (hH : IsHaarProbabilityOnSubgroup P0 μ0) (σ₁ σ₂ : LocalCorrespondence.Irr x (r' + 1))
    (hg1 : σ₁.Generic) (hg2 : σ₂.Generic) (hL : MirabolicKernelSpecialSplit) (hE : ArtinGalois.AutomorphicHeckeAnalysis.SpecialVectorForMirabolic.SpecialVectorExistsMirabolic) {ι : Type}
    (K2 : ι → x.G (r' + 1) → x.G (r' + 1) → ℂ) (hK1 : ∀ u c₂, (fun c₁ => K2 u c₁ c₂) ∈ σ₁.Wh D.ψ⁻¹)
    (hK2 : ∀ u c₁, (fun c₂ => K2 u c₁ c₂) ∈ σ₂.Wh D.ψ)
    (hKi : ∀ u, ∃ U₁ U₂ : Subgroup (x.G (r' + 1)), IsOpen (U₁ : Set (x.G (r' + 1))) ∧
      IsOpen (U₂ : Set (x.G (r' + 1))) ∧ ∀ c₁ c₂, ∀ p₁ ∈ U₁, ∀ p₂ ∈ U₂, K2 u (c₁ * p₁) (c₂ * p₂) = K2 u c₁ c₂) :
    ∃ W₁ W₂ : x.G (r' + 1) → ℂ, W₁ ∈ σ₁.Wh D.ψ⁻¹ ∧ W₂ ∈ σ₂.Wh D.ψ ∧ SpecialD D V₀ W₁ ∧ SpecialD D V₀ W₂ ∧
      IsLocallyConstant W₁ ∧ IsLocallyConstant W₂ ∧
      ∀ u, ∃ c : ℂ, ∀ c₁ c₂, characterAverageTwoVariables μ0 ψ0 (fun g => (ψ0 g)⁻¹) (K2 u) c₁ c₂ = c * W₁ c₁ * W₂ c₂ := by
  set D₂ := inverseCharacterDatum₂ D with hD₂
  have hψ2 : D₂.ψ⁻¹ = D.ψ := inv_inv D.ψ
  have hP2' : IsCompactMirabolicDatum D₂.ψ V₀ P0 (fun g => (ψ0 g)⁻¹) := hP2
  have hK2' : ∀ u c₁, (fun c₂ => K2 u c₁ c₂) ∈ σ₂.Wh D₂.ψ⁻¹ := by rw [hψ2]; exact hK2
  have hc1 : Continuous ⇑(D.ψ⁻¹) := D₂.cont
  have hn1 : D.ψ⁻¹ ≠ 1 := D₂.ne
  set A := fun u => characterAverageTwoVariables μ0 ψ0 (fun g => (ψ0 g)⁻¹) (K2 u) with hA
  have hrow : ∀ u c₂, (fun c₁ => A u c₁ c₂) ∈ σ₁.Wh D.ψ⁻¹ := fun u c₂ =>
    row_mem hc1 hn1 hP1 hP2 hH (K2 u) (hK1 u) (hKi u) c₂
  have hcol : ∀ u c₁, (fun c₂ => A u c₁ c₂) ∈ σ₂.Wh D.ψ := fun u c₁ =>
    col_mem D.cont D.ne hP1 hP2 hH (K2 u) (hK2 u) (hKi u) c₁
  have hrowin : ∀ u c₂, (fun a₁ => characterAverageSubgroup μ0 (fun g => (ψ0 g)⁻¹) (fun a₂ => K2 u a₁ a₂) c₂) ∈ σ₁.Wh D.ψ⁻¹ :=
    fun u c₂ => by
      obtain ⟨U₁, U₂, hU₁, hU₂, hinv⟩ := hKi u
      have : IsProbabilityMeasure μ0 := hH.1
      exact int_fam_mem hc1 hn1 (H := K2 u) (hK1 u) hU₂ U₂.one_mem (fun a y k hk => by
        have := hinv a y 1 U₁.one_mem k hk; rwa [mul_one] at this) μ0 hP2.1 hH.2.1 hP2.2.2.2.2.1 c₂
  have hreq : ∀ u c₁ c₂ p, p ∈ P0 → A u (c₁ * p) c₂ = (ψ0 p)⁻¹ * A u c₁ c₂ := fun u c₁ c₂ p hp =>
    row_equiv hP1 hP2 hH (K2 u) (hrowin u) c₁ c₂ p hp
  have hceq : ∀ u c₁ c₂ q, q ∈ P0 → A u c₁ (c₂ * q) = ((ψ0 q)⁻¹)⁻¹ * A u c₁ c₂ := fun u c₁ c₂ q hq =>
    col_equiv hP1 hP2 hH (K2 u) (hK2 u) c₁ c₂ q hq
  by_cases hz : ∀ u c₁ c₂, A u c₁ c₂ = 0
  · obtain ⟨W₁, hW₁, hS₁⟩ := hE x D r' V₀ P0 ψ0 hP1 σ₁ hg1
    obtain ⟨W₂, hW₂, hS₂⟩ := hE x D₂ r' V₀ P0 _ hP2' σ₂ hg2
    rw [hψ2] at hW₂
    refine ⟨W₁, W₂, hW₁, hW₂, hS₁, hS₂, whittaker_isLocallyConstant hW₁, whittaker_isLocallyConstant hW₂, fun u => ⟨0, fun c₁ c₂ => ?_⟩⟩
    rw [zero_mul, zero_mul]; exact hz u c₁ c₂
  simp only [not_forall] at hz
  obtain ⟨u₀, a₀, b₀, hab⟩ := hz
  rcases hL x D D₂ r' V₀ P0 ψ0 (fun g => (ψ0 g)⁻¹) hP1 hP2' μ0 hH σ₁ σ₂ hg1 hg2 (K2 u₀) (hK1 u₀) (hK2' u₀)
    (hKi u₀) with h0 | ⟨C, W₁, W₂, hW₁, hW₂, hS₁, hS₂, hCW⟩
  · exact absurd (h0 a₀ b₀) hab
  rw [hψ2] at hW₂
  have hCW' : ∀ c₁ c₂, A u₀ c₁ c₂ = C * W₁ c₁ * W₂ c₂ := hCW
  have hC : C ≠ 0 := by intro h; apply hab; rw [hCW', h]; ring
  have h1 : W₁ 1 ≠ 0 := hS₁.2.2.1
  have h2 : W₂ 1 ≠ 0 := hS₂.2.2.1
  have eW₁ : ∀ c, W₁ c = A u₀ c 1 / (C * W₂ 1) := fun c => by rw [hCW']; field_simp
  have eW₂ : ∀ c, W₂ c = A u₀ 1 c / (C * W₁ 1) := fun c => by rw [hCW']; field_simp
  have qW₁ : ∀ g, ∀ p ∈ P0, W₁ (g * p) = (ψ0 p)⁻¹ * W₁ g := fun g p hp => by
    rw [eW₁, eW₁, hreq u₀ g 1 p hp]; ring
  have qW₂ : ∀ g, ∀ p ∈ P0, W₂ (g * p) = ((ψ0 p)⁻¹)⁻¹ * W₂ g := fun g p hp => by
    rw [eW₂, eW₂, hceq u₀ 1 g p hp]; ring
  refine ⟨W₁, W₂, hW₁, hW₂, hS₁, hS₂, whittaker_isLocallyConstant hW₁, whittaker_isLocallyConstant hW₂, fun u => ⟨A u 1 1 / (W₁ 1 * W₂ 1), fun c₁ c₂ => ?_⟩⟩
  have u1 := uniq hg1 hP1 (hrow u c₂) hW₁ (fun g p hp => hreq u g c₂ p hp) qW₁ c₁
  have hW₂' : W₂ ∈ σ₂.Wh D₂.ψ⁻¹ := by rw [hψ2]; exact hW₂
  have hcol' : (fun c => A u 1 c) ∈ σ₂.Wh D₂.ψ⁻¹ := by rw [hψ2]; exact hcol u 1
  have u2 := uniq (D := D₂) hg2 hP2' hcol' hW₂' (fun g p hp => hceq u 1 g p hp) qW₂ c₂
  show A u c₁ c₂ = _
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h1 h2)]
  linear_combination (W₂ 1) * u1 + (W₁ c₁) * u2
end tens
end ArtinGaloisProofs.SplitPairEmbedding
