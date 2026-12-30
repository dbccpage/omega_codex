import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.TransferCoefficients
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places

set_option linter.unusedSectionVars false
variable {P : Places}

section two
variable {U U' ι : Type} [MeasurableSpace U] [MeasurableSpace U']
variable (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hnm : ∀ p : P.P, 1 ≤ nm p) (m : Measure U) (m' : Measure U') [SigmaFinite m]
  [SigmaFinite m'] (X : Side P U) (X' : Side P U') (bigp : P.P → Prop) (TT : Finset (P.P →₀ ℕ)) (L : ℝ)
  (hX : X.HasFactorAnalyticInputs m bigp TT L) (hX' : X'.HasFactorAnalyticInputs m' bigp TT L) (Fs : Finset ι) (d : ι → ℂ) (s₁ s₂ : ι → Shape P) (l₁ l₂ : ℂ)
  (hL : 1 ≤ L) (S S₂ : Finset (P.P →₀ ℕ)) (hS : ∀ μ, μ ∈ S ↔ (len μ : ℝ) ≤ L)
  (hS₂ : ∀ μ, μ ∈ S₂ ↔ (len μ : ℝ) ≤ L * L)

include hMexp hnm hX hX' hL hS₂ in
theorem tgt_zero (ν₁ ν₂ : P.P →₀ ℕ) (h₁ : ν₁ ∈ TT) (h₂ : ν₂ ∈ TT) (κ : P.P →₀ ℕ) (hκ : κ ∉ S₂) :
    monomialMoment (m.prod m') (ProductMonomialIntegrand X X' Fs d s₁ s₂ ν₁ ν₂) (b1 X X' l₁ l₂) κ = 0 := by
  have e := sourceBilinearIntegral_eq hMexp m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ ν₁ ν₂ κ (hX.big _ h₁) (hX'.big _ h₂)
  rw [if_pos ⟨h₁, h₂⟩] at e
  rw [← e]
  refine sourceBilinearIntegral_zeroκ hMexp hnm m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ (by linarith) _ _ _ ?_
  rw [hS₂] at hκ; push Not at hκ; exact hκ

include hMexp hnm hX hX' hL hS hS₂ in
theorem transfer {Y : Type} (lx b : P.P → Y → ℂ) (y : Y) (hbb : ∀ p, b (bar p) y = conj (b p y))
    (norms_le_uniformBound : ∀ p, b p y ≠ 0 → bigp p) :
    ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (QuadraticExpSeries fun p z => lx p z - b p z) (m.prod m') (H0 X X' Fs d s₁ s₂) (b0 X X' l₁ l₂) y =
      ∑ ν₁ ∈ TT, ∑ ν₂ ∈ TT, cf b y l₁ l₂ ν₁ ν₂ *
        ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (QuadraticExpSeries lx) (m.prod m') (ProductMonomialIntegrand X X' Fs d s₁ s₂ ν₁ ν₂) (b1 X X' l₁ l₂) y := by
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hdown : ∀ μ ∈ S₂, ∀ κ ≤ μ, κ ∈ S₂ := fun μ hμ κ hκ =>
    (hS₂ κ).2 ((len_mono hnm hκ).trans ((hS₂ μ).1 hμ))
  have hM0 : ∀ μ ∉ S₂, monomialMoment (m.prod m') (H0 X X' Fs d s₁ s₂) (b0 X X' l₁ l₂) μ = 0 := by
    intro μ hμ
    rw [M0_eq]
    refine sourceBilinearIntegral_zeroκ hMexp hnm m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ hL0 _ _ _ ?_
    rw [hS₂] at hμ; push Not at hμ; exact hμ
  set M0 := monomialMoment (m.prod m') (H0 X X' Fs d s₁ s₂) (b0 X X' l₁ l₂) with hyp209
  set v : (P.P →₀ ℕ) → ℂ := fun κ => MvPowerSeries.coeff κ (QuadraticExpSeries lx) y with hv
  set Bs := SourceBilinearIntegral m m' X X' Fs d s₁ s₂ l₁ l₂ with hBs
  set Bt : (P.P →₀ ℕ) → (P.P →₀ ℕ) → (P.P →₀ ℕ) → ℂ :=
    fun ν₁ ν₂ κ => monomialMoment (m.prod m') (ProductMonomialIntegrand X X' Fs d s₁ s₂ ν₁ ν₂) (b1 X X' l₁ l₂) κ with hBt
  rw [intS_sub_eq_sum_mono_mul_intS hMexp lx b _ _ _ S₂ hdown hM0 y]
  have inner : ∀ ν, ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (QuadraticExpSeries lx) (m.prod m') (fun u => H0 X X' Fs d s₁ s₂ u * mono (b0 X X' l₁ l₂ u) ν)
      (b0 X X' l₁ l₂) y = ∑ κ ∈ S₂, M0 (ν + κ) * v κ := by
    intro ν
    rw [intS_apply_eq_sum_monomialMoment _ _ _ _ S₂ (fun κ hκ => by
      rw [mom_mul_mono_eq_mom_add]; exact hM0 _ (fun h => hκ (hdown _ h _ le_add_self)))]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [mom_mul_mono_eq_mom_add]
  have step1 : ∑ ν ∈ S₂, ((fact ν : ℂ)⁻¹ * mono (fun p => -b p y) ν) *
      ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (QuadraticExpSeries lx) (m.prod m') (fun u => H0 X X' Fs d s₁ s₂ u * mono (b0 X X' l₁ l₂ u) ν) (b0 X X' l₁ l₂) y =
      ∑ κ ∈ S₂, v κ * ∑ ν ∈ S₂, ee b y ν * M0 (ν + κ) := by
    simp only [inner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ν _ => ?_
    unfold ee; ring
  rw [step1]
  have step2 : ∀ κ, ∑ ν ∈ S₂, ee b y ν * M0 (ν + κ) =
      ∑ ν₁ ∈ S, ∑ ν₂ ∈ S, cf b y l₁ l₂ ν₁ ν₂ * Bs ν₁ ν₂ κ := by
    intro κ
    simp only [hyp209, expand_e hMexp m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ b y hbb]
    rw [sum_antidiag_split S S₂ (fun k => cf b y l₁ l₂ k.1 (monomialCompBar k.2) * Bs k.1 (monomialCompBar k.2) κ)]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun ν₁ _ => ?_
      refine Finset.sum_nbij' monomialCompBar monomialCompBar (fun μ hμ => ?_) (fun μ hμ => ?_) (fun μ _ => mbar_mbar_eq_self μ)
        (fun μ _ => mbar_mbar_eq_self μ) fun μ _ => ?_
      · rw [hS, len_mbar_eq]; exact (hS μ).1 hμ
      · rw [hS, len_mbar_eq]; exact (hS μ).1 hμ
      · rfl
    · intro k hk
      constructor
      · by_contra h
        apply hk
        rw [hS] at h; push Not at h
        rw [hBs, sourceBilinearIntegral_zero1 hMexp hnm m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ _ _ _ h, mul_zero]
      · by_contra h
        apply hk
        rw [hS] at h; push Not at h
        rw [hBs, sourceBilinearIntegral_zero2 hMexp hnm m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ _ _ _ (by rw [len_mbar_eq]; exact h),
          mul_zero]
    · intro a ha c hc
      rw [hS₂, len_add, Nat.cast_mul]
      exact mul_le_mul ((hS a).1 ha) ((hS c).1 hc) (Nat.cast_nonneg _) hL0
  simp only [step2]
  have step3 : ∀ κ, ∑ ν₁ ∈ S, ∑ ν₂ ∈ S, cf b y l₁ l₂ ν₁ ν₂ * Bs ν₁ ν₂ κ =
      ∑ ν₁ ∈ TT, ∑ ν₂ ∈ TT, cf b y l₁ l₂ ν₁ ν₂ * Bt ν₁ ν₂ κ := by
    intro κ
    have hg : ∀ ν₁ ν₂, cf b y l₁ l₂ ν₁ ν₂ * Bs ν₁ ν₂ κ =
        if ν₁ ∈ TT ∧ ν₂ ∈ TT then cf b y l₁ l₂ ν₁ ν₂ * Bt ν₁ ν₂ κ else 0 := by
      intro ν₁ ν₂
      by_cases e : ee b y ν₁ = 0 ∨ ee b y ν₂ = 0
      · have : cf b y l₁ l₂ ν₁ ν₂ = 0 := by
          unfold cf; rcases e with e | e <;> simp [e]
        simp [this]
      · push Not at e
        rw [hBs, sourceBilinearIntegral_eq hMexp m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ ν₁ ν₂ κ
          (forall_mem_support_of_ee_ne_zero b y bigp norms_le_uniformBound ν₁ e.1) (forall_mem_support_of_ee_ne_zero b y bigp norms_le_uniformBound ν₂ e.2)]
        split_ifs <;> simp [hBt]
    simp only [hg]
    rw [sum_restrict S TT _ ?_]
    · refine Finset.sum_congr rfl fun ν₁ h₁ => Finset.sum_congr rfl fun ν₂ h₂ => ?_
      rw [if_pos ⟨h₁, h₂⟩]
    · intro ν₁ ν₂ h
      rw [ne_eq, ite_eq_right_iff, not_forall] at h
      obtain ⟨⟨h₁, h₂⟩, h⟩ := h
      have hB : Bt ν₁ ν₂ κ = Bs ν₁ ν₂ κ := by
        rw [hBs, sourceBilinearIntegral_eq hMexp m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ ν₁ ν₂ κ (hX.big _ h₁) (hX'.big _ h₂),
          if_pos ⟨h₁, h₂⟩]
      refine ⟨⟨?_, h₁⟩, ⟨?_, h₂⟩⟩
      · by_contra hc; apply h
        rw [hS] at hc; push Not at hc
        rw [hB, hBs, sourceBilinearIntegral_zero1 hMexp hnm m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ _ _ _ hc, mul_zero]
      · by_contra hc; apply h
        rw [hS] at hc; push Not at hc
        rw [hB, hBs, sourceBilinearIntegral_zero2 hMexp hnm m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ _ _ _ hc, mul_zero]
  simp only [step3, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν₁ h₁ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν₂ h₂ => ?_
  rw [intS_apply_eq_sum_monomialMoment _ _ _ _ S₂ (tgt_zero hMexp hnm m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ hL S₂ hS₂ ν₁ ν₂ h₁ h₂),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [hBt, hv]; ring

end two
end ArtinGaloisProofs.A6Flat
