import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.MirabolicTranslates.FourierCoefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.MirabolicTranslates.BlockMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.GluingRowFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.MirabolicFourierCoefficients (norm_sum_le_of_forall_norm_le₅)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem norm_vecMul_le_of_mem_integralGL (hb : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (u : Pl k) (κ : GL (Fin n) (u.adicCompletion k)) (hκ : κ ∈ KO u n) (v : Fin n → u.adicCompletion k) : ‖v ᵥ* κ.val‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  refine norm_sum_le_of_forall_norm_le₅ hb u _ _ _ (norm_nonneg _) fun i _ => ?_
  rw [norm_mul]
  calc _ ≤ ‖v‖ * 1 := mul_le_mul (norm_le_pi_norm v i) (((C.ko u κ).1 hκ i j).1) (norm_nonneg _) (norm_nonneg _)
    _ = _ := mul_one _

theorem norm_vecMul_eq_of_mem_integralGL (hb : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (u : Pl k) (κ : GL (Fin n) (u.adicCompletion k)) (hκ : κ ∈ KO u n) (v : Fin n → u.adicCompletion k) : ‖v ᵥ* κ.val‖ = ‖v‖ := by
  refine le_antisymm (norm_vecMul_le_of_mem_integralGL hb C u κ hκ v) ?_
  have := norm_vecMul_le_of_mem_integralGL hb C u κ⁻¹ (inv_mem hκ) (v ᵥ* κ.val)
  rwa [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one] at this

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ConverseTheoremPreliminaries.CongruenceSubgroupWeakApproximation → St_blk → ArchimedeanConverse.CongruenceTranslatePrescribedContent → ContentFunctionRules := by
  intro hbas hcmp hwap hblk _ k _ _ m T M A _ _ _ fx g1 c y
  have hb := hbas k
  have C := hcmp k (m + 1)
  have W := hwap k (m + 1) T (M ^ 2)
  have cinv : ∀ γ : GL (Fin (m + 1)) k, Cong T (M ^ 2) (rat γ) → Cong T (M ^ 2) (rat γ⁻¹) := fun γ h => by rw [map_inv]; exact ((W.2.2 _).2 h).1
  have cmul : ∀ γ γ' : GL (Fin (m + 1)) k, Cong T (M ^ 2) (rat γ) → Cong T (M ^ 2) (rat γ') → Cong T (M ^ 2) (rat (γ * γ')) := fun γ γ' h h' => by
    rw [map_mul]; exact ((W.2.2 _).2 h).2 _ h'
  have val : ∀ (y : G k (m + 1)) (γ : GL (Fin (m + 1)) k), Cong T (M ^ 2) (rat γ) → IsLastRowContentOff T (rat γ * y) c → TranslateValueAtContent T M A c y = A (rat γ * y) := by
    intro y γ hγ hco
    have hex : ∃ γ : GL (Fin (m + 1)) k, Cong T (M ^ 2) (rat γ) ∧ IsLastRowContentOff T (rat γ * y) c := ⟨γ, hγ, hco⟩
    unfold TranslateValueAtContent
    rw [dif_pos hex]
    obtain ⟨h1, h2⟩ := hex.choose_spec
    have e : rat (γ * hex.choose⁻¹) * (rat hex.choose * y) = rat γ * y := by rw [map_mul, map_inv]; group
    have := g1 (γ * hex.choose⁻¹) (rat hex.choose * y) c (cmul _ _ hγ (cinv _ h1)) h2 (by rw [e]; exact hco)
    rw [e] at this
    exact this.symm
  have zero : ∀ y : G k (m + 1), (¬ ∃ γ : GL (Fin (m + 1)) k, Cong T (M ^ 2) (rat γ) ∧ IsLastRowContentOff T (rat γ * y) c) → TranslateValueAtContent T M A c y = 0 := fun y h => by
    unfold TranslateValueAtContent; rw [dif_neg h]
  refine ⟨fun γ hγ => ⟨val y γ hγ, ?_⟩, fun κ k1 k2 => ?_⟩
  · by_cases hex : ∃ γ₁ : GL (Fin (m + 1)) k, Cong T (M ^ 2) (rat γ₁) ∧ IsLastRowContentOff T (rat γ₁ * y) c
    · obtain ⟨γ₁, h1, h2⟩ := hex
      have e : rat (γ₁ * γ⁻¹) * (rat γ * y) = rat γ₁ * y := by rw [map_mul, map_inv]; group
      rw [val (rat γ * y) (γ₁ * γ⁻¹) (cmul _ _ h1 (cinv _ hγ)) (by rw [e]; exact h2), e, val y γ₁ h1 h2]
    · rw [zero y hex, zero]
      rintro ⟨γ₂, h1, h2⟩
      exact hex ⟨γ₂ * γ, cmul _ _ h1 hγ, by rw [map_mul, mul_assoc]; exact h2⟩
  · have hco : ∀ γ : GL (Fin (m + 1)) k, IsLastRowContentOff T (rat γ * (y * κ)) c ↔ IsLastRowContentOff T (rat γ * y) c := by
      intro γ
      have e : ∀ u ∉ T, ‖lastRow₄ (gv u (rat γ * (y * κ)))‖ = ‖lastRow₄ (gv u (rat γ * y))‖ := fun u hu => by
        rw [← mul_assoc, map_mul, (hblk _ m 1 0 0).2.2.2.2.2.2 _ _]
        exact norm_vecMul_eq_of_mem_integralGL hb C u _ (k2 u hu) _
      exact ⟨fun h u hu => (e u hu).symm.trans (h u hu), fun h u hu => (e u hu).trans (h u hu)⟩
    by_cases hex : ∃ γ₁ : GL (Fin (m + 1)) k, Cong T (M ^ 2) (rat γ₁) ∧ IsLastRowContentOff T (rat γ₁ * y) c
    · obtain ⟨γ₁, h1, h2⟩ := hex
      rw [val (y * κ) γ₁ h1 ((hco γ₁).2 h2), val y γ₁ h1 h2, ← mul_assoc]
      exact fx κ _ k1 k2
    · rw [zero y hex, zero]
      rintro ⟨γ₂, h1, h2⟩
      exact hex ⟨γ₂, h1, (hco γ₂).1 h2⟩

end GeneralLinearForms.Proofs₂.GluingRowFunction
