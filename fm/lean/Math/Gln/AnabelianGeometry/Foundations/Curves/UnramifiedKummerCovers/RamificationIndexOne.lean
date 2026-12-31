import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedKummerCovers.CountStatements
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B

variable {κ₀ κ κ₁ : Type} [Field κ₀] [Field κ] [Field κ₁] [Algebra κ₀ κ] [Algebra κ κ₁]
  [Algebra κ₀ κ₁] [IsScalarTower κ₀ κ κ₁]

def autPreservingBaseOfAlgEquiv (σ : κ₁ ≃ₐ[κ] κ₁) : ConstantPreservingAut₃ κ₀ κ₁ :=
  ⟨σ.toRingEquiv, fun c => ⟨c, by
      change σ (algebraMap κ₀ κ₁ c) = _
      rw [IsScalarTower.algebraMap_apply κ₀ κ κ₁, σ.commutes]⟩,
    fun c => ⟨c, by
      change σ.symm (algebraMap κ₀ κ₁ c) = _
      rw [IsScalarTower.algebraMap_apply κ₀ κ κ₁, σ.symm.commutes]⟩⟩

theorem GrdR1CntR_mem (σ : κ₁ ≃ₐ[κ] κ₁) (W : HPlace κ₀ κ₁) (a : κ₁) :
    a ∈ (HPlace.push (autPreservingBaseOfAlgEquiv (κ₀ := κ₀) σ) W).1 ↔ σ.symm a ∈ W.1 := Iff.rfl

theorem GrdR1CntR_over (σ : κ₁ ≃ₐ[κ] κ₁) (W : HPlace κ₀ κ₁) (P : HPlace κ₀ κ)
    (h : V.PlaceLiesOver₅ W P) : V.PlaceLiesOver₅ (HPlace.push (autPreservingBaseOfAlgEquiv (κ₀ := κ₀) σ) W) P := by
  unfold V.PlaceLiesOver₅ at h ⊢
  rw [← h]
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, GrdR1CntR_mem]
  change σ.symm (algebraMap κ κ₁ x) ∈ W.1 ↔ algebraMap κ κ₁ x ∈ W.1
  rw [σ.symm.commutes]

theorem GrdR1CntR_inj (W : HPlace κ₀ κ₁)
    (hun : ∀ σ : κ₁ ≃ₐ[κ] κ₁, (∀ a, σ a ∈ W.1 ↔ a ∈ W.1) → σ = 1) :
    Function.Injective fun σ : κ₁ ≃ₐ[κ] κ₁ => HPlace.push (autPreservingBaseOfAlgEquiv (κ₀ := κ₀) σ) W := by
  intro σ τ h
  have h' : ∀ a, σ.symm a ∈ W.1 ↔ τ.symm a ∈ W.1 := fun a => by
    rw [← GrdR1CntR_mem (κ₀ := κ₀) σ W, ← GrdR1CntR_mem (κ₀ := κ₀) τ W]
    simp only at h
    rw [h]
  have h1 := hun (τ⁻¹ * σ) fun a => by
    change τ.symm (σ a) ∈ W.1 ↔ a ∈ W.1
    rw [← h' (σ a), AlgEquiv.symm_apply_apply]
  rw [inv_mul_eq_one] at h1
  exact h1.symm

theorem GrdR1CntR_holds : UnramifiedRadicalDivisorDivisible := by
  intro κ₀ κ κ₁ _ _ _ _ _ _ _ _ l hl hl0 hF hfd hgal hun y z hz
  classical
  have hsep : Algebra.IsSeparable κ κ₁ := inferInstance
  obtain ⟨hF1, hfund⟩ := fundamentalIdentityRamification_holds κ₀ κ κ₁ hF hfd hsep
  obtain ⟨-, hUκ, hDκ, -, -, -, -⟩ := V.CBaseT_base κ₀ κ hF
  obtain ⟨-, hU1, hD1, -, -, -, -⟩ := V.CBaseT_base κ₀ κ₁ hF1
  obtain ⟨D, hD⟩ := hDκ (y : κ) y.ne_zero
  refine ⟨D, hD, fun P => ?_⟩
  obtain ⟨S, e, hS, he, hsum⟩ := hfund P
  have hn : 0 < Module.finrank κ κ₁ := Module.finrank_pos
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.sum_empty] at hsum
    omega
  obtain ⟨W, hWS⟩ := hSne
  have hWP := (hS W).1 hWS
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (κ₁ ≃ₐ[κ] κ₁)),
      HPlace.push (autPreservingBaseOfAlgEquiv (κ₀ := κ₀) σ) W ∈ S := fun σ _ =>
    (hS _).2 (GrdR1CntR_over σ W P hWP)
  have hcardS : Fintype.card (κ₁ ≃ₐ[κ] κ₁) ≤ S.card := by
    have := Finset.card_le_card_of_injOn (fun σ => HPlace.push (autPreservingBaseOfAlgEquiv (κ₀ := κ₀) σ) W) hmaps
      (fun σ _ τ _ h => GrdR1CntR_inj W (fun σ hσ => hun W σ hσ) h)
    simpa using this
  have hG : Fintype.card (κ₁ ≃ₐ[κ] κ₁) = Module.finrank κ κ₁ := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank κ κ₁
  have heW : e W = 1 := by
    have h1 : ∑ V' ∈ S.erase W, 1 ≤ ∑ V' ∈ S.erase W, e V' :=
      Finset.sum_le_sum fun V' hV' => (he V' (Finset.mem_of_mem_erase hV')).1
    have h2 := Finset.add_sum_erase S e hWS
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hWS] at h1
    have h3 := (he W hWS).1
    omega
  have hram := (he W hWS).2
  rw [heW] at hram
  obtain ⟨t, ht⟩ := hUκ P
  obtain ⟨t', ht'⟩ := hU1 W
  have ht0 : t ≠ 0 := fun h0 => Voc_unif_ne_zero P ht (by simp [h0])
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow hl.ne_zero] at hz
    exact ((map_ne_zero _).2 y.ne_zero) hz.symm
  obtain ⟨D1, hD1z⟩ := hD1 z hz0
  have hvy := hD P t ht
  have htr := RamificationValuationTransfer.val_transfer (k := κ₀) hWP (b := t ^ D P) (zpow_ne_zero _ ht0)
    (a := (y : κ)) (by rw [hvy, map_zpow₀])
  rw [map_zpow₀, map_zpow₀, hram.2 t t' ht ht', pow_one, ← hz, map_pow, hD1z W t' ht',
    ← zpow_natCast, ← zpow_mul] at htr
  set γ := W.1.valuation t' with hγ
  have hγ1 : γ < 1 := ht'.1
  have hγ0 : 0 < γ := by
    rw [zero_lt_iff]
    exact Voc_unif_ne_zero W ht'
  have heq : D1 W * (l : ℤ) = D P := by
    rcases lt_trichotomy (D1 W * (l : ℤ)) (D P) with h | h | h
    · exact absurd htr (ne_of_gt (zpow_lt_zpow_right_of_lt_one₀ hγ0 hγ1 h))
    · exact h
    · exact absurd htr (ne_of_lt (zpow_lt_zpow_right_of_lt_one₀ hγ0 hγ1 h))
  exact ⟨D1 W, by rw [← heq, mul_comm]⟩

end G
end PadicSections
