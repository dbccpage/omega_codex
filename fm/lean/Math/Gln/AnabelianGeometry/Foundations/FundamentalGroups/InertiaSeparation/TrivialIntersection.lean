import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSeparation.Decomposition
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Pushforward

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S S' : Set (HPlace k L)}
  (D : SdDatum l) (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l S') (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S)

theorem ptTwSep_coreC (hb : twBase k L A l) (hSS : S ⊆ S') (hle : twT k L A l S ≤ twT k L A l S')
    (hrest : ∀ (g : D.E) (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) →
      ((eb (g : DatumQuotientGroup D) y : twT k L A l S) : A) = ((e g y' : twT k L A l S') : A))
    (Wc : Fin D.r → towerPlace k L A l S')
    (hst : ∀ i, twStab (Wc i) = (Subgroup.zpowers (e (D.c i))).topologicalClosure)
    (hcov : ∀ W : towerPlace k L A l S, twOverSet k L S _ W.1 →
      ∃ i, W.1.comap (algebraMap L _) = (Wc i).1.comap (algebraMap L _))
    (hRk : characterLiftRankFormula D) :
    (∀ W : towerPlace k L A l S, twOverSet k L S _ W.1 → twStab W ≠ ⊥) ∧
    ∀ W W' : towerPlace k L A l S, twOverSet k L S _ W.1 → twOverSet k L S _ W'.1 → W ≠ W' →
      twStab W ⊓ twStab W' = ⊥ := by
  have hgen : ∀ i, quotientPlaceGenerators D i = QuotientGroup.mk (s := sdJ D) (D.c i) := fun _ => rfl
  constructor
  · intro W hW hbot
    obtain ⟨i, hi⟩ := hcov W hW
    obtain ⟨h, X, hU, rfl⟩ := ptTwSep_decomp D e eb hb hle hrest hi
    have hm : eb (quotientPlaceGenerators D i) ∈ twStab X := by
      rw [hgen]
      exact ptTwSep_stab_ge D e eb hle hrest (hst i) hU
        (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
    rw [towerPlaceTranslate_stab] at hbot
    have h1 := Subgroup.mem_map_of_mem (MulAut.conj h).toMonoidHom hm
    rw [hbot, Subgroup.mem_bot] at h1
    exact hRk.2.2.1 i ((map_eq_one_iff eb eb.injective).1
      ((map_eq_one_iff (MulAut.conj h) (MulAut.conj h).injective).1 h1))
  · intro W1 W2 hW1 hW2 hne
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    by_contra hσ1
    obtain ⟨i, hi⟩ := hcov W1 hW1
    obtain ⟨j, hj⟩ := hcov W2 hW2
    obtain ⟨h₁, X1, hU1, rfl⟩ := ptTwSep_decomp D e eb hb hle hrest hi
    obtain ⟨h₂, X2, hU2, rfl⟩ := ptTwSep_decomp D e eb hb hle hrest hj
    rw [Subgroup.mem_inf, towerPlaceTranslate_stab, towerPlaceTranslate_stab, Subgroup.mem_map, Subgroup.mem_map] at hσ
    obtain ⟨⟨τ1, hτ1, hc1⟩, ⟨τ2, hτ2, hc2⟩⟩ := hσ
    obtain ⟨v1, hv1, rfl⟩ := ptTwSep_stab_le D e eb hb hSS hle hrest (hst i) hU1 hτ1
    obtain ⟨v2, hv2, rfl⟩ := ptTwSep_stab_le D e eb hb hSS hle hrest (hst j) hU2 hτ2
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hc1 hc2
    have e1 : h₁ * eb v1 * h₁⁻¹ = h₂ * eb v2 * h₂⁻¹ := hc1.trans hc2.symm
    have key : eb.symm (h₂⁻¹ * h₁) * v1 * (eb.symm (h₂⁻¹ * h₁))⁻¹ = v2 := by
      apply eb.injective
      rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
      rw [show eb v2 = h₂⁻¹ * (h₂ * eb v2 * h₂⁻¹) * h₂ by group, ← e1]
      group
    have hv2ne : v2 ≠ 1 := by
      rintro rfl
      apply hσ1
      rw [← hc2, map_one, mul_one, mul_inv_cancel]
    rw [← hgen] at hv1 hv2
    obtain ⟨rfl, hw⟩ := hRk.2.2.2 i j (eb.symm (h₂⁻¹ * h₁))
      ⟨v1, hv1, key ▸ hv2ne, key ▸ hv2⟩
    have hX : X1 = X2 := ptTwSep_under_unique hle hU1 hU2
    rw [hgen] at hw
    have hs := ptTwSep_stab_ge D e eb hle hrest (hst i) hU1 hw
    rw [ContinuousMulEquiv.apply_symm_apply] at hs
    apply hne
    rw [show h₁ = h₂ * (h₂⁻¹ * h₁) by group, ptTwSep_tr_mul, ptTwSep_tr_stab hs, hX]

end G
end PadicSections

end
