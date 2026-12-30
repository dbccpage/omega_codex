import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.RootTransport.CloseValues
import Gln.AnabelianGeometry.Foundations.Valuations.RootTransport.IntegralCoefficients

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem rc1Val_holds : RootReductionAtValuationRing := by
  intro p _ E _ _ W Γ hΓ F hF hdeg hsp hclose x n hxW hxF hFx
  classical
  set P : E[X] := ∏ γ ∈ Γ, (X - C γ) with hP
  have hΓW : ∀ γ ∈ Γ, γ ∈ W := fun γ h => mem_valuationSubring_of_pow_char_pow_eq p W γ (hΓ γ h)
  have hPW := coeff_prod_X_sub_C_mem_valuationSubring W Γ hΓW
  have hFW : ∀ i, F.coeff i ∈ W := fun i => by
    have h1 : F.coeff i - P.coeff i ∈ W := (W.valuation_le_one_iff _).1 (le_of_lt (hclose i))
    have := W.add_mem _ _ h1 (hPW i); rwa [sub_add_cancel] at this
  have hrootW : ∀ α, F.eval α = 0 → α ∈ W := root_mem_valuationSubring_of_monic₂ W F hF hFW
  have hF0 : F ≠ 0 := hF.ne_zero
  have hex : ∀ α, F.eval α = 0 → ∃ γ ∈ Γ, W.valuation (α - γ) < 1 := by
    intro α hα
    have hαW := hrootW α hα
    have h1 := valuation_eval_sub_eval_lt_one₃ W F P hclose α hαW
    rw [hα, zero_sub, Valuation.map_neg, hP, eval_prod] at h1
    simp only [eval_sub, eval_X, eval_C] at h1
    rw [Finset.prod_eq_multiset_prod] at h1
    obtain ⟨a, ha, hv⟩ := exists_valuation_lt_one_of_prod_lt_one W _ (by
      intro a ha; obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 ha
      exact W.sub_mem hαW (hΓW γ hγ)) h1
    obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 ha
    exact ⟨γ, hγ, hv⟩
  have huniq : ∀ α γ γ', γ ∈ Γ → γ' ∈ Γ → W.valuation (α - γ) < 1 →
      W.valuation (α - γ') < 1 → γ = γ' :=
    fun α γ γ' hγ hγ' h h' => eq_of_periodic_of_valuation_sub_lt_one p W γ γ' (hΓ γ hγ) (hΓ γ' hγ')
      (valuation_sub_lt_one_trans₂ W γ γ' α (valuation_sub_lt_one_symm₂ W _ _ h) h')
  have hex2 : ∀ γ ∈ Γ, ∃ α, F.eval α = 0 ∧ W.valuation (α - γ) < 1 := by
    intro γ hγ
    have h1 := valuation_eval_sub_eval_lt_one₃ W F P hclose γ (hΓW γ hγ)
    have hPγ : P.eval γ = 0 := by
      rw [hP, eval_prod]; exact Finset.prod_eq_zero hγ (by simp)
    rw [hPγ, sub_zero, hsp.eval_eq_prod_roots_of_monic hF] at h1
    obtain ⟨a, ha, hv⟩ := exists_valuation_lt_one_of_prod_lt_one W _ (by
      intro a ha; obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 ha
      exact W.sub_mem (hΓW γ hγ) (hrootW β ((mem_roots hF0).1 hβ))) h1
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 ha
    exact ⟨β, (mem_roots hF0).1 hβ, valuation_sub_lt_one_symm₂ W _ _ hv⟩
  let φ : E → E := fun α => if h : F.eval α = 0 then (hex α h).choose else 0
  have hφ : ∀ α (h : F.eval α = 0), φ α ∈ Γ ∧ W.valuation (α - φ α) < 1 := by
    intro α h; simp only [φ, dif_pos h]; exact (hex α h).choose_spec
  set Rf := F.roots.toFinset with hRfd
  have hRf : ∀ α, α ∈ Rf ↔ F.eval α = 0 := fun α => by
    rw [hRfd, Multiset.mem_toFinset, mem_roots hF0, IsRoot.def]
  have hsurj : Γ ⊆ Rf.image φ := by
    intro γ hγ; obtain ⟨α, hα, hv⟩ := hex2 γ hγ
    exact Finset.mem_image.2 ⟨α, (hRf α).2 hα, huniq α _ _ (hφ α hα).1 hγ (hφ α hα).2 hv⟩
  have hcardR : Rf.card ≤ Γ.card := by
    rw [← hdeg, hsp.natDegree_eq_card_roots]; exact Multiset.toFinset_card_le _
  have himg : (Rf.image φ).card = Rf.card :=
    le_antisymm Finset.card_image_le (le_trans hcardR (Finset.card_le_card hsurj))
  have hinj : Set.InjOn φ Rf := Finset.card_image_iff.1 himg
  have hxroot : ∀ α, F.eval α = 0 → F.eval (x α) = 0 := by
    intro α h
    have : (F.map (x : E →+* E)).eval ((x : E →+* E) α) = (x : E →+* E) (F.eval α) := by
      rw [eval_map, eval₂_hom]
    rw [hFx, h, map_zero] at this; exact this
  have hxφ : ∀ α (h : F.eval α = 0), φ (x α) = φ α ^ (p ^ n) := by
    intro α h
    have hα := hφ α h
    have hxα := hφ (x α) (hxroot α h)
    have hαW := hrootW α h
    have e1 : W.valuation (x α - α ^ p ^ n) < 1 := hxF α hαW
    have e2 : W.valuation (α ^ p ^ n - φ α ^ p ^ n) < 1 :=
      valuation_pow_sub_pow_lt_one₁₂ W α (φ α) hαW (hΓW _ hα.1) hα.2 _
    apply eq_of_periodic_of_valuation_sub_lt_one p W _ _ (hΓ _ hxα.1) (frobenius_periodic_pow p _ (hΓ _ hα.1) _)
    exact valuation_sub_lt_one_trans₂ W _ _ (x α) (valuation_sub_lt_one_symm₂ W _ _ hxα.2) (valuation_sub_lt_one_trans₂ W _ _ _ e1 e2)
  have hset : {α | F.eval α = 0 ∧ x α = α} = {α | α ∈ Rf ∧ φ α ^ (p ^ n) = φ α} := by
    ext α; simp only [Set.mem_setOf_eq, hRf]
    constructor
    · rintro ⟨h, hx⟩; exact ⟨h, by rw [← hxφ α h, hx]⟩
    · rintro ⟨h, hq⟩
      refine ⟨h, hinj (Finset.mem_coe.2 ((hRf _).2 (hxroot α h))) (Finset.mem_coe.2 ((hRf _).2 h)) ?_⟩
      rw [hxφ α h, hq]
  have himg2 : φ '' {α | α ∈ Rf ∧ φ α ^ (p ^ n) = φ α} = {γ | γ ∈ Γ ∧ γ ^ (p ^ n) = γ} := by
    ext γ; constructor
    · rintro ⟨α, ⟨h, hq⟩, rfl⟩; exact ⟨(hφ α ((hRf α).1 h)).1, hq⟩
    · rintro ⟨hγ, hq⟩
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 (hsurj hγ)
      exact ⟨α, ⟨hα, hq⟩, rfl⟩
  rw [hset, ← himg2, Set.InjOn.ncard_image (hinj.mono (fun a ha => Finset.mem_coe.2 ha.1))]

end G
end PadicSections

end
