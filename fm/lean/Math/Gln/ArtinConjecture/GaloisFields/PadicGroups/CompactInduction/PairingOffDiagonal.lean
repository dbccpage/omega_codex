import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SupportClass
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.Contragredient
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SeparationOfPieces
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5e_indep
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem pair_off (L : Lam x n) {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (T : V₁ →ₗ[ℂ] (x.G n → L.V)) (T₂ : V₂ →ₗ[ℂ] (x.G n → Module.Dual ℂ L.V)) (B : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ)
    (hT : Set.range T = cIndSet L)
    (hB : ∀ (a : V₁) (b : V₂) (C : Finset (x.G n)), (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ k ∈ CenterMulIntegralPoints x n, c' ≠ k * c) →
      (∀ g, T a g ≠ 0 → ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, g = k * c) → B a b = ∑ c ∈ C, T₂ b c (T a c))
    {a : V₁} {b : V₂} {i k : Fin n} (ha : OnCls (i : ℤ) (T a)) (hb : OnCls (k : ℤ) (T₂ b)) (hik : i ≠ k) :
    B a b = 0 := by
  have hm : T a ∈ cIndSet L := hT ▸ Set.mem_range_self a
  let good : Set ℕ := {N | ∃ C : Finset (x.G n), C.card = N ∧ ∀ g, T a g ≠ 0 → ∃ c ∈ C, ∃ z ∈ CenterMulIntegralPoints x n, g = z * c}
  obtain ⟨C₀, hC₀⟩ := hm.2.1
  have hg : ∃ N, N ∈ good := ⟨_, C₀, rfl, hC₀⟩
  obtain ⟨C, hcard, hC⟩ := Nat.find_spec hg
  have hdis : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ z ∈ CenterMulIntegralPoints x n, c' ≠ z * c := by
    intro c hc c' hc' hne z hz he
    have hlt : (C.erase c').card < Nat.find hg := hcard ▸ Finset.card_erase_lt_of_mem hc'
    refine Nat.find_min hg hlt ⟨_, rfl, fun g hgne => ?_⟩
    obtain ⟨d, hd, z', hz', rfl⟩ := hC g hgne
    by_cases hdc : d = c'
    · subst hdc
      exact ⟨c, Finset.mem_erase.2 ⟨hne, hc⟩, z' * z, ArtinGaloisProofs.a5_e1b.centreCompact_mul_mem hz' hz, by rw [he, mul_assoc]⟩
    · exact ⟨d, Finset.mem_erase.2 ⟨hdc, hd⟩, z', hz', rfl⟩
  rw [hB a b C hdis hC]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h0 : T a c = 0
  · rw [h0, map_zero]
  · have h2 : T₂ b c = 0 := by
      by_contra h2
      exact hik (cls_uniq (ha c h0) (hb c h2))
    rw [h2]; rfl

end ArtinGaloisProofs.a5e_indep

namespace ArtinGalois.EllipticWhittakerLocal

open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.a5e_indep

theorem d6Indep_holds : ArtinGalois.EllipticWhittakerLocal.D6Indep := by
  unfold ArtinGalois.EllipticWhittakerLocal.D6Indep
  intro hE1a _ _ hID x n e ϖ ψ₀ β L σ₁ σ₂ T T₂ B j a b hn he h hψ hβ hL _ hTr _ hT₂i hT₂r hT₂e hB ha hb hsum i s hs
  let M : Lam x n := ArtinGaloisProofs.ContragredientInducingRep.dual L
  let T' : σ₂.V →ₗ[ℂ] (x.G n → M.V) := T₂
  have hI : IsIrreducibleCompactInduction M := fun S h1 h2 h3 h4 h5 => hID x n e ϖ ψ₀ β L S hn he h hψ hβ hL h1 h2 h3 h4 h5
  let b' : Fin n → σ₂.V := fun k => σ₂.π s (b k)
  have hb' : ∀ k : Fin n, OnCls (k : ℤ) (T' (b' k)) := fun k y hy => by
    have h1 : T₂ (b k) (y * s) ≠ 0 := fun h0 => hy ((hT₂e s (b k) y).trans h0)
    simpa using cls_right hs (hb k _ h1)
  let F : σ₂.V := ∑ k, b' k
  let Ws : Submodule ℂ σ₂.V := Submodule.span ℂ {v | ∃ g : x.G n, InCls 0 g ∧ v = σ₂.π g F}
  let W : Submodule ℂ (x.G n → M.V) := Ws.map T'
  have htr : ∀ g v, tr g (T' v) = T' (σ₂.π g v) := fun g v => funext fun y => (hT₂e g v y).symm
  have hW : ∀ f ∈ W, f ∈ cIndSet M := by
    rintro _ ⟨v, -, rfl⟩
    show T₂ v ∈ cIndDSet L
    rw [← hT₂r]; exact Set.mem_range_self v
  have hWt : ∀ g, InCls 0 g → ∀ f ∈ W, tr g f ∈ W := by
    rintro g hg _ ⟨v, hv, rfl⟩
    refine ⟨σ₂.π g v, ?_, (htr g v).symm⟩
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨g₀, hg₀, rfl⟩ := hv
      exact Submodule.subset_span ⟨g * g₀, by simpa using cls_mul hg hg₀, by rw [map_mul, Module.End.mul_apply]⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul r v _ hv => rw [map_smul]; exact Submodule.smul_mem _ r hv
  have hF : F ∈ Ws := Submodule.subset_span ⟨1, cls_one, by simp⟩
  have hFs : T' F ∈ supp (Finset.univ : Finset (Fin n)) := by
    rw [map_sum]
    refine Submodule.sum_mem _ fun k _ y hy => ⟨k, Finset.mem_univ k, hb' k y hy⟩
  have h1 := separate M hE1a hI h he hψ (ArtinGaloisProofs.ContragredientInducingRep.charpoly_neg_irr hβ) (ArtinGaloisProofs.ContragredientInducingRep.dual_has L h he ψ₀ hβ hL)
    W hW hWt Finset.univ (T' F) ⟨F, hF, rfl⟩ hFs i (Finset.mem_univ i)
  have hcut : cut (i : ℤ) (T' F) = T' (b' i) := by
    rw [map_sum, map_sum, Finset.sum_eq_single i (fun k _ hki => cut_off (Ne.symm hki) (hb' k))
      (fun h0 => absurd (Finset.mem_univ i) h0), cut_onCls (hb' i)]
  rw [hcut] at h1
  obtain ⟨v, hv, hve⟩ := h1
  have hvi : v = b' i := hT₂i hve
  subst hvi
  let Ψ : σ₂.V →ₗ[ℂ] ℂ := ∑ k, B (a k)
  have hoff : ∀ (g : x.G n), InCls 0 g → ∀ k l : Fin n, k ≠ l → B (a k) (σ₂.π g (b' l)) = 0 := by
    intro g hg k l hkl
    refine pair_off L T T₂ B hTr hB (ha k) (fun y hy => ?_) hkl
    exact cls_right0 hg (hb' l _ fun h0 => hy ((hT₂e g (b' l) y).trans h0))
  have hΨ : ∀ u ∈ Ws, Ψ u = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨g, hg, rfl⟩ := hu
      simp only [Ψ, F, LinearMap.sum_apply, map_sum]
      rw [← hsum (g * s) (by simpa using cls_mul hg hs)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k (fun l _ hl => hoff g hg l k hl) (fun h0 => absurd (Finset.mem_univ k) h0),
        map_mul, Module.End.mul_apply]
    | zero => exact map_zero Ψ
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul r v _ hv => rw [map_smul, hv, smul_zero]
  have h2 := hΨ _ hv
  simp only [Ψ, LinearMap.sum_apply] at h2
  rwa [Finset.sum_eq_single i (fun k _ hki => pair_off L T T₂ B hTr hB (ha k) (hb' i) hki)
    (fun h0 => absurd (Finset.mem_univ i) h0)] at h2

end ArtinGalois.EllipticWhittakerLocal
