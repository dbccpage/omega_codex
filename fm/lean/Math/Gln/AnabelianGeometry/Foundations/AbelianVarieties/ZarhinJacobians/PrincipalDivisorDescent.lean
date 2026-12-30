import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.EffectiveDegreeZero

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem mem_riemannRochSpace_of_isDivOf₂ {K F : Type} [Field K] [Field F] [Algebra K F] (f : F) (D : HDiv K F)
    (h : IsDivOf K F f D) : InL (-D) f ∧ InL D f⁻¹ := by
  refine ⟨fun V t ht => ?_, fun V t ht => ?_⟩
  · rw [h V t ht]; simp
  · rw [map_inv₀, h V t ht, ← zpow_neg]

theorem isDivOf_of_mem_riemannRochSpace {K F : Type} [Field K] [Field F] [Algebra K F] (g : F) (E : HDiv K F)
    (hg : g ≠ 0) (h1 : InL (-E) g) (h2 : InL E g⁻¹) : IsDivOf K F g E := by
  intro V t ht
  have a1 := h1 V t ht
  have a2 := h2 V t ht
  simp only [Finsupp.neg_apply, neg_neg] at a1
  rw [map_inv₀, zpow_neg] at a2
  have ha : V.1.valuation g ≠ 0 := by rwa [Ne, Valuation.zero_iff]
  have hb : V.1.valuation t ^ E V ≠ 0 := zpow_ne_zero _ (Voc_unif_ne_zero V ht)
  refine le_antisymm a1 ?_
  exact (inv_le_inv₀ (zero_lt_iff.2 ha) (zero_lt_iff.2 hb)).1 a2

theorem le_of_zpow_le_zpow_of_lt_one₅ {G : Type} [LinearOrderedCommGroupWithZero G] (a : G) (h0 : a ≠ 0) (h1 : a < 1)
    (m n : ℤ) (h : a ^ m ≤ a ^ n) : n ≤ m := by
  by_contra hc
  push Not at hc
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = m + (k + 1 : ℕ) := ⟨(n - m - 1).toNat, by omega⟩
  rw [hk, zpow_add₀ h0, zpow_natCast] at h
  have hp : a ^ (k + 1) < 1 := pow_lt_one₀ zero_le h1 (Nat.succ_ne_zero k)
  have hm : 0 < a ^ m := zero_lt_iff.2 (zpow_ne_zero _ h0)
  have := mul_lt_of_lt_one_right hm hp
  exact absurd h (not_le.2 this)

theorem mapDomain_mem_Prin {k F Ω E : Type} [Field k] [Field F] [Algebra k F] [Field Ω] [Field E]
    [Algebra Ω E] (j : F →+* E) (e : HPlace k F → HPlace Ω E)
    (hL : ∀ D : HDiv k F, LSp (Finsupp.mapDomain e D : HDiv Ω E) = Submodule.span Ω (j '' (LSp D : Set F)))
    (D : HDiv k F) (hD : D ∈ Prin k F) : (Finsupp.mapDomain e D : HDiv Ω E) ∈ Prin Ω E := by
  obtain ⟨f, hf, hfD⟩ := hD
  obtain ⟨i1, i2⟩ := mem_riemannRochSpace_of_isDivOf₂ f D hfD
  have m1 : j f ∈ LSp (Finsupp.mapDomain e (-D) : HDiv Ω E) := by
    rw [hL]; exact Submodule.subset_span ⟨f, mem_riemannRochSpace_iff_inL₃.2 i1, rfl⟩
  have m2 : j f⁻¹ ∈ LSp (Finsupp.mapDomain e D : HDiv Ω E) := by
    rw [hL]; exact Submodule.subset_span ⟨f⁻¹, mem_riemannRochSpace_iff_inL₃.2 i2, rfl⟩
  have hneg : (Finsupp.mapDomain e (-D) : HDiv Ω E) = -Finsupp.mapDomain e D :=
    map_neg (Finsupp.mapDomain.addMonoidHom e) D
  rw [hneg] at m1
  rw [map_inv₀] at m2
  exact ⟨j f, (map_ne_zero j).2 hf,
    isDivOf_of_mem_riemannRochSpace (j f) _ ((map_ne_zero j).2 hf) (mem_riemannRochSpace_iff_inL₃.1 m1) (mem_riemannRochSpace_iff_inL₃.1 m2)⟩

theorem principal_of_mapDomain_principal {k F Ω E : Type} [Field k] [Field F] [Algebra k F] [Field Ω] [Field E]
    [Algebra Ω E] (j : F →+* E) (e : HPlace k F → HPlace Ω E)
    (hL : ∀ D : HDiv k F, LSp (Finsupp.mapDomain e D : HDiv Ω E) = Submodule.span Ω (j '' (LSp D : Set F)))
    (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (hDv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (h1 : ∀ V : HPlace k F, V.deg = 1) (hDP : ∀ D ∈ Prin k F, HDiv.deg D = 0)
    (D : HDiv k F) (hd : HDiv.deg D = 0) (hD : (Finsupp.mapDomain e D : HDiv Ω E) ∈ Prin Ω E) :
    D ∈ Prin k F := by
  obtain ⟨h, hh, hhD⟩ := hD
  have m := mem_riemannRochSpace_iff_inL₃.2 (mem_riemannRochSpace_of_isDivOf₂ h _ hhD).2
  rw [hL] at m
  have hne : LSp D ≠ ⊥ := by
    intro hb
    rw [hb] at m
    simp at m
    exact hh m
  obtain ⟨f, hfm, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨G, hG⟩ := hDv f hf0
  have hpos : 0 ≤ D + G := by
    intro V
    obtain ⟨t, ht⟩ := hU V
    have a := mem_riemannRochSpace_iff_inL₃.1 hfm V t ht
    rw [hG V t ht] at a
    have := le_of_zpow_le_zpow_of_lt_one₅ _ (Voc_unif_ne_zero V ht) ht.1 _ _ a
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply]
    omega
  have hGP : G ∈ Prin k F := ⟨f, hf0, hG⟩
  have hdeg : HDiv.deg (D + G) = 0 := by
    have := (degHom k F).map_add D G
    change HDiv.deg (D + G) = HDiv.deg D + HDiv.deg G at this
    rw [this, hd, hDP G hGP, add_zero]
  have h0 := eq_zero_of_effective_of_deg_eq_zero₄ h1 _ hpos hdeg
  have : D = -G := eq_neg_of_add_eq_zero_left h0
  rw [this]
  exact (Prin k F).neg_mem hGP

end PadicSections.G.ZarhinThetaJacobians
