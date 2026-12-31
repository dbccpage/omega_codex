import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CanonicalRing.BasePointFreePencil

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem valuation_div_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (E : C.Dv)
    (j : ℕ) (V : C.CurvePlace₂) (τ : C.F) (hτ : B.IsUnif V τ) (a s : C.F)
    (ha : V.1.valuation a ≤ V.1.valuation τ ^ (-(((j + 1) • E) V)))
    (hs : V.1.valuation s = V.1.valuation τ ^ (-E V)) :
    V.1.valuation (a / s) ≤ V.1.valuation τ ^ (-((j • E) V)) := by
  have hγ : V.1.valuation τ ≠ 0 := B.Voc_unif_ne_zero V hτ
  rw [map_div₀, hs, div_eq_mul_inv, ← zpow_neg, neg_neg]
  have e : V.1.valuation τ ^ (-((j • E) V)) =
      V.1.valuation τ ^ (-(((j + 1) • E) V)) * V.1.valuation τ ^ (E V) := by
    rw [← zpow_add₀ hγ]
    congr 1
    simp only [Finsupp.smul_apply, nsmul_eq_mul]
    push_cast; ring
  rw [e]
  exact mul_le_mul_left ha _

theorem noether_canonicalGeneration_step (hRs : ResidueStatement) : CanonicalGenerationInductiveStep := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ hN
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hg : B.IsGenus Ω C.F (C.g : ℤ) := hC.2.1
  have hR := hRs p K k Ω hp hU C hC Δ
  have hg3 := hN.1
  have hdegK := hR.2.1
  have hun : ∀ V : C.CurvePlace₂, B.IsUnif V (un C V) := fun V => by
    have hex : ∃ τ : C.F, B.IsUnif V τ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 V
    unfold un; rw [dif_pos hex]; exact Classical.choose_spec hex
  have hdegn : ∀ j : ℕ, B.HDiv.deg (j • Δ.K₀) = j * (2 * (C.g : ℤ) - 2) := by
    intro j
    rw [← hdegK]
    change (B.degHom Ω C.F) (j • Δ.K₀) = _
    rw [map_nsmul, nsmul_eq_mul]
    rfl
  have hl : ∀ j : ℕ, 2 ≤ j → (Module.finrank Ω (B.LSp (j • Δ.K₀)) : ℤ) =
      j * (2 * (C.g : ℤ) - 2) + 1 - C.g := by
    intro j hj
    rw [← hdegn j]
    refine PadicSections.G.RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hg ?_
    rw [hdegn]
    have : (2 : ℤ) ≤ j := by exact_mod_cast hj
    have : (3 : ℤ) ≤ C.g := by exact_mod_cast hg3
    nlinarith
  obtain ⟨s₀, hs₀, s₁, hs₁, h0, h1, hpen⟩ := exists_basePointFree_canonical_pencil hRs p K k Ω hp hU C hC Δ hN
  refine ⟨3, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  haveI : ∀ X : C.Dv, FiniteDimensional Ω (B.LSp X) := fun X => (hg.1 X).1
  set L := B.LSp ((j + 1) • Δ.K₀) with hLd
  set A := L.map (LinearMap.mulLeft Ω s₀) with hAd
  set Bs := L.map (LinearMap.mulLeft Ω s₁) with hBd
  have hA : Module.finrank Ω A = Module.finrank Ω L :=
    (Submodule.equivMapOfInjective _ (mul_right_injective₀ h0) L).finrank_eq.symm
  have hB : Module.finrank Ω Bs = Module.finrank Ω L :=
    (Submodule.equivMapOfInjective _ (mul_right_injective₀ h1) L).finrank_eq.symm
  have e2 : Δ.K₀ + (j + 1) • Δ.K₀ = (j + 1 + 1) • Δ.K₀ := by rw [add_comm]; exact (succ_nsmul Δ.K₀ (j + 1)).symm
  have hmapL : ∀ s ∈ B.LSp Δ.K₀, L.map (LinearMap.mulLeft Ω s) ≤ B.LSp ((j + 1 + 1) • Δ.K₀) := by
    intro s hs
    refine Submodule.map_le_iff_le_comap.2 (fun a ha => ?_)
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← e2]
    exact LSp_mul_le _ _ (Submodule.mul_mem_mul hs ha)
  have hmapM : ∀ s ∈ B.LSp Δ.K₀, L.map (LinearMap.mulLeft Ω s) ≤ B.LSp Δ.K₀ * L := by
    intro s hs
    refine Submodule.map_le_iff_le_comap.2 (fun a ha => ?_)
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
    exact Submodule.mul_mem_mul hs ha
  have hAB : A ⊔ Bs ≤ B.LSp ((j + 1 + 1) • Δ.K₀) := sup_le (hmapL s₀ hs₀) (hmapL s₁ hs₁)
  have hAB2 : A ⊔ Bs ≤ B.LSp Δ.K₀ * L := sup_le (hmapM s₀ hs₀) (hmapM s₁ hs₁)
  have hinf : A ⊓ Bs ≤ (B.LSp (j • Δ.K₀)).map (LinearMap.mulLeft Ω (s₀ * s₁)) := by
    rintro f ⟨hfA, hfB⟩
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hfA
    obtain ⟨b, hb, hab⟩ := Submodule.mem_map.1 hfB
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply] at hab
    refine Submodule.mem_map.2 ⟨a / s₁, ?_, ?_⟩
    · refine Submodule.subset_span (fun V τ hτ => ?_)
      have hve := PadicSections.G.DerivationRegularUniformizer.unif_val_eq V (hun V) hτ
      have ha' := PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 ha V τ hτ
      have hb' := PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 hb V τ hτ
      rcases hpen V with h | h
      · have e : a / s₁ = b / s₀ := by
          rw [div_eq_div_iff h1 h0]; linear_combination -hab
        rw [e]
        exact valuation_div_le Δ.K₀ j V τ hτ b s₀ hb' (by rw [h, hve])
      · exact valuation_div_le Δ.K₀ j V τ hτ a s₁ ha' (by rw [h, hve])
    · rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply]
      field_simp
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A Bs
  have hinfle : Module.finrank Ω ↥(A ⊓ Bs) ≤ Module.finrank Ω (B.LSp (j • Δ.K₀)) :=
    (Submodule.finrank_mono hinf).trans (Submodule.finrank_map_le _ _)
  have key : (Module.finrank Ω (B.LSp ((j + 1 + 1) • Δ.K₀)) : ℤ) =
      2 * (Module.finrank Ω L : ℤ) - Module.finrank Ω (B.LSp (j • Δ.K₀)) := by
    rw [hLd, hl (j + 1 + 1) (by omega), hl (j + 1) (by omega), hl j (by omega)]
    push_cast; ring
  have hge : Module.finrank Ω (B.LSp ((j + 1 + 1) • Δ.K₀)) ≤ Module.finrank Ω ↥(A ⊔ Bs) := by
    rw [hA, hB] at hdim
    omega
  have heq : A ⊔ Bs = B.LSp ((j + 1 + 1) • Δ.K₀) := Submodule.eq_of_le_of_finrank_le hAB hge
  rw [← heq]
  exact hAB2

end PadicSections.G.Mv
