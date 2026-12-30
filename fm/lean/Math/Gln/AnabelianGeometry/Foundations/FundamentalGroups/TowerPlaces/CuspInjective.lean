import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspsFinite

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem ptCuspD_uniq {S : Set (HPlace k L)}
    (hne : ∀ W : towerPlace k L A l S, twOverSet k L S _ W.1 → twStab W ≠ ⊥)
    (hmeet : ∀ W W' : towerPlace k L A l S, twOverSet k L S _ W.1 → twOverSet k L S _ W'.1 → W ≠ W' →
      twStab W ⊓ twStab W' = ⊥) :
    ∀ W₁ W₂ : towerPlace k L A l S, twOverSet k L S _ W₁.1 → twOverSet k L S _ W₂.1 →
      twStab W₁ ≤ twStab W₂ → W₁ = W₂ := by
  intro W₁ W₂ h1 h2 hle
  by_contra hne'
  apply hne W₁ h1
  rw [← hmeet W₁ W₂ h1 h2 hne', inf_eq_left.2 hle]

theorem ptCuspD_inj {S : Set (HPlace k L)} {S' : Set (HPlace k' L')} (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S')
    (hA' : Algebra.IsAlgebraic L' A')
    (hG : IsGalois L (twT k L A l S)) (hG' : IsGalois L' (twT k' L' A' l S'))
    (hQ : ∀ c : k, ph (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c) ^ Q)
    (hQ' : ∀ c : k', ps (algebraMap L' _ (algebraMap k' L' c)) =
      algebraMap L' _ (algebraMap k' L' c) ^ Q)
    (hOv : ∀ W : ValuationSubring (twT k L A l S),
      twOverSet k L S _ W ↔ twOverSet k L S _ (W.comap ph.toRingHom))
    (hOv' : ∀ W : ValuationSubring (twT k' L' A' l S'),
      twOverSet k' L' S' _ W ↔ twOverSet k' L' S' _ (W.comap ps.toRingHom))
    (hcj : ∀ g : towerGaloisGroup₂ k L A l S, ∃ g', twIsConj ph g g')
    (hCj : ∀ g g', twIsConj ph g g' → twIsConj ps (al g) (al g'))
    (hIn : ∀ I ∈ towerInertiaGroupsOverSet l S, I.map al.toMulEquiv.toMonoidHom ∈ towerInertiaGroupsOverSet l S')
    (hU : ∀ W₁ W₂ : towerPlace k L A l S, twOverSet k L S _ W₁.1 → twOverSet k L S _ W₂.1 →
      twStab W₁ ≤ twStab W₂ → W₁ = W₂)
    (hU' : ∀ W₁ W₂ : towerPlace k' L' A' l S', twOverSet k' L' S' _ W₁.1 → twOverSet k' L' S' _ W₂.1 →
      twStab W₁ ≤ twStab W₂ → W₁ = W₂)
    (N : Subgroup (towerGaloisGroup₂ k L A l S)) (M : Subgroup (towerGaloisGroup₂ k' L' A' l S'))
    (hNM : ∀ g, g ∈ N ↔ al g ∈ M) (hNo : IsOpen (N : Set (towerGaloisGroup₂ k L A l S)))
    (hMo : IsOpen (M : Set (towerGaloisGroup₂ k' L' A' l S'))) (hst : ptStab N ph)
    (hfin' : {V | V ∈ towerLayerFixedPlaces M ps ∧ ptOverS M V}.Finite) :
    {V | V ∈ towerLayerFixedPlaces N ph ∧ ptOverS N V}.ncard ≤ {V | V ∈ towerLayerFixedPlaces M ps ∧ ptOverS M V}.ncard := by
  classical
  have hpart : ∀ W : towerPlace k L A l S, twOverSet k L S _ W.1 →
      ∃ W' : towerPlace k' L' A' l S', twOverSet k' L' S' _ W'.1 ∧
        (twStab W).map al.toMulEquiv.toMonoidHom = twStab W' := by
    intro W hW
    obtain ⟨W', hW', he⟩ := hIn _ ⟨W, hW, rfl⟩
    exact ⟨W', hW', he⟩
  have L1 : ∀ (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) (W' : towerPlace k' L' A' l S'),
      twOverSet k L S _ W.1 → twOverSet k' L' S' _ W'.1 →
      (twStab W).map al.toMulEquiv.toMonoidHom = twStab W' →
      (twStab (ptCuspA_act g W)).map al.toMulEquiv.toMonoidHom =
        twStab (ptCuspA_act (al g) W') := by
    intro g W W' hW hW' he
    have hgW : twOverSet k L S _ (ptCuspA_act g W).1 := (ptCuspA_overS_act g W).2 hW
    obtain ⟨W'', hW'', he''⟩ := hpart _ hgW
    have : W'' = ptCuspA_act (al g) W' := by
      apply hU' _ _ hW'' ((ptCuspA_overS_act _ W').2 hW')
      rw [← he'']
      rintro _ ⟨τ, hτ, rfl⟩
      have h1 := ptCuspA_stab_act_inv g τ W hτ
      have h2 : al (g⁻¹ * τ * g) ∈ twStab W' := by
        rw [← he]; exact ⟨_, h1, rfl⟩
      have h3 := ptCuspA_stab_act (al g) (al (g⁻¹ * τ * g)) W' h2
      have e : al g * al (g⁻¹ * τ * g) * (al g)⁻¹ = al τ := by
        rw [map_mul, map_mul, map_inv]; group
      rw [e] at h3
      exact h3
    rw [he'', this]
  have L2 : ∀ (W : towerPlace k L A l S) (W' : towerPlace k' L' A' l S'),
      twOverSet k L S _ W.1 → twOverSet k' L' S' _ W'.1 →
      (twStab W).map al.toMulEquiv.toMonoidHom = twStab W' →
      (twStab (towerPlaceComap₂ ph Q hQ W)).map al.toMulEquiv.toMonoidHom =
        twStab (towerPlaceComap₂ ps Q hQ' W') := by
    intro W W' hW hW' he
    have hpW : twOverSet k L S _ (towerPlaceComap₂ ph Q hQ W).1 := (hOv W.1).1 hW
    have hpW' : twOverSet k' L' S' _ (towerPlaceComap₂ ps Q hQ' W').1 := (hOv' W'.1).1 hW'
    obtain ⟨W'', hW'', he''⟩ := hpart _ hpW
    have : W'' = towerPlaceComap₂ ps Q hQ' W' := by
      apply hU' _ _ hW'' hpW'
      rw [← he'']
      rintro _ ⟨τ, hτ, rfl⟩
      obtain ⟨τ', hc⟩ := hcj τ
      have h1 := conj_mem_stab_of_mem_stab_towerPlaceComap ph Q hQ W τ τ' hc hτ
      have h2 : al τ' ∈ twStab W' := by rw [← he]; exact ⟨_, h1, rfl⟩
      exact mem_stab_towerPlaceComap_of_conj_mem_stab ps Q hQ' W' (al τ) (al τ') (hCj τ τ' hc) h2
    rw [he'', this]
  have L3 : ∀ (W₁ W₂ : towerPlace k L A l S) (W' : towerPlace k' L' A' l S'), twOverSet k L S _ W₁.1 →
      twOverSet k L S _ W₂.1 → (twStab W₁).map al.toMulEquiv.toMonoidHom = twStab W' →
      (twStab W₂).map al.toMulEquiv.toMonoidHom = twStab W' → W₁ = W₂ := by
    intro W₁ W₂ W' h1 h2 e1 e2
    apply hU _ _ h1 h2
    rw [← e2] at e1
    exact (Subgroup.map_injective al.toMulEquiv.injective e1).le
  have hlift : ∀ V : {V | V ∈ towerLayerFixedPlaces N ph ∧ ptOverS N V},
      ∃ W : towerPlace k L A l S, ptCuspA_res N W = V.1.1 := fun V => ptCuspB_surj N V.1
  choose ω hω using hlift
  have hωo : ∀ V, twOverSet k L S _ (ω V).1 := by
    intro V
    obtain ⟨U, hU, hVU⟩ := V.2.2
    exact ⟨U, hU, by rw [← ptCuspC_res_comap N (ω V), hω V, hVU]⟩
  have hfix : ∀ V, ∃ n ∈ N, towerPlaceComap₂ ph Q hQ (ω V) = ptCuspA_act n (ω V) := by
    intro V
    apply ptCuspB_fiber hG N hNo
    ext x
    have hy : ph (x : twT k L A l S) ∈ IntermediateField.fixedField N := (hst x).1 x.2
    have := V.2.1 x ⟨_, hy⟩ rfl
    rw [← hω V] at this
    exact this
  choose β hβo hβs using hpart
  have hmem : ∀ V, towerPlaceRestrictLayer hA' M (β (ω V) (hωo V)) ∈
      {V | V ∈ towerLayerFixedPlaces M ps ∧ ptOverS M V} := by
    intro V
    obtain ⟨n, hn, hpn⟩ := hfix V
    have R1 := L2 (ω V) (β (ω V) (hωo V)) (hωo V) (hβo _ (hωo V)) (hβs _ (hωo V))
    have R2 := L1 n (ω V) (β (ω V) (hωo V)) (hωo V) (hβo _ (hωo V)) (hβs _ (hωo V))
    rw [hpn] at R1
    have E : towerPlaceComap₂ ps Q hQ' (β (ω V) (hωo V)) = ptCuspA_act (al n) (β (ω V) (hωo V)) :=
      hU' _ _ ((hOv' _).1 (hβo _ _)) ((ptCuspA_overS_act _ _).2 (hβo _ _)) (R1.symm.trans R2).le
    refine ⟨?_, ?_⟩
    · intro x y hxy
      show (x : twT k' L' A' l S') ∈ (β (ω V) (hωo V)).1 ↔ (y : twT k' L' A' l S') ∈ (β (ω V) (hωo V)).1
      rw [← hxy]
      have hr := SetLike.ext_iff.1 (ptCuspA_res_act M (al n) ((hNM n).1 hn) (β (ω V) (hωo V))) x
      have h5 : ps (x : twT k' L' A' l S') ∈ (β (ω V) (hωo V)).1 ↔
          (x : twT k' L' A' l S') ∈ (towerPlaceComap₂ ps Q hQ' (β (ω V) (hωo V))).1 := Iff.rfl
      rw [h5, E]
      exact hr.symm
    · obtain ⟨U, hU, h⟩ := hβo (ω V) (hωo V)
      exact ⟨U, hU, by rw [← h]; exact ptCuspC_res_comap M _⟩
  let f : {V | V ∈ towerLayerFixedPlaces N ph ∧ ptOverS N V} → {V | V ∈ towerLayerFixedPlaces M ps ∧ ptOverS M V} :=
    fun V => ⟨towerPlaceRestrictLayer hA' M (β (ω V) (hωo V)), hmem V⟩
  have hinj : Function.Injective f := by
    intro V₁ V₂ h
    have h' : ptCuspA_res M (β (ω V₁) (hωo V₁)) = ptCuspA_res M (β (ω V₂) (hωo V₂)) :=
      congrArg (fun V => V.1.1) h
    obtain ⟨m, hm, hm'⟩ := ptCuspB_fiber hG' M hMo _ _ h'
    have hal : al (al.symm m) = m := al.apply_symm_apply m
    have hn : al.symm m ∈ N := (hNM _).2 (by rw [hal]; exact hm)
    have e1 := L1 (al.symm m) (ω V₁) (β (ω V₁) (hωo V₁)) (hωo V₁) (hβo _ (hωo V₁)) (hβs _ (hωo V₁))
    rw [hal, ← hm'] at e1
    have := L3 _ _ _ ((ptCuspA_overS_act _ _).2 (hωo V₁)) (hωo V₂) e1 (hβs _ (hωo V₂))
    apply Subtype.ext
    apply Subtype.ext
    rw [← hω V₁, ← hω V₂, ← this, ptCuspA_res_act N _ hn]
  haveI := hfin'.to_subtype
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hinj

end G
end PadicSections

end
