import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.FinitelyManyCocycleValues

namespace PadicSections
namespace B

theorem covers_relative_cocycle {F Γ : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (I : Set Γ) (α α' : Γ →* MulAut F) (c₀ : Γ → F) (hreb : IsConjugatedByCocycle α α' c₀) (d : Γ → F)
    (hd : IsCocycle α d) (hc₀ : IsCocycle α c₀)
    (G : Subgroup Γ) (hGo : IsOpen (G : Set Γ)) (hIG : I ⊆ G)
    (hI : ∀ σ ∈ I, α σ = 1 ∧ d σ = 1 ∧ c₀ σ = 1)
    (hopen : ∀ U : Subgroup F, U.Normal → IsOpen (U : Set F) →
      IsOpen {γ : Γ | ∀ f, f⁻¹ * α γ f ∈ U} ∧ IsOpen {γ : Γ | d γ ∈ U} ∧
        IsOpen {γ : Γ | c₀ γ ∈ U})
    (N : ℕ) (hN : 0 < N) (W0 : Subgroup Γ)
    (hW0 : ∀ W : Subgroup Γ, IsOpen (W : Set Γ) → W.index ≤ G.index * N → I ⊆ W → W0 ≤ W)
    (hrep : ∀ g : G, ∃ g' : G, Contact (α'.comp G.subtype) (fun γ : G => rel d c₀ γ) g' ∧
      ((g'⁻¹ * g : G) : Γ) ∈ W0) :
    ∀ U : Subgroup F, U.Normal → IsOpen (U : Set F) →
      Covers (α'.comp G.subtype) (fun γ : G => rel d c₀ γ) N U := by
  intro U hUn hUo H hcomm hpow hsmall g
  obtain ⟨h1, h2, h3⟩ := hopen U hUn hUo
  have hsm : ∀ γ : G, (∀ f, f⁻¹ * α γ f ∈ U) → d γ ∈ U → c₀ γ ∈ U → γ ∈ H := by
    intro γ ha hdγ hcγ
    apply hsmall
    refine ⟨?_, fun f => ?_⟩
    · show d γ * (c₀ γ)⁻¹ ∈ U
      exact U.mul_mem hdγ (U.inv_mem hcγ)
    · show f⁻¹ * α' (γ : Γ) f ∈ U
      rw [hreb]
      have e : f⁻¹ * (c₀ γ * α γ f * (c₀ γ)⁻¹) =
          (f⁻¹ * α γ f) * ((α γ f)⁻¹ * c₀ γ * (α γ f)⁻¹⁻¹) * (c₀ γ)⁻¹ := by group
      rw [e]
      exact U.mul_mem (U.mul_mem (ha f) (hUn.conj_mem _ hcγ _)) (U.inv_mem hcγ)
  have hOpen : IsOpen ((H.map G.subtype : Subgroup Γ) : Set Γ) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    have hO : IsOpen ({γ : Γ | ∀ f, f⁻¹ * α γ f ∈ U} ∩ {γ : Γ | d γ ∈ U} ∩
        {γ : Γ | c₀ γ ∈ U} ∩ (G : Set Γ)) := ((h1.inter h2).inter h3).inter hGo
    refine Filter.mem_of_superset (hO.mem_nhds ?_) ?_
    · refine ⟨⟨⟨fun f => by simp, ?_⟩, ?_⟩, G.one_mem⟩
      · show d 1 ∈ U
        rw [cocycle_apply_one α d hd]; exact U.one_mem
      · show c₀ 1 ∈ U
        rw [cocycle_apply_one α c₀ hc₀]; exact U.one_mem
    · rintro γ ⟨⟨⟨ha, hb⟩, hc⟩, hG⟩
      exact ⟨⟨γ, hG⟩, hsm ⟨γ, hG⟩ ha hb hc, rfl⟩
  have hHt : (H.map G.subtype).index ≠ 0 := by
    have : Finite (Γ ⧸ H.map G.subtype) := Subgroup.quotient_finite_of_isOpen _ hOpen
    exact Subgroup.index_ne_zero_of_finite
  have hHfin : H.index ≠ 0 := by
    intro h0; apply hHt; rw [Subgroup.index_map_subtype, h0, zero_mul]
  have hW0H : ∀ x : G, (x : Γ) ∈ W0 → x ∈ H := by
    intro x hx
    by_contra hxH
    obtain ⟨H₁, hHH₁, hxH₁, hidx⟩ := exists_le_not_mem_index_le H hcomm N hN hpow hHfin x hxH
    have hW : W0 ≤ H₁.map G.subtype := by
      apply hW0
      · exact Subgroup.isOpen_mono (Subgroup.map_mono hHH₁) hOpen
      · rw [Subgroup.index_map_subtype, mul_comm]; exact Nat.mul_le_mul_left _ hidx
      · intro σ hσ
        have hσG := hIG hσ
        obtain ⟨ha, hdσ, hcσ⟩ := hI σ hσ
        refine ⟨⟨σ, hσG⟩, hHH₁ (hsm ⟨σ, hσG⟩ (fun f => by simp [ha]) ?_ ?_), rfl⟩
        · show d σ ∈ U
          rw [hdσ]; exact U.one_mem
        · show c₀ σ ∈ U
          rw [hcσ]; exact U.one_mem
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (hW hx)
    have hyx' : y = x := Subtype.ext hyx
    exact hxH₁ (hyx' ▸ hy)
  obtain ⟨g', hg', hW⟩ := hrep g
  exact ⟨g', hg', hW0H _ hW⟩

end B
end PadicSections
