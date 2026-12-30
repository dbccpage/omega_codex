import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.FiniteLevels

namespace PadicSections
namespace G
namespace FiniteLevelDescentProof

variable {G' Q : Type} [Group G'] [Group Q]

theorem exN {Nm V : Subgroup G'} [V.Normal] (hs : Nm ⊔ V = ⊤) (g : G') :
    ∃ n : Nm, (n : G')⁻¹ * g ∈ V := by
  have hg : g ∈ ((Nm ⊔ V : Subgroup G') : Set G') := by rw [hs]; exact Subgroup.mem_top g
  rw [Subgroup.mul_normal] at hg
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.1 hg
  refine ⟨⟨a, ha⟩, ?_⟩
  have e : a⁻¹ * g = b := by rw [← hab]; group
  simpa [e] using hb

noncomputable def fn {Nm V : Subgroup G'} [V.Normal] (om : Nm →* Q) (hs : Nm ⊔ V = ⊤) (g : G') : Q :=
  om (Classical.choose (exN hs g))

theorem fn_spec {Nm V : Subgroup G'} [V.Normal] (om : Nm →* Q)
    (h1 : ∀ t : Nm, (t : G') ∈ V → om t = 1) (hs : Nm ⊔ V = ⊤) (g : G') (n : Nm)
    (hn : (n : G')⁻¹ * g ∈ V) : fn om hs g = om n := by
  unfold fn
  set m := Classical.choose (exN hs g) with hmdef
  have hm : (m : G')⁻¹ * g ∈ V := Classical.choose_spec (exN hs g)
  have hv : ((m⁻¹ * n : Nm) : G') ∈ V := by
    have e : ((m⁻¹ * n : Nm) : G') = ((m : G')⁻¹ * g) * ((n : G')⁻¹ * g)⁻¹ := by
      push_cast; group
    rw [e]; exact V.mul_mem hm (V.inv_mem hn)
  have := h1 _ hv
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact this

noncomputable def ext {Nm V : Subgroup G'} [V.Normal] (om : Nm →* Q)
    (h1 : ∀ t : Nm, (t : G') ∈ V → om t = 1) (hs : Nm ⊔ V = ⊤) : G' →* Q where
  toFun := fn om hs
  map_one' := by
    rw [fn_spec om h1 hs 1 1 (by simp)]; exact map_one om
  map_mul' g₁ g₂ := by
    obtain ⟨m₁, h₁⟩ := exN hs g₁
    obtain ⟨m₂, h₂⟩ := exN hs g₂
    have hv : ((m₁ * m₂ : Nm) : G')⁻¹ * (g₁ * g₂) ∈ V := by
      have e : ((m₁ * m₂ : Nm) : G')⁻¹ * (g₁ * g₂) =
          ((m₂ : G')⁻¹ * ((m₁ : G')⁻¹ * g₁) * (m₂ : G')⁻¹⁻¹) * ((m₂ : G')⁻¹ * g₂) := by
        push_cast; group
      rw [e]
      exact V.mul_mem (‹V.Normal›.conj_mem _ h₁ _) h₂
    rw [fn_spec om h1 hs _ _ hv, fn_spec om h1 hs _ _ h₁, fn_spec om h1 hs _ _ h₂, map_mul]

end FiniteLevelDescentProof

open FiniteLevelDescentProof in
theorem finiteLevelDescent_holds : FiniteLevelDescent := by
  intro G' G _ _ _ _ D h01 hOm
  obtain ⟨U, hU, h⟩ := hOm
  refine ⟨U, hU, ?_⟩
  intro N₁ _ hN₁
  obtain ⟨Nm, V, om, hV, hs, h1, hd, hcls, hUN⟩ := h N₁ hN₁
  have := hV.2
  refine ⟨ext om h1 hs, ?_, ?_⟩
  · intro g
    obtain ⟨n, hn⟩ := exN hs g
    have hth : ext om h1 hs g = om n := fn_spec om h1 hs g n hn
    rw [hth]
    obtain ⟨x, hx, hxz⟩ := hd n
    obtain ⟨x'', hx''⟩ := h01.onto g
    obtain ⟨c, hc⟩ := hcls n g x x'' hn hx hx''
    obtain ⟨c₀, rfl⟩ := QuotientGroup.mk_surjective c
    have hm : (QuotientGroup.mk x'' : G ⧸ N₁) ∈
        (Subgroup.zpowers (QuotientGroup.mk x : G ⧸ N₁)).map
          (MulAut.conj (QuotientGroup.mk c₀ : G ⧸ N₁)).toMonoidHom := by
      rw [← hc]; exact Subgroup.mem_zpowers _
    obtain ⟨z, hz, hze⟩ := Subgroup.mem_map.1 hm
    refine ⟨c₀⁻¹ * x'' * c₀⁻¹⁻¹, h01.conj _ _ _ hx'', ?_⟩
    have hze' : (QuotientGroup.mk c₀ : G ⧸ N₁) * z * (QuotientGroup.mk c₀ : G ⧸ N₁)⁻¹ =
        QuotientGroup.mk x'' := by simpa using hze
    have e : (QuotientGroup.mk (c₀⁻¹ * x'' * c₀⁻¹⁻¹) : G ⧸ N₁) = z := by
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_inv, ← hze']
      group
    rw [e]
    exact (Subgroup.zpowers_le.2 hxz) hz
  · intro N hN hle g hg
    obtain ⟨n, hn⟩ := exN hs g
    obtain ⟨hVU, hom⟩ := hUN N hN hle
    have hnU : (n : G') ∈ U N := by
      have e : (n : G') = g * ((n : G')⁻¹ * g)⁻¹ := by group
      rw [e]; exact (U N).mul_mem hg ((U N).inv_mem (hVU hn))
    obtain ⟨y, hy, he⟩ := hom n hnU
    exact ⟨y, hy, by rw [(show ext om h1 hs g = om n from fn_spec om h1 hs g n hn), he]⟩

end G
end PadicSections
