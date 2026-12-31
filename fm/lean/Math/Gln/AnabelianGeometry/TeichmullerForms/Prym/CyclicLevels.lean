import Gln.AnabelianGeometry.TeichmullerForms.Prym.Characters
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Generic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Moduli

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}}

theorem deck_mk_surjective (N : OpenNormalSubgroup P) : Function.Surjective (Deck.mk N) :=
  QuotientGroup.mk'_surjective _

theorem deck_mk_eq_one {N : OpenNormalSubgroup P} {γ : P} : Deck.mk N γ = 1 ↔ γ ∈ N :=
  QuotientGroup.eq_one_iff γ

theorem deck_mk_mem_map {N Λ : OpenNormalSubgroup P} (h : N ≤ Λ) {γ : P} :
    Deck.mk N γ ∈ Λ.toSubgroup.map (Deck.mk N) ↔ γ ∈ Λ := by
  rw [← Subgroup.mem_comap, Subgroup.comap_map_eq_self fun δ hδ => h (deck_mk_eq_one.1 hδ)]
  rfl

theorem exists_sq_notMem (hg : 1 ≤ g) (hP : IsProSurfaceGroup p g P) :
    ∃ (Λ : OpenNormalSubgroup P) (γ : P), γ ^ 2 ∉ Λ := by
  obtain ⟨f, hf, hs⟩ := hP.exists_homology 2
  obtain ⟨γ, hγ⟩ := hs (.ofAdd 1)
  refine ⟨⟨⟨f.ker, hf.isOpen_fiber 1⟩, f.normal_ker⟩, γ, fun h => ?_⟩
  have h : f (γ ^ 2) = 1 := h
  rw [map_pow, hγ] at h
  have h₂ : ((2 : ℕ) : ZMod (p ^ 2)) = 0 := by
    simpa using congrFun (congrArg Multiplicative.toAdd h) ⟨0, by omega⟩
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h₂)
  nlinarith [(Fact.out : p.Prime).two_le]

omit [Fact p.Prime] in
theorem exists_characteristic_le_ker (hP : IsProSurfaceGroup p g P) {H : OpenNormalSubgroup P}
    (hH : ∀ α : P ≃ₜ* P, ∀ γ ∈ H, α γ ∈ H) {M : ℕ} {χ : H.toSubgroup →* Multiplicative (ZMod M)}
    (hχ : IsLocallyConstant χ) : ∃ N : OpenNormalSubgroup P, (∀ α : P ≃ₜ* P, ∀ γ ∈ N, α γ ∈ N) ∧
      (∀ γ ∈ H, γ ^ M ∈ N) ∧ N.toSubgroup ≤ χ.ker.map H.toSubgroup.subtype := by
  have ho : IsOpen (χ.ker.map H.toSubgroup.subtype : Set P) :=
    H.isOpen.isOpenMap_subtype_val _ (hχ.isOpen_fiber 1)
  obtain ⟨N₁, h₁⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho (one_mem _)
  obtain ⟨N₂, h₂, hc⟩ := hP.exists_characteristic_le N₁
  let S : Subgroup P := .closure ((N₂ : Set P) ∪ (· ^ M) '' H)
  have key (α : P →* P) (h : ∀ γ ∈ H, α γ ∈ H) (h' : ∀ γ ∈ N₂, α γ ∈ N₂) : S ≤ S.comap α := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ (hγ | ⟨γ, hγ, rfl⟩)
    exacts [Subgroup.subset_closure (.inl (h' _ hγ)),
      Subgroup.subset_closure (.inr ⟨_, h γ hγ, (map_pow ..).symm⟩)]
  have hS : S.Normal := ⟨fun γ hγ δ => key (MulAut.conj δ).toMonoidHom
    (fun γ h => H.isNormal'.conj_mem γ h δ) (fun γ h => N₂.isNormal'.conj_mem γ h δ) hγ⟩
  refine ⟨⟨⟨S, Subgroup.isOpen_mono (H₁ := N₂.toSubgroup) (fun _ h => Subgroup.subset_closure (.inl h))
    N₂.isOpen⟩, hS⟩, fun α γ hγ => key α.toMulEquiv.toMonoidHom (hH α) (hc α) hγ,
    fun γ hγ => Subgroup.subset_closure (.inr ⟨γ, hγ, rfl⟩), (Subgroup.closure_le _).2 ?_⟩
  rintro _ (hγ | ⟨γ, hγ, rfl⟩)
  · exact h₁ (h₂ hγ)
  · refine ⟨⟨γ, hγ⟩ ^ M, ?_, rfl⟩
    change χ _ = 1
    rw [map_pow]
    exact Multiplicative.toAdd.injective (by simp)

theorem exists_cyclic_level (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) (Λ : OpenNormalSubgroup P) (r : ℕ) :
    ∃ N ≤ Λ, (∀ α : P ≃ₜ* P, ∀ γ ∈ N, α γ ∈ N) ∧ ∃ H ≤ Λ.toSubgroup.map (Deck.mk N),
      (∀ γ ∈ H, γ ^ p ^ r = 1) ∧
        ∃ χ : H →* Multiplicative (ZMod (p ^ r)), IsRamifiedOutside (Λ.toSubgroup.map (Deck.mk N)) χ := by
  obtain ⟨H, hHΛ, hH, h⟩ := exists_isRamifiedOutside hg hP Λ
  obtain ⟨χ, hχ, hr⟩ := h r
  obtain ⟨N, hN, hpow, hker⟩ := exists_characteristic_le_ker hP hH hχ
  have hNH : N ≤ H := fun _ h => Subgroup.map_subtype_le _ (hker h)
  let π := (Deck.mk N).subgroupMap H.toSubgroup
  have hπ : Function.Surjective π := MonoidHom.subgroupMap_surjective _ _
  have hk : π.ker ≤ χ.ker := fun γ hγ => by
    obtain ⟨δ, hδ, e⟩ := hker (deck_mk_eq_one.1 (congrArg Subtype.val (MonoidHom.mem_ker.1 hγ)))
    exact (Subtype.ext e : δ = γ) ▸ hδ
  refine ⟨N, hNH.trans hHΛ, hN, H.toSubgroup.map (Deck.mk N), Subgroup.map_mono hHΛ, ?_,
    π.liftOfSurjective hπ ⟨χ, hk⟩, fun γ hγ z => ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    rw [← map_pow]
    exact deck_mk_eq_one.2 (hpow γ hγ)
  · obtain ⟨γ, rfl⟩ := deck_mk_surjective N γ
    obtain ⟨k, h, rfl⟩ := hr γ (fun h => hγ ⟨γ, h, rfl⟩) z
    exact ⟨k, ⟨_, h, map_pow ..⟩, π.liftOfRightInverse_comp_apply _ _ ⟨χ, hk⟩ ⟨_, h⟩⟩

end MainClauses.AnabelianReciprocity.Forms.Prym
