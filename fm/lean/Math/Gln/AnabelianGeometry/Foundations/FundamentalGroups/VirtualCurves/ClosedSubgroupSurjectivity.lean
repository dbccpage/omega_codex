import Mathlib

noncomputable section

namespace PadicSections
namespace G

def monoidHomIterate {G : Type*} [Group G] (ψ : G →* G) : ℕ → G →* G
  | 0 => MonoidHom.id G
  | k + 1 => ψ.comp (monoidHomIterate ψ k)

theorem monoidHomIterate_add {G : Type*} [Group G] (ψ : G →* G) (a b : ℕ) (x : G) :
    monoidHomIterate ψ (a + b) x = monoidHomIterate ψ a (monoidHomIterate ψ b x) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    show ψ (monoidHomIterate ψ (a + b) x) = ψ (monoidHomIterate ψ a (monoidHomIterate ψ b x))
    rw [ih]

theorem monoidHomIterate_cont {G : Type*} [Group G] [TopologicalSpace G] (ψ : G →* G)
    (hψ : Continuous ψ) (k : ℕ) : Continuous (monoidHomIterate ψ k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih => exact hψ.comp ih

theorem monoidHomIterate_surj {G : Type*} [Group G] (ψ : G →* G)
    (hs : Function.Surjective ψ) (k : ℕ) : Function.Surjective (monoidHomIterate ψ k) := by
  induction k with
  | zero => exact Function.surjective_id
  | succ k ih => exact hs.comp ih

theorem monoidHomIterate_mem {G : Type*} [Group G] (ψ : G →* G) (K : Subgroup G)
    (hK : ∀ x ∈ K, ψ x ∈ K) (k : ℕ) : ∀ x ∈ K, monoidHomIterate ψ k x ∈ K := by
  induction k with
  | zero => exact fun x hx => hx
  | succ k ih => exact fun x hx => hK _ (ih x hx)

theorem exists_inv_mul_map_mem_of_finite_quotient {G : Type*} [Group G] (U : Subgroup G) [U.Normal] [Finite (G ⧸ U)]
    (φ : G →* G) (hU : ∀ x, φ x ∈ U ↔ x ∈ U) (K : Subgroup G) (hK : ∀ x ∈ K, φ x ∈ K) :
    ∀ x ∈ K, ∃ y ∈ K, x⁻¹ * φ y ∈ U := by
  intro x hx
  let φb : G ⧸ U →* G ⧸ U := QuotientGroup.map U U φ (fun y hy => (hU y).2 hy)
  have hφb : ∀ y : G, φb (y : G ⧸ U) = ((φ y : G) : G ⧸ U) := fun y => rfl
  have hinj : Function.Injective φb := by
    rw [injective_iff_map_eq_one]
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H y =>
      rw [hφb, QuotientGroup.eq_one_iff] at hq
      rw [QuotientGroup.eq_one_iff]
      exact (hU y).1 hq
  let Kb : Subgroup (G ⧸ U) := K.map (QuotientGroup.mk' U)
  have hle : Kb.map φb ≤ Kb := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨φ y, hK y hy, (hφb y).symm⟩
  have heq : Kb.map φb = Kb :=
    Subgroup.eq_of_le_of_card_ge hle (le_of_eq (Subgroup.card_map_of_injective hinj).symm)
  have hmem : (x : G ⧸ U) ∈ Kb.map φb := by rw [heq]; exact ⟨x, hx, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := hmem
  refine ⟨y, hy, ?_⟩
  have h2 : ((φ y : G) : G ⧸ U) = (x : G ⧸ U) := by rw [← hφb]; exact hyx
  exact QuotientGroup.eq.mp h2.symm

theorem exists_iterate_preserving_open_normal {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (hfg : ∃ s : Finset G, (Subgroup.closure (s : Set G)).topologicalClosure = ⊤)
    (ψ : G →* G) (hψ : Continuous ψ) (hs : Function.Surjective ψ) (U : Subgroup G) [U.Normal]
    (hU : IsOpen (U : Set G)) :
    ∃ p, 1 ≤ p ∧ ∀ x, monoidHomIterate ψ p x ∈ U ↔ x ∈ U := by
  obtain ⟨s, hsg⟩ := hfg
  have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  let F : ℕ → (s → G ⧸ U) := fun k t => ((monoidHomIterate ψ k (t : G) : G) : G ⧸ U)
  obtain ⟨i, j, hij, hF⟩ := Finite.exists_ne_map_eq_of_infinite F
  have key : ∀ i j, F i = F j → ∀ x,
      (monoidHomIterate ψ i x ∈ U ↔ monoidHomIterate ψ j x ∈ U) := by
    intro i j hF x
    let H : Subgroup G := MonoidHom.eqLocus ((QuotientGroup.mk' U).comp (monoidHomIterate ψ i))
      ((QuotientGroup.mk' U).comp (monoidHomIterate ψ j))
    have hmH : ∀ y, y ∈ H ↔ ((monoidHomIterate ψ i y : G) : G ⧸ U) =
        ((monoidHomIterate ψ j y : G) : G ⧸ U) := fun y => Iff.rfl
    have hStabilizerSet : (H : Set G) =
        (fun y => (monoidHomIterate ψ i y)⁻¹ * monoidHomIterate ψ j y) ⁻¹' (U : Set G) := by
      ext y
      rw [SetLike.mem_coe, hmH, Set.mem_preimage, SetLike.mem_coe]
      exact QuotientGroup.eq
    have hHo : IsOpen (H : Set G) := by
      rw [hStabilizerSet]
      exact hU.preimage (((monoidHomIterate_cont ψ hψ i).inv).mul (monoidHomIterate_cont ψ hψ j))
    have hHc : IsClosed (H : Set G) := Subgroup.isClosed_of_isOpen H hHo
    have hsH : Subgroup.closure (s : Set G) ≤ H := by
      rw [Subgroup.closure_le]
      intro t ht
      have h3 := congrFun hF ⟨t, ht⟩
      rw [SetLike.mem_coe, hmH]
      exact h3
    have htop : (⊤ : Subgroup G) ≤ H := by
      rw [← hsg]; exact Subgroup.topologicalClosure_minimal _ hsH hHc
    have hx : x ∈ H := htop trivial
    rw [hmH] at hx
    rw [← QuotientGroup.eq_one_iff (monoidHomIterate ψ i x),
      ← QuotientGroup.eq_one_iff (monoidHomIterate ψ j x), hx]
  have main : ∀ i j, i < j → F i = F j → ∃ p, 1 ≤ p ∧ ∀ x, monoidHomIterate ψ p x ∈ U ↔ x ∈ U := by
    intro i j hlt hF
    refine ⟨j - i, by omega, fun x => ?_⟩
    obtain ⟨z, rfl⟩ := monoidHomIterate_surj ψ hs i x
    rw [← monoidHomIterate_add, show j - i + i = j by omega]
    exact (key i j hF z).symm
  rcases lt_or_gt_of_ne hij with h | h
  · exact main i j h hF
  · exact main j i h hF.symm

theorem mem_closed_of_forall_openNormalSubgroup {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (C : Set G) (hC : IsClosed C) (x : G)
    (h : ∀ U : OpenNormalSubgroup G, ∃ c ∈ C, x⁻¹ * c ∈ U.toSubgroup) : x ∈ C := by
  by_contra hx
  have hW : IsOpen ((fun y => x * y) ⁻¹' Cᶜ) :=
    hC.isOpen_compl.preimage (continuous_const.mul continuous_id)
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW (by simpa using hx)
  obtain ⟨c, hc, hcu⟩ := h H
  have h4 : x⁻¹ * c ∈ (fun y => x * y) ⁻¹' Cᶜ := hH hcu
  simp only [Set.mem_preimage, Set.mem_compl_iff, mul_inv_cancel_left] at h4
  exact h4 hc

theorem surjOn_closed_subgroup_of_mapsTo {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (hfg : ∃ s : Finset G, (Subgroup.closure (s : Set G)).topologicalClosure = ⊤)
    (ψ : G →* G) (hψ : Continuous ψ) (hs : Function.Surjective ψ) (K : Subgroup G)
    (hKc : IsClosed (K : Set G)) (hK : ∀ x ∈ K, ψ x ∈ K) : ∀ x ∈ K, ∃ y ∈ K, ψ y = x := by
  intro x hx
  have hcl : IsClosed (ψ '' (K : Set G)) := (hKc.isCompact.image hψ).isClosed
  have hxi : x ∈ ψ '' (K : Set G) := by
    apply mem_closed_of_forall_openNormalSubgroup _ hcl x
    intro U
    have : U.toSubgroup.Normal := U.isNormal'
    obtain ⟨p, hp, hpU⟩ := exists_iterate_preserving_open_normal hfg ψ hψ hs U.toSubgroup U.isOpen'
    have : Finite (G ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen'
    obtain ⟨y, hy, hyu⟩ := exists_inv_mul_map_mem_of_finite_quotient U.toSubgroup (monoidHomIterate ψ p) hpU K
      (monoidHomIterate_mem ψ K hK p) x hx
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    exact ⟨monoidHomIterate ψ (q + 1) y,
      ⟨monoidHomIterate ψ q y, monoidHomIterate_mem ψ K hK q y hy, rfl⟩, hyu⟩
  obtain ⟨y, hy, rfl⟩ := hxi
  exact ⟨y, hy, rfl⟩

end G
end PadicSections

end
