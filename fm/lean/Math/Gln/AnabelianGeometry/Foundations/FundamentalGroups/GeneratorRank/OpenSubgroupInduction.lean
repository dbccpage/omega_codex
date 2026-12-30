import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.FinitePGroupStep

namespace PadicSections
namespace G

theorem exists_normal_relIndex_eq_of_isOpen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {l : ℕ} (hl : l.Prime)
    (hP : ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ a : ℕ, N.index = l ^ a)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) (hne : H ≠ ⊤) :
    ∃ R : Subgroup G, H ≤ R ∧ H.relIndex R = l ∧ (H.subgroupOf R).Normal := by
  have hfi : H.FiniteIndex := by
    have := H.quotient_finite_of_isOpen hH
    exact Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨N, hNn, hNo, hNH⟩ : ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ N ≤ H :=
    ⟨H.normalCore, inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (H.normalCore_isClosed (Subgroup.isClosed_of_isOpen H hH)), H.normalCore_le⟩
  obtain ⟨a, ha⟩ := hP N hNn hNo
  have hfin : Finite (G ⧸ N) := N.quotient_finite_of_isOpen hNo
  have hQ : IsPGroup l (G ⧸ N) := by
    apply IsPGroup.of_card (n := a)
    rw [← ha, Subgroup.index]
  set f := QuotientGroup.mk' N
  have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective N
  have hker : f.ker ≤ H := by rw [QuotientGroup.ker_mk']; exact hNH
  set K := H.map f
  have hKH : K.comap f = H := Subgroup.comap_map_eq_self hker
  have hK : K ≠ ⊤ := by
    intro h; apply hne; rw [← hKH, h, Subgroup.comap_top]
  obtain ⟨K', hle, hidx, hnor⟩ := pGroup_exists_normal_relIndex_prime hl hQ K hK
  refine ⟨K'.comap f, ?_, ?_, ?_⟩
  · rw [← hKH]; exact Subgroup.comap_mono hle
  · rw [← hKH, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective hsurj]
    exact hidx
  · have hle' : H ≤ K'.comap f := by rw [← hKH]; exact Subgroup.comap_mono hle
    rw [Subgroup.normal_subgroupOf_iff hle']
    intro h k hh hk
    rw [← hKH] at hh ⊢
    rw [Subgroup.mem_comap] at hh hk ⊢
    rw [map_mul, map_mul, map_inv]
    exact (Subgroup.normal_subgroupOf_iff hle).1 hnor _ _ hh hk

theorem open_subgroup_induction_relIndex_prime {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {l : ℕ} (hl : l.Prime)
    (hP : ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ a : ℕ, N.index = l ^ a)
    (P : Subgroup G → Prop) (h0 : P ⊤)
    (hs : ∀ R H : Subgroup G, IsOpen (R : Set G) → IsOpen (H : Set G) → H ≤ R →
      (H.subgroupOf R).Normal → H.relIndex R = l → P R → P H) :
    ∀ H : Subgroup G, IsOpen (H : Set G) → P H := by
  intro H hH
  have hfi : ∀ K : Subgroup G, IsOpen (K : Set G) → K.index ≠ 0 := fun K hK => by
    have := K.quotient_finite_of_isOpen hK
    exact (Subgroup.finiteIndex_of_finite_quotient (H := K)).index_ne_zero
  induction h : H.index using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_cases hne : H = ⊤
    · rw [hne]; exact h0
    obtain ⟨R, hle, hidx, hnor⟩ := exists_normal_relIndex_eq_of_isOpen hl hP H hH hne
    have hRo : IsOpen (R : Set G) := Subgroup.isOpen_mono hle hH
    have hmul := Subgroup.relIndex_mul_index hle
    rw [hidx] at hmul
    have hRlt : R.index < n := by
      rw [← h, ← hmul]
      have h0 := hfi R hRo
      exact lt_mul_left (Nat.pos_of_ne_zero h0) hl.one_lt
    exact hs R H hRo hH hle hnor hidx (ih _ hRlt R hRo rfl)

end G
end PadicSections
