import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.ProcyclicSubgroups
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.TorsionFree
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Separation
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.StableSubgroups.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Part01
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.UnitOrder

namespace PadicSections
namespace G
namespace ProcyclicCharacterKernel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem cut (N : Subgroup G) (hN : IsOpen (N : Set G)) {n : ℕ} (hn : 0 < n)
    (ψ : N →* Multiplicative (ZMod n)) (hψ : IsOpen (ψ.ker : Set N)) (t : G) (ht : t ∈ N)
    (h1 : Multiplicative.toAdd (ψ ⟨t, ht⟩) = 1) (x : G)
    (hx : x ∈ (Subgroup.zpowers t).topologicalClosure) (hxN : x ∈ N)
    (hψx : ψ ⟨x, hxN⟩ = 1) : x ∈ (Subgroup.zpowers (t ^ n)).topologicalClosure := by
  set K : Subgroup G := (ψ.ker).map N.subtype
  have hmemK : ∀ y (hy : y ∈ N), y ∈ K ↔ ψ ⟨y, hy⟩ = 1 := by
    intro y hy
    constructor
    · rintro ⟨⟨y', hy'N⟩, hy', rfl⟩; exact hy'
    · intro h; exact ⟨⟨y, hy⟩, h, rfl⟩
  have hKo : IsOpen (K : Set G) := by
    have : (K : Set G) = Subtype.val '' (ψ.ker : Set N) := by
      ext y; simp [K, Subgroup.coe_map]
    rw [this]; exact hN.isOpenMap_subtype_val _ hψ
  have hKc : IsClosed (K : Set G) := Subgroup.isClosed_of_isOpen K hKo
  have hpow : ∀ k : ℕ, Multiplicative.toAdd (ψ ⟨t ^ k, N.pow_mem ht k⟩) = (k : ZMod n) := by
    intro k
    have : (⟨t ^ k, N.pow_mem ht k⟩ : N) = (⟨t, ht⟩ : N) ^ k := rfl
    rw [this, map_pow, toAdd_pow, h1, nsmul_eq_mul, mul_one]
  refine ClosedProcyclicSubgroups.inter K hKc t hn ((hmemK _ (N.pow_mem ht n)).2 ?_) (fun k hk0 hkn => ?_) x hx
    ((hmemK x hxN).2 hψx)
  · apply Multiplicative.toAdd.injective
    rw [hpow, ZMod.natCast_self, toAdd_one]
  · rw [hmemK _ (N.pow_mem ht k)]
    intro h
    have h2 := hpow k
    rw [h, toAdd_one] at h2
    have := (ZMod.natCast_eq_zero_iff k n).1 h2.symm
    exact absurd (Nat.le_of_dvd hk0 this) (by omega)

theorem inter_pow [CompactSpace G] [TotallyDisconnectedSpace G] {l : ℕ} (hl : l.Prime)
    (hP : CgProL l G) {d : ℕ} (hd : CgD l (⊤ : Subgroup G) d) (t x : G)
    (hx : ∀ c : ℕ, x ∈ (Subgroup.zpowers (t ^ (l ^ c))).topologicalClosure) : x = 1 := by
  by_contra hx1
  obtain ⟨W, hWo, -, hxW⟩ := cgSep_holds G x hx1 ⊤ isOpen_univ
  obtain ⟨N, hNn, hNo, hNW, -, -⟩ := cgStab_holds l G d hl hP hd (MulEquiv.refl G)
    continuous_id W hWo
  obtain ⟨a, ha⟩ := hP N hNn hNo
  have htN : t ^ (l ^ a) ∈ N := by rw [← ha]; exact Subgroup.pow_index_mem N t
  have hNc : IsClosed (N : Set G) := Subgroup.isClosed_of_isOpen N hNo
  have := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 htN) hNc (hx a)
  exact hxW (hNW this)

end ProcyclicCharacterKernel
end G
end PadicSections
