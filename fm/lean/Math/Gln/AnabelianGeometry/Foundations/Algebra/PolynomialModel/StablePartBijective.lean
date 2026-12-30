import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open TruncatedWittModel

section
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem coe_restrict_pow_apply₂ (T : Module.End R M) (L : Submodule R M) (hT : ∀ x ∈ L, T x ∈ L)
    (m : ℕ) (y : L) : (((T.restrict hT) ^ m) y : M) = (T ^ m) (y : M) := by
  induction m generalizing y with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]; rfl

theorem pow_apply_mem_of_mapsTo (T : Module.End R M) (L : Submodule R M) (hT : ∀ x ∈ L, T x ∈ L)
    (m : ℕ) : ∀ x ∈ L, (T ^ m) x ∈ L := by
  intro x hx
  have := coe_restrict_pow_apply₂ T L hT m ⟨x, hx⟩
  rw [← this]; exact Submodule.coe_mem _

theorem mem_map_pow_iff_restrict (T : Module.End R M) (L : Submodule R M) (hT : ∀ x ∈ L, T x ∈ L)
    (m : ℕ) (x : M) : x ∈ L.map (T ^ m) ↔ ∃ y : L, (((T.restrict hT) ^ m) y : M) = x := by
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, coe_restrict_pow_apply₂ T L hT m _⟩
  · rintro ⟨y, rfl⟩; exact ⟨y, y.2, (coe_restrict_pow_apply₂ T L hT m y).symm⟩

theorem exists_stabOn_eq_map_pow (T : Module.End R M) (L : Submodule R M) [Finite L] (hT : ∀ x ∈ L, T x ∈ L) :
    ∃ n0, ∀ n ≥ n0, StabOn T L = L.map (T ^ n) := by
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp (T.restrict hT).eventually_iInf_range_pow_eq
  refine ⟨n0, fun n hn => ?_⟩
  ext x
  simp only [StabOn, Submodule.mem_iInf]
  constructor
  · intro h; exact h n
  · intro h m
    rw [mem_map_pow_iff_restrict T L hT] at h ⊢
    obtain ⟨y, rfl⟩ := h
    have hy : ((T.restrict hT) ^ n) y ∈ ⨅ m, LinearMap.range ((T.restrict hT) ^ m) := by
      rw [hn0 n hn]; exact LinearMap.mem_range_self _ _
    rw [Submodule.mem_iInf] at hy
    obtain ⟨z, hz⟩ := hy m
    exact ⟨z, by rw [hz]⟩

end

end Hzk
end G
end PadicSections

namespace PadicSections
namespace G
namespace Hzk

open TruncatedWittModel

section
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem stabOn_le₂ (T : Module.End R M) (L : Submodule R M) : StabOn T L ≤ L := by
  intro x hx
  have := (Submodule.mem_iInf _).mp hx 0
  simpa using this

theorem bijOn_stabOn (T : Module.End R M) (L : Submodule R M) [Finite L] (hT : ∀ x ∈ L, T x ∈ L) :
    Set.BijOn T (StabOn T L) (StabOn T L) := by
  obtain ⟨n1, hn1⟩ := exists_stabOn_eq_map_pow T L hT
  obtain ⟨n2, hn2⟩ := Filter.eventually_atTop.mp (T.restrict hT).eventually_isCompl_ker_pow_range_pow
  set n := max (max n1 n2) 1 with hn
  have hS : StabOn T L = L.map (T ^ n) := hn1 n (by omega)
  have hS1 : StabOn T L = L.map (T ^ (n + 1)) := hn1 (n + 1) (by omega)
  have hc := hn2 n (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [SetLike.mem_coe, hS1]
    rw [SetLike.mem_coe, hS] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨y, hy, ?_⟩
    rw [pow_succ', Module.End.mul_apply]
  · intro x hx y hy hxy
    rw [SetLike.mem_coe, hS, mem_map_pow_iff_restrict T L hT] at hx hy
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    set a := ((T.restrict hT) ^ n) x'
    set b := ((T.restrict hT) ^ n) y'
    have hab : T.restrict hT (a - b) = 0 := by
      apply Subtype.ext
      simp only [map_sub, Submodule.coe_sub, LinearMap.restrict_coe_apply, ZeroMemClass.coe_zero]
      rw [hxy, sub_self]
    have hk : a - b ∈ LinearMap.ker ((T.restrict hT) ^ n) := by
      rw [LinearMap.mem_ker]
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hm, pow_succ, Module.End.mul_apply, hab, map_zero]
    have hr : a - b ∈ LinearMap.range ((T.restrict hT) ^ n) :=
      ⟨x' - y', by simp [a, b]⟩
    have h0 : a - b = 0 := hc.disjoint.eq_bot ▸ (Submodule.mem_inf.mpr ⟨hk, hr⟩) |> fun h => by
      simpa using h
    have : a = b := sub_eq_zero.mp h0
    rw [this]
  · intro y hy
    have hy' := hy
    rw [SetLike.mem_coe, hS1] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    refine ⟨(T ^ n) z, ?_, ?_⟩
    · rw [SetLike.mem_coe, hS]; exact ⟨z, hz, rfl⟩
    · rw [pow_succ', Module.End.mul_apply]

end

end Hzk
end G
end PadicSections
