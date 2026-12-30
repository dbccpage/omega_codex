import Mathlib
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.HeckeCharacters

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def singleIdele {ka K : Type} [Field ka] [Field K] [Algebra ka K] (v : B.HPlace ka K) (u : Kˣ) :
    Ide ka K :=
  ⟨fun w => if w = v then u else 1, (Set.finite_singleton v).subset fun w hw => by
    by_contra h
    simp only [Set.mem_singleton_iff] at h
    simp [h] at hw⟩

theorem singleIdele_apply {ka K : Type} [Field ka] [Field K] [Algebra ka K] (v : B.HPlace ka K)
    (u : Kˣ) : ((singleIdele v u : Ide ka K) : B.HPlace ka K → Kˣ) v = u := by
  simp [singleIdele]

theorem singleIdele_isLocU {ka K : Type} [Field ka] [Field K] [Algebra ka K] (v : B.HPlace ka K)
    (u : Kˣ) (hu : v.1.valuation (u : K) = 1) : IsLocU v (singleIdele v u) := by
  refine ⟨fun w hw => by simp [singleIdele, hw], ?_⟩
  rw [singleIdele_apply]
  exact hu

theorem geom_sum_mul_sub_one_nat (Q f : ℕ) (hQ : 1 ≤ Q) :
    (∑ i ∈ Finset.range f, Q ^ i) * (Q - 1) = Q ^ f - 1 := by
  have h := geom_sum_mul (Q : ℤ) f
  have h2 : 1 ≤ Q ^ f := Nat.one_le_pow _ _ (by omega)
  zify [hQ, h2]
  exact h

theorem exists_pow_geom_sum_eq_of_pow_eq_self {L : Type} [Field L] [Finite L] (Q f : ℕ) (hQ : 2 ≤ Q)
    (hL : Nat.card L = Q ^ f) (β : L) (hβ0 : β ≠ 0) (hβ : β ^ Q = β) :
    ∃ α : L, α ^ (∑ i ∈ Finset.range f, Q ^ i) = β := by
  set S := ∑ i ∈ Finset.range f, Q ^ i
  have : Fintype L := Fintype.ofFinite L
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hcardU : Nat.card Lˣ = Q ^ f - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hL]
  have hord : orderOf γ = Q ^ f - 1 := by
    rw [← hcardU, orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card]
  set u : Lˣ := Units.mk0 β hβ0
  obtain ⟨m, hm⟩ : ∃ m : ℕ, γ ^ m = u := by
    obtain ⟨k, hk⟩ := hγ u
    refine ⟨(k % (orderOf γ : ℤ)).toNat, ?_⟩
    have hpos : 0 < orderOf γ := orderOf_pos γ
    rw [← hk, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hpos.ne')),
      zpow_mod_orderOf]
  have hu1 : u ^ (Q - 1) = 1 := by
    apply Units.ext
    have : β ^ (Q - 1) * β = 1 * β := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hβ, one_mul]
    simpa [u] using mul_right_cancel₀ hβ0 this
  have hdvd : Q ^ f - 1 ∣ m * (Q - 1) := by
    rw [← hord, orderOf_dvd_iff_pow_eq_one, pow_mul, hm, hu1]
  rw [← geom_sum_mul_sub_one_nat Q f (by omega)] at hdvd
  have hS : S ∣ m := (Nat.mul_dvd_mul_iff_right (by omega : 0 < Q - 1)).1 hdvd
  obtain ⟨t, ht⟩ := hS
  refine ⟨((γ ^ t : Lˣ) : L), ?_⟩
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, ← ht, hm]
  rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections
