import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ValueComparison.Basic

noncomputable section

namespace PadicSections
namespace G
namespace InertiaPowersProPart

variable {K : Type} [Field K]

theorem inertPow {g : HE.GK K} {s : ValuationSubring (HE.Cl K)} (hg : HE.InertAt g s) :
    ∀ k : ℕ, HE.InertAt (g ^ k) s
  | 0 => ⟨fun a => by simp, fun a _ => by simp⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := inertPow hg k
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · rw [pow_succ', AlgEquiv.mul_apply, hg.1, h1]
    · rw [pow_succ', AlgEquiv.mul_apply]
      have hka : (g ^ k) a ∈ s := (h1 a).2 ha
      have e : g ((g ^ k) a) - a = (g ((g ^ k) a) - (g ^ k) a) + ((g ^ k) a - a) := by ring
      rw [e]
      exact Valuation.map_add_lt _ (hg.2 _ hka) (h2 a ha)

theorem proL_of_pow_prime_pow_fixes {l : ℕ} (τ : HE.GK K) (hτ : ∀ a : HE.Cl K, ∃ n : ℕ, (τ ^ (l ^ n)) a = a) :
    HE.IsProLElement l τ := by
  classical
  intro N hN
  obtain ⟨S, hS⟩ := GeometricInertiaUnitRoots.openFin N hN
  choose f hf using hτ
  refine ⟨∑ a ∈ S, f a, hS _ fun a ha => ?_⟩
  obtain ⟨k, hk⟩ : l ^ f a ∣ l ^ (∑ a ∈ S, f a) :=
    pow_dvd_pow l (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha)
  rw [hk]; exact closureAut_pow_mul_apply_eq_self τ (hf a) k

theorem exists_inertia_proL_part {l : ℕ} (hl : l.Prime) {g : HE.GK K} {s : ValuationSubring (HE.Cl K)}
    (hg : HE.InertAt g s) : ∃ τ : HE.GK K, HE.InertAt τ s ∧ HE.IsProLElement l τ ∧
      ∀ S : Finset (HE.Cl K), ∃ n0 : ℕ, ∀ n, n0 ≤ n → ∀ a ∈ S, τ a = (g ^ ProPartExponent hl n) a := by
  classical
  refine ⟨ProPartAut (E := K) (A := HE.Cl K) hl g, ⟨fun a => ?_, fun a ha => ?_⟩, ?_, fun S => ?_⟩
  · obtain ⟨h1, h2⟩ := leastAutPeriod_spec g a
    rw [proPartAut_apply hl g h1 h2 le_rfl]; exact (inertPow hg _).1 a
  · obtain ⟨h1, h2⟩ := leastAutPeriod_spec g a
    rw [proPartAut_apply hl g h1 h2 le_rfl]; exact (inertPow hg _).2 a ha
  · apply proL_of_pow_prime_pow_fixes; intro a
    obtain ⟨h1, h2⟩ := leastAutPeriod_spec g a
    refine ⟨LeastAutPeriod g a, ?_⟩
    rw [proPartAut_pow hl g h1 h2 le_rfl]
    obtain ⟨k, hk⟩ := dvd_proPartExponent_mul_pow hl h1 (le_refl (LeastAutPeriod g a))
    rw [hk, closureAut_pow_mul_apply_eq_self g h2 k]
  · refine ⟨∑ a ∈ S, LeastAutPeriod g a, fun n hn a ha => ?_⟩
    obtain ⟨h1, h2⟩ := leastAutPeriod_spec g a
    exact proPartAut_apply hl g h1 h2
      (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha) hn)

end InertiaPowersProPart
end G
end PadicSections
