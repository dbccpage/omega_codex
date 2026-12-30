import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueNorm.FrobeniusPowerFixed

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace NormResidueCongruence₂

open ResidueFrobeniusPowers

variable {K : Type} [Field K]

def tau (H : Subgroup (HE.GK K)) (F : HE.GK K) (i : ℕ) : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →ₐ[K] HE.Cl K :=
  ((F ^ i : HE.GK K) : HE.Cl K →ₐ[K] HE.Cl K).comp (IsScalarTower.toAlgHom K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K))

theorem tau_apply (H : Subgroup (HE.GK K)) (F : HE.GK K) (i : ℕ) (z : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) :
    tau H F i z = (F ^ i) (z : HE.Cl K) := rfl

theorem prod_cong {p : ℕ} (H : Subgroup (HE.GK K)) (hO : IsOpen (H : Set (HE.GK K)))
    [FiniteDimensional K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)]
    (w0 : ValuationSubring (HE.Cl K)) (d : ℕ) (F : HE.GK K) (hF : HE.Fr p F w0 d)
    (f : ℕ) (hf1 : 1 ≤ f) (hfH : F ^ f ∈ H) (hmin : ∀ f', 1 ≤ f' → f' < f → F ^ f' ∉ H)
    (a : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (ha1 : w0.valuation (a : HE.Cl K) = 1)
    (h2 : ∀ σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →ₐ[K] HE.Cl K, w0.comap (σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →+* HE.Cl K) ≠
      w0.comap (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K)) → w0.valuation (σ a - 1) < 1)
    (h3 : ∀ σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →ₐ[K] HE.Cl K, w0.comap (σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →+* HE.Cl K) =
      w0.comap (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K)) →
      ∃ n : ℕ, ∀ z : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H, σ z = (F ^ n) (z : HE.Cl K)) :
    w0.valuation ((∏ σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →ₐ[K] HE.Cl K, σ a) -
      (a : HE.Cl K) ^ (∑ i ∈ Finset.range f, (p ^ d) ^ i)) < 1 := by
  have hfix : ∀ g ∈ H, ∀ z : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H, g (z : HE.Cl K) = z :=
    fun g hg z => PlaceFibreFixedField.apply_eq_self_of_mem_Kp H g hg _ z.2
  have ha0 : (a : HE.Cl K) ∈ w0 := (w0.valuation_le_one_iff _).1 ha1.le
  have hmem : ∀ σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →ₐ[K] HE.Cl K, σ a ∈ w0 := by
    intro σ
    by_cases hS : w0.comap (σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →+* HE.Cl K) = w0.comap (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K))
    · obtain ⟨n, hn⟩ := h3 σ hS
      rw [hn]; exact ((frPow' w0 d F hF n).1 _).2 ha0
    · have h := (w0.valuation_le_one_iff _).1 (h2 σ hS).le
      have e : σ a = (σ a - 1) + 1 := by ring
      rw [e]; exact w0.add_mem _ _ h w0.one_mem
  let b : (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →ₐ[K] HE.Cl K) → w0 := fun σ => ⟨σ a, hmem σ⟩
  let A : w0 := ⟨(a : HE.Cl K), ha0⟩
  have hS : ∀ i, w0.comap (tau H F i : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →+* HE.Cl K) =
      w0.comap (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K)) := by
    intro i; ext z
    simp only [ValuationSubring.mem_comap]
    change (F ^ i) (z : HE.Cl K) ∈ w0 ↔ (z : HE.Cl K) ∈ w0
    exact (frPow' w0 d F hF i).1 _
  have key : IsLocalRing.residue w0 (∏ σ, b σ) =
      IsLocalRing.residue w0 (A ^ (∑ i ∈ Finset.range f, (p ^ d) ^ i)) := by
    rw [map_prod, map_pow, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →ₐ[K] HE.Cl K => w0.comap (σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →+* HE.Cl K) =
        w0.comap (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K)))]
    have hrest : ∏ σ ∈ Finset.univ.filter (fun σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →ₐ[K] HE.Cl K =>
        ¬ w0.comap (σ : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →+* HE.Cl K) = w0.comap (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K))),
        IsLocalRing.residue w0 (b σ) = 1 := by
      apply Finset.prod_eq_one
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      have : IsLocalRing.residue w0 (b σ) = IsLocalRing.residue w0 1 :=
        (res_eq_iff w0 _ _).2 (h2 σ hσ.2)
      rw [this, map_one]
    rw [hrest, mul_one, ← Finset.prod_pow_eq_pow_sum]
    symm
    refine Finset.prod_bij (fun i _ => tau H F i) ?_ ?_ ?_ ?_
    · intro i _
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hS i⟩
    · intro i hi j hj hij
      rw [Finset.mem_range] at hi hj
      have hz : ∀ z : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H, (F ^ i) (z : HE.Cl K) = (F ^ j) (z : HE.Cl K) := fun z => by
        rw [← tau_apply, ← tau_apply, hij]
      rcases lt_trichotomy i j with h | h | h
      · exact absurd (pow_fix H hO F i j h hz) (hmin _ (by omega) (by omega))
      · exact h
      · exact absurd (pow_fix H hO F j i h (fun z => (hz z).symm)) (hmin _ (by omega) (by omega))
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      obtain ⟨n, hn⟩ := h3 σ hσ.2
      refine ⟨n % f, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
      ext z
      rw [tau_apply, hn]
      have e : F ^ n = F ^ (n % f) * (F ^ f) ^ (n / f) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      rw [e, AlgEquiv.mul_apply, hfix _ (pow_mem hfH _)]
    · intro i _
      rw [← map_pow]
      apply (res_eq_iff w0 _ _).2
      change w0.valuation ((a : HE.Cl K) ^ ((p ^ d) ^ i) - (F ^ i) (a : HE.Cl K)) < 1
      rw [Valuation.map_sub_swap]
      exact (frPow' w0 d F hF i).2 _ ha0
  have := (res_eq_iff w0 _ _).1 key
  simpa [b, A] using this

end NormResidueCongruence₂
end G
end PadicSections
