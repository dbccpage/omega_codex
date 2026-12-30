import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius

noncomputable section

namespace PadicSections
namespace G

theorem mem_iff_and_valuation_sub_pow_lt_one_of_comap {A B : Type} [Field A] [Field B] (φ : HE.Cl A ≃+* HE.Cl B)
    (σ : HE.GK A) (τ : HE.GK B) (hστ : ∀ x, φ (σ x) = τ (φ x)) (s : ValuationSubring (HE.Cl B))
    (N : ℕ) (hk : ∀ a, σ a ∈ s.comap φ.toRingHom ↔ a ∈ s.comap φ.toRingHom)
    (hv : ∀ a ∈ s.comap φ.toRingHom, (s.comap φ.toRingHom).valuation (σ a - a ^ N) < 1) :
    (∀ c, τ c ∈ s ↔ c ∈ s) ∧ ∀ c ∈ s, s.valuation (τ c - c ^ N) < 1 := by
  have hc : ∀ c, τ c = φ (σ (φ.symm c)) := fun c => by rw [hστ, RingEquiv.apply_symm_apply]
  have hm : ∀ a, a ∈ s.comap φ.toRingHom ↔ φ a ∈ s := fun a => Iff.rfl
  refine ⟨fun c => ?_, fun c hcs => ?_⟩
  · rw [hc, ← hm, hk, hm, RingEquiv.apply_symm_apply]
  · have ha : φ.symm c ∈ s.comap φ.toRingHom := by rw [hm, RingEquiv.apply_symm_apply]; exact hcs
    have h1 := (comap_valuation_lt_one_iff₁₂ φ.toRingHom s _).1 (hv _ ha)
    have e : φ.toRingHom (σ (φ.symm c) - (φ.symm c) ^ N) = τ c - c ^ N := by
      rw [map_sub, map_pow]
      show φ (σ (φ.symm c)) - (φ (φ.symm c)) ^ N = _
      rw [RingEquiv.apply_symm_apply, hc]
    rw [e] at h1; exact h1

theorem exists_pow_mem_fixingSubgroup₂ {K : Type} [Field K] (M : IntermediateField K (HE.Cl K))
    [FiniteDimensional K M] (y : HE.GK K) : ∃ j, 1 ≤ j ∧ y ^ j ∈ M.fixingSubgroup := by
  let f : ℕ → (M →ₐ[K] HE.Cl K) := fun i => ((y ^ i : HE.GK K) : HE.Cl K →ₐ[K] HE.Cl K).comp M.val
  obtain ⟨i, i', hne, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have key : ∀ i i' : ℕ, i < i' → f i = f i' → ∃ j, 1 ≤ j ∧ y ^ j ∈ M.fixingSubgroup := by
    intro i i' hlt he
    refine ⟨i' - i, by omega, ?_⟩
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h1 := congrArg (fun φ => φ ⟨x, hx⟩) he
    simp only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1
    have hp : y ^ i' = y ^ i * y ^ (i' - i) := by rw [← pow_add]; congr 1; omega
    apply (y ^ i).injective
    have h2 : (y ^ i) ((y ^ (i' - i)) x) = (y ^ i') x := by rw [hp, AlgEquiv.mul_apply]
    rw [h2]; exact h1.symm
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i i' h he
  · exact key i' i h he.symm

theorem act_mul₂ {K : Type} [Field K] (a b : HE.GK K) (u : ValuationSubring (HE.Cl K)) :
    HE.act (a * b) u = HE.act a (HE.act b u) := by
  ext x
  show (a * b)⁻¹ x ∈ u ↔ b⁻¹ (a⁻¹ x) ∈ u
  rw [mul_inv_rev, AlgEquiv.mul_apply]

theorem hasPositiveResidueDegree_conj (p : ℕ) [Fact p.Prime] (c h : HE.GK (RatFunc (ZMod p)))
    (W' : ValuationSubring (HE.Cl (RatFunc (ZMod p)))) (hh : HasPositiveFrobeniusDegree p h W') :
    HasPositiveFrobeniusDegree p (c * h * c⁻¹) (HE.act c W') := by
  have hm : ∀ b, b ∈ HE.act c W' ↔ c⁻¹ b ∈ W' := fun b => Iff.rfl
  have hcc : ∀ b, c⁻¹ (c b) = b := fun b => by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  obtain ⟨hk, d, m, hd, hm1, hv⟩ := hh
  refine ⟨fun x => ?_, d, m, hd, hm1, fun x hx => ?_⟩
  · rw [hm, hm, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hcc]; exact hk _
  · rw [conj_pow]
    have hx' : c⁻¹ x ∈ W' := (hm x).1 hx
    have h1 := hv _ hx'
    have key := comap_valuation_lt_one_iff₁₂ ((c.symm : HE.GK (RatFunc (ZMod p))) : HE.Cl (RatFunc (ZMod p)) →+* HE.Cl (RatFunc (ZMod p))) W'
      ((c * h ^ d * c⁻¹) x - x ^ (p ^ m))
    apply key.2
    have e : ((c.symm : HE.GK (RatFunc (ZMod p))) : HE.Cl (RatFunc (ZMod p)) →+* HE.Cl (RatFunc (ZMod p)))
        ((c * h ^ d * c⁻¹) x - x ^ (p ^ m)) = (h ^ d) (c⁻¹ x) - (c⁻¹ x) ^ (p ^ m) := by
      rw [map_sub, map_pow]
      show c⁻¹ ((c * h ^ d * c⁻¹) x) - (c⁻¹ x) ^ _ = _
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hcc]
    rw [e]; exact h1

end G
end PadicSections

end
