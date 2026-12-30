import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius

noncomputable section

namespace PadicSections
namespace G

theorem valuationSubring_eq_top_of_algebraMap_mem {K : Type} [Field K] (s : ValuationSubring (HE.Cl K))
    (hR : ∀ y : K, algebraMap K (HE.Cl K) y ∈ s) : s = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hv := Valuation.valuationSubring.integers s.valuation
  let f : K →+* s.valuation.valuationSubring :=
    { toFun := fun y => ⟨algebraMap _ _ y, (s.valuation_le_one_iff _).2 (hR y)⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp }
  have hx : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  obtain ⟨P, hPm, hP⟩ := hx
  have hi : IsIntegral s.valuation.valuationSubring x := by
    refine ⟨P.map f, hPm.map f, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap s.valuation.valuationSubring (HE.Cl K)).comp f =
        algebraMap K (HE.Cl K) := by
      ext y; rfl
    rw [hc]; exact hP
  have := hv.mem_of_integral hi
  exact (s.valuation_le_one_iff x).1 this

theorem inertAt_mul_inv_of_valuation_sub_pow_lt_one {K : Type} [Field K] {s : ValuationSubring (HE.Cl K)}
    {a b : HE.GK K} (ha : ∀ x, a x ∈ s ↔ x ∈ s) (hb : ∀ x, b x ∈ s ↔ x ∈ s) (N : ℕ)
    (haN : ∀ x ∈ s, s.valuation (a x - x ^ N) < 1) (hbN : ∀ x ∈ s, s.valuation (b x - x ^ N) < 1) :
    HE.InertAt (a * b⁻¹) s := by
  refine ⟨mul_apply_mem_valuationSubring_iff ha (inv_apply_mem_valuationSubring_iff hb), fun x hx => ?_⟩
  have hd : b⁻¹ x ∈ s := (inv_apply_mem_valuationSubring_iff hb x).2 hx
  have hbb : b (b⁻¹ x) = x := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have e : (a * b⁻¹) x - x = (a (b⁻¹ x) - (b⁻¹ x) ^ N) + -(b (b⁻¹ x) - (b⁻¹ x) ^ N) := by
    rw [AlgEquiv.mul_apply, hbb]; ring
  rw [e]
  exact Valuation.map_add_lt _ (haN _ hd) (by rw [Valuation.map_neg]; exact hbN _ hd)

theorem below_act₅ {K : Type} [Field K] (σ : HE.GK K) (u : ValuationSubring (HE.Cl K)) :
    HE.below (HE.act σ u) = HE.below u := by
  ext x
  simp only [HE.below, HE.act, ValuationSubring.mem_comap]
  show σ.symm (algebraMap K (HE.Cl K) x) ∈ u ↔ _
  rw [AlgEquiv.commutes]

theorem card_residueField_eq_of_eq {K : Type} [Field K] {A B : ValuationSubring K} (h : A = B) :
    Nat.card (IsLocalRing.ResidueField A) = Nat.card (IsLocalRing.ResidueField B) := by
  subst h; rfl

theorem frobAt_conj_of_frobAt_act {K : Type} [Field K] (σ g : HE.GK K) (u : ValuationSubring (HE.Cl K))
    (hg : HE.FrobAt g (HE.act σ u)) : HE.FrobAt (σ⁻¹ * g * σ) u := by
  have hm : ∀ b, b ∈ HE.act σ u ↔ σ⁻¹ b ∈ u := fun b => Iff.rfl
  have hss : ∀ a, σ⁻¹ (σ a) = a := fun a => by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    have h1 := hg.1 (σ a)
    rw [hm, hm, hss] at h1
    exact h1
  · have hσa : σ a ∈ HE.act σ u := by rw [hm, hss]; exact ha
    have h2 := hg.2 (σ a) hσa
    rw [card_residueField_eq_of_eq (below_act₅ σ u)] at h2
    have key := comap_valuation_lt_one_iff₁₂ ((σ.symm : HE.GK K) : HE.Cl K →+* HE.Cl K) u
      (g (σ a) - (σ a) ^ Nat.card (IsLocalRing.ResidueField (HE.below u)))
    have h3 := key.1 h2
    have e : ((σ.symm : HE.GK K) : HE.Cl K →+* HE.Cl K)
        (g (σ a) - (σ a) ^ Nat.card (IsLocalRing.ResidueField (HE.below u))) =
        (σ⁻¹ * g * σ) a - a ^ Nat.card (IsLocalRing.ResidueField (HE.below u)) := by
      rw [map_sub, map_pow]
      show σ⁻¹ (g (σ a)) - (σ⁻¹ (σ a)) ^ _ = _
      rw [hss, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    rw [e] at h3
    exact h3

end G
end PadicSections

end
