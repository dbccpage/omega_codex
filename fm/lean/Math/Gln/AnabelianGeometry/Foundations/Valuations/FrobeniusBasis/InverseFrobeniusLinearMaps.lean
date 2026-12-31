import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusBasis.Coordinates

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearMap

open FrobeniusVectorSpace PowerBasisCoordinates

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [NeZero p] [CharP K p]

theorem core (v : ValuationSubring K) {t : K} (ht : InverseFrobeniusLinearOrders.OrdOne v t) (ht0 : t ≠ 0)
    (hdisc : ∀ x : K, x ≠ 0 → ∃ j : ℤ, v.valuation x = v.valuation t ^ j)
    (Dq : PsiSemilinearData.Dat K p) (hsi : ∀ x, Dq.si x = x ^ p) (hb : Function.Bijective (FrobeniusPowerBasisMap p t))
    (ps' : K →+ K) (hps : ∀ a b, ps' (a ^ p * b) = a * ps' b) (hne : ps' ≠ 0) :
    ∃ ka : ℤ, ∀ j : ℤ, ps' '' {x | InverseFrobeniusLinearOrders.OrderAtLeast₃ v x j} = {x | InverseFrobeniusLinearOrders.OrderAtLeast₃ v x ⌈((j + ka : ℤ) : ℚ) / p⌉} := by
  have hπ := FrobeniusBasisNoCancellation.pi_pos v ht0
  have h0 : v.valuation t ≠ 0 := hπ.ne'
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  set ψ1 : K → K := fun x => co hb x 0 with hψ1
  have ψadd : ∀ a b, ψ1 (a + b) = ψ1 a + ψ1 b := by
    intro a b; simp only [hψ1, co_add, Pi.add_apply]
  have ψs : ∀ a b, ψ1 (a ^ p * b) = a * ψ1 b := by
    intro a b; simp only [hψ1, co_smul, Pi.smul_apply, smul_eq_mul]
  let Φ : FrV K p →ₗ[K] (Fin p → K) :=
    { toFun := fun g i => ψ1 (un g * t ^ (i : ℕ))
      map_add' := by
        intro g h; funext i
        simp only [unwrap_add, add_mul, ψadd, Pi.add_apply]
      map_smul' := by
        intro a g; funext i
        simp only [unwrap_smul, mul_assoc, ψs, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hΦ : ∀ g i, Φ g i = ψ1 (un g * t ^ (i : ℕ)) := fun _ _ => rfl
  have hexp : ∀ g x, ψ1 (un g * x) = ∑ i, co hb x i * Φ g i := by
    intro g x
    simp only [hΦ]
    exact expand hb (fun y => ψ1 (un g * y)) (fun a b => by show ψ1 (un g * (a + b)) = ψ1 (un g * a) + ψ1 (un g * b); rw [mul_add, ψadd])
      (fun a b => by show ψ1 (un g * (a ^ p * b)) = a * ψ1 (un g * b); rw [show un g * (a ^ p * b) = a ^ p * (un g * b) by ring, ψs]) x
  have hΦinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra hg0
    have hu : un g ≠ 0 := fun h => hg0 (unwrap_injective (h.trans unwrap_zero.symm))
    have := hexp g (un g)⁻¹
    rw [mul_inv_cancel₀ hu, hg] at this
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
    have h1 := co_one hb
    exact one_ne_zero (h1.symm.trans this)
  obtain ⟨g, hg⟩ := (FrobeniusSpaceDimension.bij_of_inj' Dq hsi Φ hΦinj).2 (fun i => ps' (t ^ (i : ℕ)))
  have hrep : ∀ x, ps' x = ψ1 (un g * x) := by
    intro x
    rw [hexp, hg]
    exact expand hb ps' (map_add ps') hps x
  have hg0 : un g ≠ 0 := by
    intro h; apply hne; ext x
    rw [hrep, h, zero_mul]
    simp only [hψ1, co_zero, Pi.zero_apply, AddMonoidHom.zero_apply]
  obtain ⟨ka, hka⟩ := hdisc _ hg0
  refine ⟨ka, fun j => ?_⟩
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, FrobeniusBasisValuation.orderAtLeast_iff_valuation_le_zpow v ht]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hrep]
    apply FrobeniusBasisNoCancellation.coeff0 v ht ht0 hdisc (co hb (un g * x)) (j + ka)
    rw [co_spec, map_mul, hka, zpow_add₀ h0, mul_comm (v.valuation t ^ j)]
    gcongr
  · intro hz
    refine ⟨(un g)⁻¹ * z ^ p, ?_, ?_⟩
    · have hc := FrobeniusBasisNoCancellation.le_mul_ceil p hp0 (j + ka)
      rw [map_mul, map_inv₀, hka, map_pow]
      calc (v.valuation t ^ ka)⁻¹ * v.valuation z ^ p
          ≤ (v.valuation t ^ ka)⁻¹ * (v.valuation t ^ ⌈((j + ka : ℤ) : ℚ) / p⌉) ^ p :=
            by gcongr
        _ = v.valuation t ^ ((p : ℤ) * ⌈((j + ka : ℤ) : ℚ) / p⌉ - ka) := by
            rw [← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add₀ h0]
            congr 1; ring
        _ ≤ v.valuation t ^ j := (zpow_le_zpow_iff_right_of_lt_one₀ hπ ht.1).2 (by linarith)
    · rw [hrep, ← mul_assoc, mul_inv_cancel₀ hg0, one_mul]
      simp only [hψ1, co_pow, Pi.single_eq_same]

end InverseFrobeniusLinearMap
end G
end PadicSections
