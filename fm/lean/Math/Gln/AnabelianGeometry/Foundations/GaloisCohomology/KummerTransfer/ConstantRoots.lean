import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.RootsOfUnityFixed
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.ValuationsOnClosure
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants


namespace PadicSections
namespace G
namespace RootsOfUnityConstants

variable {E : Type} [Field E] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl E) p]

theorem root_kSet {L : ℕ} (hL : 0 < L) (hc : Nat.Coprime p L) {z : HE.Cl E} (hz : z ^ L = 1) :
    z ∈ HE.kSet (K := E) p :=
  ⟨L.totient * 1, by rw [mul_one]; exact Nat.totient_pos.2 hL, RootsOfUnityFrobeniusFixed.root_fix hz hc 1⟩

theorem const_zero {V : ValuationSubring (HE.Cl E)} {c : HE.Cl E} (hc : c ∈ HE.kSet (K := E) p)
    (hv : V.valuation c < 1) : c = 0 := by
  by_contra h0
  rw [HE.valuation_of_mem_kSet p V hc h0] at hv
  exact lt_irrefl _ hv

theorem step {V : ValuationSubring (HE.Cl E)} {y : HE.GK E} (hy : HE.CKeeps y V) {α w w' t : HE.Cl E}
    (hαw : V.valuation (α - w) < 1) (hya : y α = t * α) (hyw : y w = w')
    (ht : t ∈ HE.kSet (K := E) p) (hw : w ∈ HE.kSet (K := E) p) (hw' : w' ∈ HE.kSet (K := E) p) :
    t * w = w' := by
  have h1 : V.valuation (t * α - w') < 1 := by
    have := (ClosureValuationMaximalIdeal.keeps_lt hy (α - w)).2 hαw
    rwa [map_sub, hya, hyw] at this
  have h2 : V.valuation (t * (α - w)) < 1 := by
    rw [map_mul]
    have ht1 : V.valuation t ≤ 1 := (V.valuation_le_one_iff t).2 (HE.mem_valuationSubring_of_mem_kSet₂ p V ht)
    calc V.valuation t * V.valuation (α - w) ≤ 1 * V.valuation (α - w) :=
          mul_le_mul_left ht1 _
      _ = V.valuation (α - w) := one_mul _
      _ < 1 := hαw
  have h3 : V.valuation ((t * α - w') - t * (α - w)) < 1 :=
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  have e : (t * α - w') - t * (α - w) = t * w - w' := by ring
  rw [e] at h3
  have hk : t * w - w' ∈ HE.kSet (K := E) p :=
    (HE.constants_closed_add_mul p (HE.constants_closed_add_mul p ht hw).2.1 hw').2.2
  exact sub_eq_zero.1 (const_zero p hk h3)

end RootsOfUnityConstants
end G
end PadicSections
