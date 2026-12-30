import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.OrderDivisible
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicLemmas
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

theorem natCast_pow_ne_zero_closureConstantField (p : ℕ) [CharP (Cl K) p] {n : ℕ} (hpn : ¬ p ∣ n) {l k : ℕ}
    (hd : l ^ k ∣ n) : ((l ^ k : ℕ) : ClosureConstantField (K := K) p) ≠ 0 := by
  intro h
  have h2 : ((l ^ k : ℕ) : Cl K) = 0 := by
    have := congrArg (algebraMap (ClosureConstantField (K := K) p) (Cl K)) h
    rwa [map_natCast, map_zero] at this
  rw [CharP.cast_eq_zero_iff (Cl K) p] at h2
  exact hpn (h2.trans hd)

theorem divisor_divisible_of_inertia_fixes_root (p : ℕ) (hp : p.Prime) [CharP (Cl K) p] (L : Subfield (Cl K))
    (hL : ClosureConstantField (K := K) p ≤ L) [Algebra.IsAlgebraic L (Cl K)]
    (hK : ∀ a : K, algebraMap K (Cl K) a ∈ L)
    (hF : letI := SubfieldInclusionAlgebra hL; B.IsFunField (ClosureConstantField (K := K) p) L)
    {n : ℕ} (hpn : ¬ p ∣ n) (f : L) (hf : f ≠ 0) (α : Cl K) (hα : α ^ n = (f : Cl K))
    (H : ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ g ∈ GeometricGroupOfSubfield L, InertAt g w → g α = α) :
    letI := SubfieldInclusionAlgebra hL
    ∃ D : B.HDiv (ClosureConstantField (K := K) p) L, B.IsDivOf (ClosureConstantField (K := K) p) L f (n • D) := by
  letI := SubfieldInclusionAlgebra hL
  have hAC : IsAlgClosed (ClosureConstantField (K := K) p) := isAlgClosed_closureConstantField hp
  obtain ⟨D', hD', -⟩ := F0Help_div (ClosureConstantField (K := K) p) L hAC hF f hf
  have hdv : ∀ V, (n : ℤ) ∣ D' V := by
    intro V
    obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
    rw [Int.ofNat_dvd_left]
    refine (Nat.dvd_iff_prime_pow_dvd_dvd (D' V).natAbs n).2 fun l k hl hd => ?_
    have hβ : (α ^ (n / l ^ k)) ^ (l ^ k) = algebraMap L (Cl K) f := by
      rw [← pow_mul, Nat.div_mul_cancel hd]; exact hα
    have H' : ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ g ∈ GeometricGroupOfSubfield L, InertAt g w →
        g (α ^ (n / l ^ k)) = α ^ (n / l ^ k) := fun w hw g hg hi => by
      rw [map_pow, H w hw g hg hi]
    have := prime_pow_dvd_order_of_inertia_fixes_root p hp L hL hK hF V ht hl (natCast_pow_ne_zero_closureConstantField p hpn hd) f hf (D' V)
      (hD' V t ht) _ hβ H'
    exact Int.ofNat_dvd_left.1 this
  refine ⟨D'.mapRange (fun z => z / (n : ℤ)) (Int.zero_ediv _), ?_⟩
  have he : n • D'.mapRange (fun z => z / (n : ℤ)) (Int.zero_ediv _) = D' := by
    ext V
    rw [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
    exact Int.mul_ediv_cancel' (hdv V)
  rw [he]; exact hD'

end G
end PadicSections

end
