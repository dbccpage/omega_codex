import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.AsaiPeriodSum
import Gln.ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.Littlewood
import Gln.ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.TruncatedCauchyUnitary
set_option autoImplicit false
open Finset Matrix
noncomputable section
namespace ArtinGaloisProofs.LittlewoodIdentityIntegerWeights

theorem hc_mul {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℂ) (y : ι → ℂ) (k : ℤ) :
    SymplecticTransfer.hc (fun i => c * y i) k = c ^ k * SymplecticTransfer.hc y k := by
  unfold SymplecticTransfer.hc
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp only [Int.toNat_natCast, zpow_natCast, MvPolynomial.hsymm, map_sum, map_multiset_prod, Multiset.map_map,
      Function.comp_def, MvPolynomial.eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, s.2]
  · simp

theorem zpow_finset_sum_of_ne_zero₂ {ι : Type} {c : ℂ} (h : c ≠ 0) (s : Finset ι) (k : ι → ℤ) :
    c ^ (∑ i ∈ s, k i) = ∏ i ∈ s, c ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ h, ih]

theorem jacobiTrudi_const_mul {m n : ℕ} {c : ℂ} (h : c ≠ 0) (μ : Fin m → ℤ) (t : Fin n → ℂ) :
    RankinSelbergTheory.JT μ (fun i => c * t i) = c ^ (∑ i, μ i) * RankinSelbergTheory.JT μ t := by
  have e : (Matrix.of fun i j : Fin m => SymplecticTransfer.hc (fun a => c * t a) (μ i - i + j)) =
      Matrix.of fun i j => c ^ (μ i - i) * (Matrix.of fun i j : Fin m => c ^ (j : ℤ) *
        (Matrix.of fun i j : Fin m => SymplecticTransfer.hc t (μ i - i + j)) i j) i j := by
    ext i j
    simp only [of_apply, hc_mul, zpow_add₀ h]
    ring
  rw [RankinSelbergTheory.JT, e, det_mul_column, det_mul_row, RankinSelbergTheory.JT, ← zpow_finset_sum_of_ne_zero₂ h, ← zpow_finset_sum_of_ne_zero₂ h, ← mul_assoc, ← zpow_add₀ h]
  congr 2
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end ArtinGaloisProofs.LittlewoodIdentityIntegerWeights
