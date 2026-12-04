import MUBFullBridge.SingleRoundWitness

/-! Rounding each real and imaginary integer numerator once costs at most half
a grid unit per coordinate. The squared Frobenius cost counts both coordinates
of every proposed complex entry. -/
namespace MUBFullBridge.SingleRoundWitness
open MatrixEvidence

private theorem round_coord (n : Int) (d : Nat) (hd : 0 < d) :
    |2 * (n - (d:Int) * ((n + ((d / 2 : Nat):Int))/(d:Int)))| ≤ (d : Int) := by
  let v := n + ((d/2 : Nat):Int)
  have hp : 0 < (d:Int) := by exact_mod_cast hd
  have h0 := Int.emod_nonneg v hp.ne'
  have h1 := Int.emod_lt_of_pos v hp
  have hm := Int.emod_add_mul_ediv v (d:Int)
  change |2*(n-(d:Int)*(v/(d:Int)))| ≤ (d:Int)
  apply abs_le.mpr
  dsimp only [v] at *
  omega

private theorem round_entry (z : Gauss) (d : Nat) (hd : 0 < d) :
    let e := z - Gauss.times d (Gauss.rounded z d)
    4*(e.1^2 + e.2^2) ≤ 2*(d:Int)^2 := by
  have h (v : Int) : (2*(v-(d:Int)*((v + ((d/2:Nat):Int))/(d:Int))))^2 ≤ (d:Int)^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (round_coord v d hd) 2
    rwa [sq_abs] at hh
  let e (v : Int) := v - (d:Int)*((v + ((d/2:Nat):Int))/(d:Int))
  change 4*(e z.1^2 + e z.2^2) ≤ 2*(d:Int)^2
  calc
    _ = (2*e z.1)^2 + (2*e z.2)^2 := by ring
    _ ≤ (d:Int)^2 + (d:Int)^2 := add_le_add (h z.1) (h z.2)
    _ = _ := by ring

/-- A cell whose entries are exactly the nearest-grid roundings automatically
passes the stated Frobenius test as soon as the dimension cost fits the cap. -/
theorem checked_of_rounded {I J : Type*} [Fintype I] [Fintype J] (d num : Nat) (hd : 0 < d)
    (hc : 2 * Fintype.card I * Fintype.card J ≤ num^2) (raw out : Matrix I J Gauss)
    (h : ∀ i j, out i j = Gauss.rounded (raw i j) d) : checked d num raw out = true := by
  apply decide_eq_true
  unfold sqCost
  simp only [Finset.mul_sum]
  have hnum : 2*(Fintype.card I:Int)*(Fintype.card J:Int) ≤ (num:Int)^2 := by exact_mod_cast hc
  calc
    _ ≤ ∑ _i : I, ∑ _j : J, 2*(d:Int)^2 := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      simpa only [Matrix.sub_apply,times,h] using round_entry (raw i j) d hd
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      nlinarith only [mul_le_mul_of_nonneg_right hnum (sq_nonneg (d:Int))]

end MUBFullBridge.SingleRoundWitness
