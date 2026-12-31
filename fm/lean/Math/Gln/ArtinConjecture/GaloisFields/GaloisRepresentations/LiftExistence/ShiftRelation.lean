import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.InducedCharacter
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.ConjugateCharacterWeights
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift

noncomputable section
namespace ArtinGaloisProofs.B3pre1

section gen
variable {p : ℕ} [Fact p.Prime]

theorem two_ne (h7 : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro e
  have e' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast e
  rw [ZMod.natCast_eq_zero_iff] at e'
  have := Nat.le_of_dvd two_pos e'
  omega

theorem ne_neg_self' (h7 : 7 ≤ p) {A : ZMod p} (hA : A ≠ 0) : A ≠ -A := by
  intro e
  have : (2 : ZMod p) * A = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · exact two_ne h7 h
  · exact hA h

theorem cast_bij : Function.Bijective fun a : Fin p => ((a : ℕ) : ZMod p) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => ?_, by simp⟩
  have h' := congrArg ZMod.val h
  simp only [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at h'
  exact Fin.ext h'

def shiftE : (ZMod p → ℚ) ≃ₗ[ℚ] (ZMod p → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ (Equiv.addRight (1 : ZMod p))

theorem shift_pow (k : ℕ) (f : ZMod p → ℚ) : (shiftE ^ k) f = fun b => f (b + k) := by
  induction k generalizing f with
  | zero => funext b; simp
  | succ k ih =>
    rw [pow_succ, LinearEquiv.mul_apply, ih]
    funext b
    show f (b + (k : ZMod p) + 1) = f (b + ((k + 1 : ℕ) : ZMod p))
    congr 1
    push_cast
    ring

theorem shift_pow_p : (shiftE (p := p)) ^ p = 1 := by
  refine LinearEquiv.ext fun f => ?_
  rw [shift_pow]
  funext b
  show f (b + (p : ZMod p)) = f b
  rw [ZMod.natCast_self, add_zero]

theorem comb (h7 : 7 ≤ p) (hB13 : ArtinGalois.Data.LemmaB1_3) (W : ZMod p → ℚ) (hW : Function.Injective W)
    {A A' : ZMod p} (hA : A ≠ 0) (hne : A ≠ A')
    (hrel : ∀ b : ZMod p, W (b + A) + W (b + -A') = W (b + A') + W (b + -A)) : False := by
  let N : ZMod p → ℚ := fun z => (if z = A then 1 else 0) + (if z = -A' then 1 else 0) -
    (if z = A' then 1 else 0) - (if z = -A then 1 else 0)
  have hsum : ∑ a : Fin p, N ((a : ℕ) : ZMod p) • (shiftE ^ (a : ℕ)) W = 0 := by
    funext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, shift_pow, Pi.zero_apply]
    rw [Fintype.sum_bijective _ cast_bij _ (fun z => N z * W (b + z)) (fun a => rfl)]
    simp only [N, add_mul, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linarith [hrel b]
  have hinv : shiftE (∑ a : Fin p, N ((a : ℕ) : ZMod p) • (shiftE ^ (a : ℕ)) W) =
      ∑ a : Fin p, N ((a : ℕ) : ZMod p) • (shiftE ^ (a : ℕ)) W := by rw [hsum, map_zero]
  have hnc : ∃ a : Fin p, (shiftE ^ (a : ℕ)) W ≠ W := by
    refine ⟨⟨1, by omega⟩, fun h => ?_⟩
    have h0 := congrFun h 0
    rw [shift_pow] at h0
    simp only [Nat.cast_one, zero_add] at h0
    exact one_ne_zero (hW h0)
  have hconst := hB13 p (Fact.out) (ZMod p → ℚ) shiftE shift_pow_p W hnc (fun a => N ((a : ℕ) : ZMod p)) hinv
  have hcard : ({A, -A, A', -A'} : Finset (ZMod p)).card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    have h4 : ({A, -A, A', -A'} : Finset (ZMod p)).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
    omega
  obtain ⟨z0, -, hz0⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨a1, ha1⟩ := cast_bij.2 A
  obtain ⟨a2, ha2⟩ := cast_bij.2 z0
  have h12 := hconst a1 a2
  simp only [ha1, ha2] at h12
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz0
  obtain ⟨z1, z2, z3, z4⟩ := hz0
  simp only [N, if_neg hne, if_neg (ne_neg_self' h7 hA), if_neg z1, if_neg z2, if_neg z3,
    if_neg z4] at h12
  split_ifs at h12 <;> norm_num at h12

end gen
end ArtinGaloisProofs.B3pre1
