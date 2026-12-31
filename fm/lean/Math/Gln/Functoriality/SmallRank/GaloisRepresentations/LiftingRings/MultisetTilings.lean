import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.CoefficientExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.TypeDimension
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.LocalLifts
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLattices
import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.TameCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.PowerSeriesRing
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLiftsIrreducible
section

namespace TameTaylorWilesSystems

def multisetSumset₂ (A B : Multiset ℤ) : Multiset ℤ := A.bind fun a => B.map (a + ·)

def arithProgMultiset (n : ℕ) (k : ℤ) : Multiset ℤ := Finset.univ.val.map fun i : Fin n => k * (i.val : ℤ)

theorem multiset_sumset_zero_left (B : Multiset ℤ) : multisetSumset₂ 0 B = 0 := by simp [multisetSumset₂]

theorem multiset_sumset_cons_left (a : ℤ) (A B : Multiset ℤ) :
    multisetSumset₂ (a ::ₘ A) B = B.map (a + ·) + multisetSumset₂ A B := by simp [multisetSumset₂]

theorem multiset_sumset_comm (A B : Multiset ℤ) : multisetSumset₂ A B = multisetSumset₂ B A := by
  unfold multisetSumset₂
  rw [Multiset.bind_map_comm]
  simp only [add_comm]

theorem multiset_sumset_zero_right (A : Multiset ℤ) : multisetSumset₂ A 0 = 0 := by
  rw [multiset_sumset_comm, multiset_sumset_zero_left]

theorem multiset_sumset_add_left (A A' B : Multiset ℤ) : multisetSumset₂ (A + A') B = multisetSumset₂ A B + multisetSumset₂ A' B := by
  simp [multisetSumset₂]

theorem multiset_sumset_add_right (A B B' : Multiset ℤ) : multisetSumset₂ A (B + B') = multisetSumset₂ A B + multisetSumset₂ A B' := by
  rw [multiset_sumset_comm, multiset_sumset_add_left, multiset_sumset_comm B, multiset_sumset_comm B']

theorem multiset_sumset_cons_right (c : ℤ) (A B : Multiset ℤ) :
    multisetSumset₂ A (c ::ₘ B) = A.map (· + c) + multisetSumset₂ A B := by
  rw [multiset_sumset_comm, multiset_sumset_cons_left, multiset_sumset_comm B]
  simp only [add_comm]

theorem multiset_sumset_singleton_right (A : Multiset ℤ) (c : ℤ) : multisetSumset₂ A {c} = A.map (· + c) := by
  rw [← Multiset.cons_zero, multiset_sumset_cons_right, multiset_sumset_zero_right, add_zero]

theorem card_multiset_sumset (A B : Multiset ℤ) :
    Multiset.card (multisetSumset₂ A B) = Multiset.card A * Multiset.card B := by
  induction A using Multiset.induction_on with
  | empty => simp [multiset_sumset_zero_left]
  | cons a A ih =>
    rw [multiset_sumset_cons_left, Multiset.card_add, Multiset.card_map, ih, Multiset.card_cons]
    ring

theorem multiset_sumset_map_add (A B : Multiset ℤ) (c : ℤ) :
    multisetSumset₂ (A.map (· + c)) B = (multisetSumset₂ A B).map (· + c) := by
  induction A using Multiset.induction_on with
  | empty => simp [multiset_sumset_zero_left]
  | cons a A ih =>
    rw [Multiset.map_cons, multiset_sumset_cons_left, multiset_sumset_cons_left, ih, Multiset.map_add,
      Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro x _
    simp only [Function.comp]
    ring

theorem multiset_sumset_assoc (A B C : Multiset ℤ) : multisetSumset₂ (multisetSumset₂ A B) C = multisetSumset₂ A (multisetSumset₂ B C) := by
  induction A using Multiset.induction_on with
  | empty => simp [multiset_sumset_zero_left]
  | cons a A ih =>
    rw [multiset_sumset_cons_left, multiset_sumset_add_left, ih, multiset_sumset_cons_left]
    congr 1
    have h : ∀ B : Multiset ℤ, multisetSumset₂ (B.map (a + ·)) C = (multisetSumset₂ B C).map (a + ·) := by
      intro B
      have := multiset_sumset_map_add B C a
      simpa only [add_comm a] using this
    exact h B

theorem sum_map_add_eq_multiset_sumset {n : ℕ} (A : Multiset ℤ) (b : Fin n → ℤ) :
    ∑ j, A.map (· + b j) = multisetSumset₂ A (Finset.univ.val.map b) := by
  rw [multiset_sumset_comm]
  unfold multisetSumset₂
  simp only [Multiset.bind_map, add_comm]
  rfl

noncomputable def phi (A : Multiset ℤ) : AddMonoidAlgebra ℤ ℤ :=
  (A.map fun a => AddMonoidAlgebra.single a 1).sum

theorem phi_zero : phi 0 = 0 := by simp [phi]

theorem phi_add (A B : Multiset ℤ) : phi (A + B) = phi A + phi B := by simp [phi]

theorem phi_cons (a : ℤ) (A : Multiset ℤ) :
    phi (a ::ₘ A) = AddMonoidAlgebra.single a 1 + phi A := by simp [phi]

theorem phi_map (a : ℤ) (B : Multiset ℤ) :
    phi (B.map (a + ·)) = AddMonoidAlgebra.single a 1 * phi B := by
  induction B using Multiset.induction_on with
  | empty => simp [phi_zero]
  | cons b B ih =>
    rw [Multiset.map_cons, phi_cons, phi_cons, ih, mul_add, AddMonoidAlgebra.single_mul_single]
    simp

theorem phi_multiset_sumset (A B : Multiset ℤ) : phi (multisetSumset₂ A B) = phi A * phi B := by
  induction A using Multiset.induction_on with
  | empty => simp [multiset_sumset_zero_left, phi_zero]
  | cons a A ih => rw [multiset_sumset_cons_left, phi_add, ih, phi_map, phi_cons, add_mul]

theorem phi_apply (A : Multiset ℤ) (x : ℤ) : (phi A).coeff x = (A.count x : ℤ) := by
  induction A using Multiset.induction_on with
  | empty => simp [phi_zero]
  | cons a A ih =>
    rw [phi_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Multiset.count_cons,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : a = x
    · subst h; simp; ring
    · have h' : ¬ x = a := fun e => h e.symm
      simp [h, h']

theorem phi_injective {A A' : Multiset ℤ} (h : phi A = phi A') : A = A' := by
  ext x
  have := phi_apply A x
  rw [h, phi_apply] at this
  exact_mod_cast this.symm

theorem phi_ne_zero {B : Multiset ℤ} (h : B ≠ 0) : phi B ≠ 0 := by
  intro h0
  exact h (phi_injective (h0.trans phi_zero.symm))

theorem multiset_sumset_right_cancel {A A' B : Multiset ℤ} (hB : B ≠ 0) (h : multisetSumset₂ A B = multisetSumset₂ A' B) : A = A' := by
  have h1 := congrArg phi h
  rw [phi_multiset_sumset, phi_multiset_sumset] at h1
  exact phi_injective (mul_right_cancel₀ (phi_ne_zero hB) h1)

theorem arithProgMultiset_eq (n : ℕ) (k : ℤ) : arithProgMultiset n k = (Multiset.range n).map fun i : ℕ => k * (i : ℤ) := by
  unfold arithProgMultiset
  have : (Finset.univ : Finset (Fin n)).val.map (fun i : Fin n => i.val) = Multiset.range n := by
    rw [Fin.univ_val_map]
    simp [Multiset.range, List.ofFn_eq_map, List.map_coe_finRange_eq_range]
  rw [← this, Multiset.map_map]
  rfl

theorem arithProgMultiset_zero (k : ℤ) : arithProgMultiset 0 k = 0 := by simp [arithProgMultiset_eq]

theorem arithProgMultiset_succ (n : ℕ) (k : ℤ) : arithProgMultiset (n + 1) k = (k * (n : ℤ)) ::ₘ arithProgMultiset n k := by
  simp [arithProgMultiset_eq, Multiset.range_succ]

theorem arithProgMultiset_add (m n : ℕ) (k : ℤ) :
    arithProgMultiset (m + n) k = arithProgMultiset m k + (arithProgMultiset n k).map (· + k * (m : ℤ)) := by
  induction n with
  | zero => simp [arithProgMultiset_zero]
  | succ n ih =>
    rw [← add_assoc, arithProgMultiset_succ, ih, arithProgMultiset_succ, Multiset.map_cons, Multiset.add_cons]
    congr 1
    push_cast
    ring

theorem tile (a b : ℕ) (k : ℤ) :
    multisetSumset₂ (arithProgMultiset a k) (arithProgMultiset b ((a : ℤ) * k)) = arithProgMultiset (a * b) k := by
  induction b with
  | zero => simp [arithProgMultiset_zero, multiset_sumset_zero_right]
  | succ b ih =>
    rw [arithProgMultiset_succ, multiset_sumset_cons_right, ih, Nat.mul_succ, arithProgMultiset_add, add_comm]
    congr 2
    funext x
    push_cast
    ring

theorem tile_mk (m k : ℕ) : multisetSumset₂ (arithProgMultiset m 1) (arithProgMultiset k (m : ℤ)) = arithProgMultiset (m * k) 1 := by
  simpa using tile m k 1

theorem multisetSumset_arithProgMultiset (m k : ℕ) :
    multisetSumset₂ (arithProgMultiset k (m : ℤ)) (arithProgMultiset m ((m : ℤ) * (k : ℤ))) = arithProgMultiset (k * m) (m : ℤ) := by
  have := tile k m (m : ℤ)
  rwa [mul_comm (k : ℤ) (m : ℤ)] at this

theorem tiling2 (m k : ℕ) :
    multisetSumset₂ (arithProgMultiset (m * k) 1) (arithProgMultiset m ((m : ℤ) * (k : ℤ))) = arithProgMultiset (m ^ 2 * k) 1 := by
  have := tile (m * k) m 1
  have e : m * k * m = m ^ 2 * k := by ring
  rw [e] at this
  simpa using this

theorem tile_top (m m' k : ℕ) :
    multisetSumset₂ (arithProgMultiset (m ^ 2 * k) 1) (arithProgMultiset m' ((m : ℤ) ^ 2 * (k : ℤ))) = arithProgMultiset (m ^ 2 * m' * k) 1 := by
  have := tile (m ^ 2 * k) m' 1
  have e : m ^ 2 * k * m' = m ^ 2 * m' * k := by ring
  rw [e] at this
  simpa using this

theorem tiling1 (m m' k : ℕ) :
    multisetSumset₂ (multisetSumset₂ (multisetSumset₂ (arithProgMultiset m 1) (arithProgMultiset k (m : ℤ))) (arithProgMultiset m ((m : ℤ) * (k : ℤ))))
      (arithProgMultiset m' ((m : ℤ) ^ 2 * (k : ℤ))) = arithProgMultiset (m ^ 2 * m' * k) 1 := by
  rw [tile_mk, tiling2, tile_top]

theorem tiling3 (m m' k : ℕ) :
    multisetSumset₂ (multisetSumset₂ (arithProgMultiset m ((m : ℤ) * (k : ℤ))) (arithProgMultiset m' ((m : ℤ) ^ 2 * (k : ℤ))))
      (arithProgMultiset (m * k) 1) = arithProgMultiset (m ^ 2 * m' * k) 1 := by
  rw [multiset_sumset_comm, ← multiset_sumset_assoc, tiling2, tile_top]

theorem tiling4 (m m' k : ℕ) :
    multisetSumset₂ (multisetSumset₂ (arithProgMultiset m 1) (arithProgMultiset m' ((m : ℤ) ^ 2 * (k : ℤ)))) (arithProgMultiset (m * k) (m : ℤ)) =
      arithProgMultiset (m ^ 2 * m' * k) 1 := by
  rw [multiset_sumset_assoc, multiset_sumset_comm (arithProgMultiset m' _), ← multiset_sumset_assoc, tile_mk, ← tile_top]
  congr 1
  have e : m * (m * k) = m ^ 2 * k := by ring
  rw [e]

theorem tiling5 (m m' k : ℕ) :
    multisetSumset₂ (arithProgMultiset m' ((m : ℤ) ^ 2 * (k : ℤ))) (arithProgMultiset (m ^ 2 * k) 1) = arithProgMultiset (m ^ 2 * m' * k) 1 := by
  rw [multiset_sumset_comm, tile_top]

end TameTaylorWilesSystems
end
section

namespace TameTaylorWilesSystems.L
theorem tDim : T.TameRingSpecialFibreDimension := T.tDim
theorem iA : T.ParahoricIharaAvoidance := T.iA
theorem chi : T.Chi := TameTaylorWilesSystems.chi
theorem tameGal : T.TameGal := TameTaylorWilesSystems.tameGal
theorem kWloc : T.KhareWintenbergerFiniteInertiaFamily := TameTaylorWilesSystems.kWloc
theorem fLtame : T.FontaineLaffailleTameWeights := TameTaylorWilesSystems.fLtame fLex fLmor fontaineLaffailleCrystalline_holds fLsub' fLess'
theorem fLirr : T.FontaineLaffailleIrreducible := TameTaylorWilesSystems.fLirr
theorem rw : T.InducedCharacterLiftingRing := TameTaylorWilesSystems.rw
end TameTaylorWilesSystems.L
end
