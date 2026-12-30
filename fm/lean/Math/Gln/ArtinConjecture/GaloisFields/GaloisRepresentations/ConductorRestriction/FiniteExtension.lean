import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorRestriction.DeepUnitRoots
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.condResLow
variable {x y z : LocalCorrespondence.LF}

theorem red_cast (d : ℤ) {M : ℕ} (hM : 0 < M) : (((d % (M : ℤ)).toNat : ℕ) : ℤ) = d % M :=
  Int.toNat_of_nonneg (Int.emod_nonneg d (by exact_mod_cast hM.ne'))

theorem pw {R : Type} [Monoid R] {ζ : R} {q M : ℕ} (h : ζ ^ q ^ M = ζ) (n : ℕ) : ζ ^ q ^ n = ζ ^ q ^ (n % M) := by
  have k0 : ∀ k : ℕ, ζ ^ q ^ (M * k) = ζ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]
  conv_lhs => rw [← Nat.div_add_mod n M, pow_add, pow_mul, k0]

theorem red_add {R : Type} [Monoid R] {ζ : R} {q M : ℕ} (hM : 0 < M) (h : ζ ^ q ^ M = ζ) (a b : ℤ) :
    ζ ^ q ^ ((a % (M : ℤ)).toNat + (b % (M : ℤ)).toNat) = ζ ^ q ^ ((a + b) % (M : ℤ)).toNat := by
  rw [pw h]
  congr 2
  have e : ((((a % (M : ℤ)).toNat + (b % (M : ℤ)).toNat) % M : ℕ) : ℤ) = (((a + b) % (M : ℤ)).toNat : ℤ) := by
    rw [red_cast _ hM, Int.natCast_mod]; push_cast
    rw [red_cast _ hM, red_cast _ hM, ← Int.add_emod]
  exact_mod_cast e

theorem act (w : x.W) (ζ : x.Kb) {M : ℕ} (hM : 0 < M) (h : ζ ^ x.q ^ M = ζ) :
    w.1.1 ζ = ζ ^ x.q ^ ((LocalCorrespondence.LF.deg w) % (M : ℤ)).toNat := by
  obtain ⟨g, hg⟩ := w
  show g.1 ζ = ζ ^ x.q ^ (g.2.toAdd % (M : ℤ)).toNat
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨h2, h1⟩ := hg
    rw [h1 ζ M hM h, h2, toAdd_ofAdd]
    have e : ((1 : ℤ) % (M : ℤ)).toNat = 1 % M := by
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, ← Int.natCast_mod, Int.toNat_natCast]
    rw [e, ← pw h, pow_one]
  | one => simp
  | mul g g' _ _ ih ih' =>
    rw [Prod.fst_mul, AlgEquiv.mul_apply, ih', map_pow, ih, ← pow_mul, ← pow_add, Prod.snd_mul, toAdd_mul,
      red_add hM h, add_comm]
  | inv g _ ih =>
    rw [Prod.fst_inv, Prod.snd_inv, toAdd_inv]
    apply g.1.injective
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, map_pow, ih, ← pow_mul, ← pow_add, red_add hM h, add_neg_cancel]
    simp

theorem zpow_eq {q : ℝ} (hq : 1 < q) {m n : ℤ} (h : q ^ m = q ^ n) : m = n :=
  zpow_right_injective₀ (by linarith) hq.ne' h

theorem fin (hC : LocalCorrespondence.LLC) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (j : LocalCorrespondence.Ext y z) :
    letI := j.f.toAlgebra; Module.Finite y.K z.K := by
  letI := j.f.toAlgebra
  by_contra hnf
  have hN := ((hC.2.2.2.2.2.2 a ε r hL).2 y z j).1
  have hS := hC.2.1
  have hnm : ∀ u, j.nm u = 1 := fun u => Algebra.norm_eq_one_of_not_module_finite hnf u
  obtain ⟨D⟩ := (hS.1 z).1
  obtain ⟨w', hw'⟩ := (hL.1 z).1 (D.ϖ⁻¹)
  have hdeg' : LocalCorrespondence.LF.deg w' = 1 := by
    have h1 := (hL.1 z).2.1 w'
    rw [hw', Units.val_inv_eq_inv_val, norm_inv, unif_norm D.unif, inv_inv] at h1
    exact zpow_eq (one_lt_q z) (by rw [← h1, zpow_one])
  obtain ⟨w0, hw0, -⟩ := hS.2.1 y z j w'
  have hdeg0 : LocalCorrespondence.LF.deg w0 = 0 := by
    have h1 := (hL.1 y).2.1 w0
    rw [hN w' w0 hw0, hnm, norm_one] at h1
    exact zpow_eq (one_lt_q y) (by rw [← h1, zpow_zero])
  obtain ⟨ℓ, hℓle, hℓ⟩ := Nat.exists_infinite_primes (y.q * z.q + 1)
  have qy1 : 1 < y.q := by exact_mod_cast one_lt_q y
  have qz1 : 1 < z.q := by exact_mod_cast one_lt_q z
  have hyl : y.q < ℓ := by nlinarith
  have hzl : z.q < ℓ := by nlinarith
  have h5 : 5 ≤ ℓ := by nlinarith
  haveI : NeZero (ℓ : y.Kb) := ⟨Nat.cast_ne_zero.2 hℓ.ne_zero⟩
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (cyclotomic ℓ y.Kb) (degree_cyclotomic_pos ℓ y.Kb hℓ.pos).ne'
  have hζ : IsPrimitiveRoot ζ ℓ := (isRoot_cyclotomic_iff).1 hζr
  have modp : ∀ {R : Type} [Monoid R] (t : R), t ^ ℓ = 1 → ∀ n, t ^ n = t ^ (n % ℓ) := fun t ht n => by
    conv_lhs => rw [← Nat.mod_add_div n ℓ, pow_add, pow_mul, ht, one_pow, mul_one]
  have ferm : ∀ q : ℕ, 0 < q → q < ℓ → q ^ (ℓ - 1) % ℓ = 1 := fun q q0 ql => by
    have hc : Nat.Coprime q ℓ := (Nat.coprime_comm).1 ((hℓ.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt q0 ql))
    have := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hℓ] at this
    have h2 : q ^ (ℓ - 1) % ℓ = 1 % ℓ := this
    rw [h2, Nat.mod_eq_of_lt hℓ.one_lt]
  have M0 : 0 < ℓ - 1 := by omega
  have hζM : ζ ^ y.q ^ (ℓ - 1) = ζ := by rw [modp ζ hζ.pow_eq_one, ferm y.q (by omega) hyl, pow_one]
  have a0 := act w0 ζ M0 hζM
  rw [hdeg0] at a0
  simp only [Int.zero_emod, Int.toNat_zero, pow_zero, pow_one] at a0
  have hξ : (j.b ζ) ^ ℓ = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have hξM : (j.b ζ) ^ z.q ^ (ℓ - 1) = j.b ζ := by rw [modp _ hξ, ferm z.q (by omega) hzl, pow_one]
  have a1 := act w' (j.b ζ) M0 hξM
  have h1M : ((1 : ℤ) % ((ℓ - 1 : ℕ) : ℤ)).toNat = 1 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, ← Int.natCast_mod, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [hdeg', h1M, pow_one] at a1
  have him := hw0 ζ
  rw [a0, a1] at him
  have e : ζ ^ z.q = ζ := j.b.injective (by rw [map_pow]; exact him.symm)
  have hz1 : ζ ^ (z.q - 1) = 1 := by
    have hζ0 : ζ ≠ 0 := hζ.ne_zero hℓ.ne_zero
    have : ζ ^ (z.q - 1) * ζ = 1 * ζ := by rw [← pow_succ, Nat.sub_add_cancel (by omega), e, one_mul]
    exact mul_right_cancel₀ hζ0 this
  have hd := (hζ.pow_eq_one_iff_dvd _).1 hz1
  have := Nat.le_of_dvd (by omega) hd
  omega

end ArtinGaloisProofs.condResLow
