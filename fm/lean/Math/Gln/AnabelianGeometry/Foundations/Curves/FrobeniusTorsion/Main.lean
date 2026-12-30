import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.Statements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

namespace PadicSections
namespace G

open B WeilBoundSetting Polynomial

noncomputable def DegreeZeroClassSubgroup (k L : Type) [Field k] [Field L] [Algebra k L] : AddSubgroup (Pic k L) :=
  (DegreeZeroDivisors k L).map (QuotientAddGroup.mk' (Prin k L))

theorem mem_degreeZeroClassSubgroup_iff {k L : Type} [Field k] [Field L] [Algebra k L] (x : Pic k L) :
    x ∈ DegreeZeroClassSubgroup k L ↔ x ∈ pic0Set k L := by
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact ⟨⟨D, hD⟩, rfl⟩
  · rintro ⟨D, rfl⟩
    exact ⟨D.1, D.2, rfl⟩

theorem pic_push_mem_picZero {k L : Type} [Field k] [Field L] [Algebra k L] (s : ConstantPreservingAut₃ k L)
    {x : Pic k L} (hx : x ∈ pic0Set k L) : Pic.push s x ∈ pic0Set k L := by
  obtain ⟨D, rfl⟩ := hx
  refine ⟨⟨HDiv.push s D, ?_⟩, rfl⟩
  have h := D.2
  simp only [DegreeZeroDivisors, AddMonoidHom.mem_ker] at h ⊢
  change HDiv.deg (HDiv.push s D.1) = 0
  rw [HDiv.deg_push PadicSections.B.placeDegreeAutInvariant_holds]
  exact h

theorem reverse_map_of_monic {R : Type} [CommRing R] [Nontrivial R] (f : ℤ →+* R) {P : ℤ[X]}
    (hP : P.Monic) : (P.map f).reverse = P.reverse.map f := by
  unfold Polynomial.reverse
  rw [hP.natDegree_map f, Polynomial.reflect_map]

theorem charpoly_on_picZero_torsion_of_parts (hPN : PolynomialNewtonIdentities) (hR : WeilPolynomialReciprocity) (hNM : NewtonCharpolyModOfPowerSums)
    (hMR : CharpolyOfReciprocalMatrix) (hL : TorsionBasisLifts) (hD : PicZeroDivisibleByPrimeNeChar) (hG : TraceFormulaOnTorsionBasis) :
    CharpolyOnPicZeroTorsionOfTraceFormula := by
  intro hTF p k L _ _ _ g d s hF P hPm hPd hα hC l c hl hlp hc x M hx hind hspan hM
  classical
  set v := padicValNat l (2 * g).factorial with hv
  have hdiv : ∀ z ∈ DegreeZeroClassSubgroup k L, ∃ y ∈ DegreeZeroClassSubgroup k L, l • y = z := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hD p k L g d s hF l hl hlp z ((mem_degreeZeroClassSubgroup_iff z).1 hz)
    exact ⟨y, (mem_degreeZeroClassSubgroup_iff y).2 hy, hyz⟩
  obtain ⟨y, hy, hyind, hyspan⟩ := hL (Pic k L) (DegreeZeroClassSubgroup k L) l c (2 * g) hl hc hdiv x
    (fun i => ⟨(mem_degreeZeroClassSubgroup_iff _).2 (hx i).1, (hx i).2⟩) hind
    (fun z hz hz0 => hspan z ((mem_degreeZeroClassSubgroup_iff z).1 hz) hz0) v
  have hpy : ∀ j, ∃ a : Fin (2 * g) → ℤ, Pic.push s (y j) = ∑ i, a i • y i := by
    intro j
    refine hyspan _ ((mem_degreeZeroClassSubgroup_iff _).2 (pic_push_mem_picZero s ((mem_degreeZeroClassSubgroup_iff _).1 (hy j).1))) ?_
    rw [← map_nsmul, (hy j).2.1, map_zero]
  choose M' hM' using hpy
  set M2 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ := Matrix.of fun i j => M' j i with hyp212
  have hM2 : ∀ j, Pic.push s (y j) = ∑ i, M2 i j • y i := fun j => by
    simp only [M2, Matrix.of_apply]; exact hM' j
  obtain ⟨N, hNM2, htr⟩ := hG hTF p k L g d s hF l (c + v) hl hlp (by omega) y M2
    (fun i => ⟨(mem_degreeZeroClassSubgroup_iff _).1 (hy i).1, (hy i).2.1⟩) hyind
    (fun z hz hz0 => hyspan z ((mem_degreeZeroClassSubgroup_iff z).2 hz) hz0) hM2
  have hcong : ∀ i j, ((l ^ c : ℕ) : ℤ) ∣ M2 i j - M i j := by
    intro i j
    have h1 : Pic.push s (x j) = ∑ i, M2 i j • x i := by
      rw [← (hy j).2.2, map_nsmul, hM2 j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (hy i).2.2, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, mul_comm]
    have h2 : ∑ i, (M2 i j - M i j) • x i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← h1, ← hM j, sub_self]
    exact hind _ h2 i
  set t : ℕ → ℤ := fun j => (((p ^ d) ^ j : ℕ) : ℤ) + 1 - ((PlacesFixedByIterate s j).ncard : ℤ) with ht
  have hpow : ∀ j : ℕ, 1 ≤ j → ((complexRoots P).map (· ^ j)).sum = ((t j : ℤ) : ℂ) := by
    intro j hj
    have h := (hC j hj).2.1
    simp only [t]
    push_cast at h ⊢
    linear_combination h
  have hnewt := hPN P (2 * g) t hPm hPd hpow
  have htrN : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * g →
      (N ^ j).trace = ((t j : ℤ) : ZMod (l ^ (c + v))) := by
    intro j hj _
    rw [(htr j hj).2]
    simp only [t]
    push_cast
    ring
  have hchN := hNM l c (2 * g) hl hc N P t hPm hPd hnewt htrN
  have : Fact (1 < l ^ c) := ⟨Nat.one_lt_pow (by omega) hl.one_lt⟩
  set φ := ZMod.castHom (pow_dvd_pow l (Nat.le_add_right c v)) (ZMod (l ^ c)) with hφ
  have hMM : (M2.map (Int.cast : ℤ → ZMod (l ^ (c + v)))).map φ =
      M.map (Int.cast : ℤ → ZMod (l ^ c)) := by
    ext i j
    simp only [Matrix.map_apply, map_intCast]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have := hcong i j
    rw [← dvd_neg, neg_sub] at this
    exact_mod_cast this
  have hNM0 : N.map φ * M.map (Int.cast : ℤ → ZMod (l ^ c)) =
      ((p ^ d : ℕ) : ZMod (l ^ c)) • (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) (ZMod (l ^ c))) := by
    rw [← hMM, ← Matrix.map_mul, hNM2]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.map_apply]
    · simp [Matrix.map_apply, Matrix.one_apply_ne hij]
  have hunit : IsUnit ((p ^ d : ℕ) : ZMod (l ^ c)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hF.prime hl).2 (Ne.symm hlp))
  have hrec := hR P (p ^ d) (Nat.one_le_pow _ _ hF.prime.pos) hPm hα
  set ψ := Int.castRingHom (ZMod (l ^ c)) with hψ
  have hrec' : (P.map ψ).comp (C ((p ^ d : ℕ) : ZMod (l ^ c)) * X) =
      C ((P.map ψ).coeff 0) * (P.map ψ).reverse := by
    have := congrArg (Polynomial.map ψ) hrec
    rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X] at this
    rw [Polynomial.coeff_map, reverse_map_of_monic ψ hPm]
    simpa using this
  exact hMR (ZMod (l ^ c)) (2 * g) (M.map (Int.cast : ℤ → ZMod (l ^ c))) (N.map φ) _ (P.map ψ)
    (even_two_mul g) hunit hNM0 hchN hrec'

end G
end PadicSections
