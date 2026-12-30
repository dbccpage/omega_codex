import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.Coordinates

noncomputable section

namespace PadicSections
namespace G

open B WeilBoundSetting O PicZeroTorsionCoordinates
open scoped Matrix

theorem traceFormulaOnTorsionBasis_holds : TraceFormulaOnTorsionBasis := by
  intro hTF p k L _ _ _ g d s hF l c hl hlp hc x M hx hind hspan hM
  classical
  have : Fact (1 < l ^ c) := ⟨Nat.one_lt_pow (by omega) hl.one_lt⟩
  have : NeZero (l ^ c) := ⟨(pow_pos hl.pos c).ne'⟩
  have := hF.char
  have hl0 : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hF.prime hl).1 h).symm
  choose xt hxt using fun i => tors_lift (m := l ^ c) (x i) (hx i).1 (hx i).2
  have hR : ∀ j, ∃ a : Fin (2 * g) → ℤ, Pic.push s.inv (x j) = ∑ i, a i • x i := by
    intro j
    refine hspan _ (pic_push_mem_picZero s.inv (hx j).1) ?_
    rw [← map_nsmul, (hx j).2, map_zero]
  choose R' hR' using hR
  set R : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ := Matrix.of fun i j => R' j i with hRdef
  set Mm := M.map (Int.cast : ℤ → ZMod (l ^ c)) with hMm
  set Rm := R.map (Int.cast : ℤ → ZMod (l ^ c)) with hRm
  have hMR : Mm * Rm = 1 := by
    ext i j
    have key : ∑ i', ((M * R) i' j - (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) i' j) • x i' = 0 := by
      have h1 : x j = ∑ i', (M * R) i' j • x i' := by
        conv_lhs => rw [← pic_push_inv s (x j)]
        rw [hR' j, map_sum]
        simp only [map_zsmul, hM, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        simp [Matrix.mul_apply, R, mul_comm]
      have h2 : x j = ∑ i', (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) i' j • x i' := by
        simp [Matrix.one_apply]
      simp only [sub_smul, Finset.sum_sub_distrib, ← h1, ← h2, sub_self]
    have hd := hind _ key i
    have h3 : (((M * R) i j : ℤ) : ZMod (l ^ c)) =
        (((1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) i j : ℤ) : ZMod (l ^ c)) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg, neg_sub]
      exact_mod_cast hd
    rw [Matrix.mul_apply] at h3
    push_cast at h3
    rw [Matrix.mul_apply]
    simpa [Mm, Rm, Matrix.one_apply] using h3
  have hRM : Rm * Mm = 1 := mul_eq_one_comm.1 hMR
  set q : ZMod (l ^ c) := ((p ^ d : ℕ) : ZMod (l ^ c)) with hq
  set N := q • Rm with hN
  have hNM : N * Mm = q • 1 := by rw [hN, Matrix.smul_mul, hRM]
  have hMN : Mm * N = q • 1 := by rw [hN, Matrix.mul_smul, hMR]
  have hcomm : Commute N Mm := by rw [Commute, SemiconjBy, hNM, hMN]
  refine ⟨N, hNM, fun j hj => ?_⟩
  let e : (Fin (2 * g) → ZMod (l ^ c)) ≃+ Pic0Tors k L (l ^ c) :=
    AddEquiv.ofBijective (coord xt) ⟨coord_inj xt x hxt hind, coord_surj xt x hxt hspan⟩
  have hT : ∀ a : Fin (2 * g) → ZMod (l ^ c),
      Matrix.toLin' (N ^ j) (e.symm (Pic0Tors.push placeDegreeAutInvariant_holds (ConstantPreservingAutPowers.pow s j) (l ^ c)
        (e a))) = ((p ^ d) ^ j) • a := by
    intro a
    have h1 : e a = coord xt a := rfl
    rw [h1, picZeroTorsion_push_pow, iter_coord xt x hxt s M hM]
    have h2 : e.symm (coord xt (Mm ^ j *ᵥ a)) = Mm ^ j *ᵥ a := e.symm_apply_apply _
    rw [h2, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← hcomm.mul_pow, hNM, smul_pow, one_pow,
      Matrix.smul_mulVec, Matrix.one_mulVec, hq, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have hQ : ∃ d' : ℕ, 1 ≤ d' ∧ (p ^ d) ^ j = ringChar k ^ d' :=
    ⟨d * j, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := hF.d_pos; omega) (by omega)),
      by rw [ringChar.eq k p, pow_mul]⟩
  obtain ⟨hfin, hcard⟩ := hTF k L hF.closed hF.fun_field placeDegreeAutInvariant_holds ((p ^ d) ^ j)
    (ConstantPreservingAutPowers.pow s j) hQ (constantPreservingAut_pow_apply_algebraMap s (p ^ d) (fun c => by rw [hF.const, map_pow]) j)
    (pow_orb s hF.orb j) l c hl hc hl0 (Fin (2 * g) → ZMod (l ^ c)) e
    (Matrix.toLin' (N ^ j)) hT
  rw [place_push_pow_eq_iterate₃] at hfin hcard
  refine ⟨hfin, ?_⟩
  have hc2 : (Nat.card {V : HPlace k L // (HPlace.push s)^[j] V = V} : ℕ) = (PlacesFixedByIterate s j).ncard :=
    Nat.card_coe_set_eq _
  rw [hc2, Matrix.trace_toLin'_eq] at hcard
  rw [hq]
  push_cast at hcard ⊢
  linear_combination hcard

end G
end PadicSections
