import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Bilinearity
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements

namespace PadicSections
namespace V

open B Matrix

section B1

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} [Fact p.Prime] {ι : Type}
  [Fintype ι] [DecidableEq ι]

noncomputable def WeilTateCoordMod (φ : TateMod K F p ≃+ (ι → ℤ_[p])) (n : ℕ) (x : TateMod K F p)
    (i : ι) : ℕ :=
  (PadicInt.toZModPow n (φ x i)).val

theorem weil_tateMod_level_eq_sum_tateCoordMod (φ : TateMod K F p ≃+ (ι → ℤ_[p])) (hφ : IsTateBasis p φ)
    (x : TateMod K F p) (n : ℕ) :
    x.1 n = ∑ i, WeilTateCoordMod φ n x i • (φ.symm (Pi.single i 1)).1 n := by
  set s : TateMod K F p := ∑ i, WeilTateCoordMod φ n x i • φ.symm (Pi.single i 1) with hs
  have hsn : s.1 n = ∑ i, WeilTateCoordMod φ n x i • (φ.symm (Pi.single i 1)).1 n := by
    rw [hs, AddSubgroup.val_finsetSum, Finset.sum_apply]
    rfl
  have hφs : ∀ i, φ s i = (WeilTateCoordMod φ n x i : ℤ_[p]) := by
    intro i
    rw [hs, map_sum, Finset.sum_apply]
    simp only [map_nsmul, AddEquiv.apply_symm_apply, Pi.smul_apply, Pi.single_apply, smul_ite,
      smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, nsmul_eq_mul, mul_one]
  have hd : (x - s).1 n = 0 := by
    refine (hφ _ n).2 fun i => (exists_eq_pow_mul_iff_toZModPow_eq_zero _ _).2 ?_
    rw [map_sub, Pi.sub_apply, hφs, map_sub, map_natCast, WeilTateCoordMod, ZMod.natCast_zmod_val,
      sub_self]
  have e : x.1 n = (x - s).1 n + s.1 n := by
    rw [AddSubgroup.coe_sub, Pi.sub_apply, sub_add_cancel]
  rw [e, hd, zero_add, hsn]

end B1

end V
end PadicSections

namespace PadicSections
namespace V

open B Matrix

section B2

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} [hp : Fact p.Prime] {ι : Type}
  [Fintype ι] [DecidableEq ι]

omit hp in
theorem weil_torsion_tateMod_pow_nsmul_level_eq_zero (x : TateMod K F p) (n : ℕ) : (p ^ n) • x.1 n = 0 := (x.2 n).1

theorem weilPairing_tateModule_matrix (φ : TateMod K F p ≃+ (ι → ℤ_[p])) (hφ : IsTateBasis p φ)
    (e : ℕ → PicardZero K F → PicardZero K F → K) (hP : ∀ n, WeilPairingProperties₂ (p ^ n) (e n)) (ζ : ℕ → K)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hζs : ∀ n, ζ (n + 1) ^ p = ζ n)
    (hcomp : ∀ (x y : TateMod K F p) (n : ℕ),
      e (n + 1) (x.1 (n + 1)) (y.1 (n + 1)) ^ p = e n (x.1 n) (y.1 n)) :
    ∃ Bz : Matrix ι ι ℤ_[p], ∀ (x y : TateMod K F p) (n : ℕ), ∃ r : ℕ,
      ((r : ℤ_[p]) - φ x ⬝ᵥ (Bz *ᵥ φ y)) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧
        e n (x.1 n) (y.1 n) = ζ n ^ r := by
  have hpos : ∀ n, 0 < p ^ n := fun n => pow_pos hp.out.pos n
  set b : ι → TateMod K F p := fun i => φ.symm (Pi.single i 1) with hb
  have hlog : ∀ (n : ℕ) (i j : ι), ∃ r : ℕ, ζ n ^ r = e n ((b i).1 n) ((b j).1 n) :=
    fun n i j => exists_log_of_isPrimitiveRoot_of_pow_eq_one (hpos n) (hζ n)
      ((hP n).1 _ _ (weil_torsion_tateMod_pow_nsmul_level_eq_zero (b i) n) (weil_torsion_tateMod_pow_nsmul_level_eq_zero (b j) n))
  choose R hR using hlog
  have hcmp : ∀ (i j : ι) (n : ℕ), (p : ℤ) ^ n ∣ (R (n + 1) i j : ℤ) - (R n i j : ℤ) := by
    intro i j n
    have h1 : ζ n ^ R (n + 1) i j = ζ n ^ R n i j := by
      rw [hR n i j, ← hcomp (b i) (b j) n, ← hR (n + 1) i j, ← hζs n, ← pow_mul, ← pow_mul,
        mul_comm]
    have h2 := (primitiveRoot_pow_eq_pow_iff_zmod₂ (hpos n) (hζ n) _ _).1 h1
    have h3 : (((R n i j : ℤ)) : ZMod (p ^ n)) = (((R (n + 1) i j : ℤ)) : ZMod (p ^ n)) := by
      rw [Int.cast_natCast, Int.cast_natCast, h2]
    have h4 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3
    rw [Nat.cast_pow] at h4
    exact h4
  choose Bz hBz using fun i j => exists_padicInt_toZModPow_eq_of_dvd_sub (fun n => (R n i j : ℤ)) (hcmp i j)
  refine ⟨Bz, fun x y n => ⟨(PadicInt.toZModPow n (φ x ⬝ᵥ (Bz *ᵥ φ y))).val, ?_, ?_⟩⟩
  · rw [mem_span_pow_iff_toZModPow_eq_zero, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  · have h1 : 1 ≤ p ^ n := hpos n
    rw [weil_tateMod_level_eq_sum_tateCoordMod φ hφ x n, weil_tateMod_level_eq_sum_tateCoordMod φ hφ y n,
      weil_torsionPairing_sum_sum_eq_pow h1 (hP n).1 (hP n).2.1 (hP n).2.2.1 (fun i => (b i).1 n)
        (fun i => weil_torsion_tateMod_pow_nsmul_level_eq_zero (b i) n) _ _ (ζ n) (R n) (fun i j => (hR n i j).symm)]
    refine (primitiveRoot_pow_eq_pow_iff_zmod₂ (hpos n) (hζ n) _ _).2 ?_
    rw [ZMod.natCast_zmod_val]
    have hR' : ∀ i j, ((R n i j : ℕ) : ZMod (p ^ n)) = PadicInt.toZModPow n (Bz i j) := by
      intro i j
      rw [hBz i j n, Int.cast_natCast]
    simp only [Nat.cast_sum, Nat.cast_mul, hR', WeilTateCoordMod, ZMod.natCast_zmod_val, dotProduct,
      Matrix.mulVec, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

end B2

end V
end PadicSections
