import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.TateModuleCoordinates

namespace PadicSections
namespace V

open B Matrix

section C

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} [hp : Fact p.Prime] {ι : Type}
  [Fintype ι] [DecidableEq ι]

theorem weilPairing_succ_pow_eq_on_tateMod [IsAlgClosed K] (hL : WeilPairingLevelCompat.{0}) (hF : IsFunField K F)
    (hpK : (p : K) ≠ 0) (e : ℕ → PicardZero K F → PicardZero K F → K) (hI : ∀ n, IsWeilPairingOfLevel (p ^ n) (e n))
    (hP : ∀ n, WeilPairingProperties₂ (p ^ n) (e n)) (x y : TateMod K F p) (n : ℕ) :
    e (n + 1) (x.1 (n + 1)) (y.1 (n + 1)) ^ p = e n (x.1 n) (y.1 n) := by
  have h1 : 1 ≤ p ^ (n + 1) := pow_pos hp.out.pos _
  rw [← weil_torsionPairing_nsmul_left h1 (hP (n + 1)).1 (hP (n + 1)).2.1 (weil_torsion_tateMod_pow_nsmul_level_eq_zero x (n + 1))
    (weil_torsion_tateMod_pow_nsmul_level_eq_zero y (n + 1)), (x.2 n).2]
  have hI' : IsWeilPairingOfLevel (p ^ n * p) (e (n + 1)) := by rw [← pow_succ]; exact hI (n + 1)
  have hy : (p ^ n * p) • y.1 (n + 1) = 0 := by rw [← pow_succ]; exact weil_torsion_tateMod_pow_nsmul_level_eq_zero y (n + 1)
  have hc : ((p ^ n * p : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_mul, Nat.cast_pow]; exact mul_ne_zero (pow_ne_zero _ hpK) hpK
  rw [hL K F hF (p ^ n) p (pow_pos hp.out.pos n) hp.out.pos hc (e n) (e (n + 1)) (hI n) hI'
    (x.1 n) (y.1 (n + 1)) (weil_torsion_tateMod_pow_nsmul_level_eq_zero x n) hy, (y.2 n).2]

omit hp [Fintype ι] [DecidableEq ι] in
theorem weil_exists_tateMod_lift_of_prime_torsion (hdiv : ∀ z : PicardZero K F, ∃ y : PicardZero K F, p • y = z) (y : PicardZero K F)
    (hy : p • y = 0) : ∃ t : TateMod K F p, t.1 1 = y := by
  let u : ℕ → PicardZero K F := fun n => Nat.rec y (fun _ z => Classical.choose (hdiv z)) n
  have hu : ∀ n, p • u (n + 1) = u n := fun n => Classical.choose_spec (hdiv (u n))
  let s : ℕ → PicardZero K F := fun n => Nat.rec (0 : PicardZero K F) (fun m _ => u m) n
  have hs : ∀ n, p • s (n + 1) = s n := by
    intro n
    cases n with
    | zero => exact hy
    | succ n => exact hu n
  have ht : ∀ n, (p ^ n) • s n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_nsmul, hs n, ih]
  exact ⟨⟨s, fun n => ⟨ht n, hs n⟩⟩, rfl⟩

theorem isUnit_det_weilPairing_matrix (φ : TateMod K F p ≃+ (ι → ℤ_[p])) (hφ : IsTateBasis p φ)
    (e₁ : PicardZero K F → PicardZero K F → K) (ζ₁ : K) (hζ₁ : IsPrimitiveRoot ζ₁ (p ^ 1))
    (Bz : Matrix ι ι ℤ_[p])
    (hB : ∀ x y : TateMod K F p, ∃ r : ℕ,
      ((r : ℤ_[p]) - φ x ⬝ᵥ (Bz *ᵥ φ y)) ∈ Ideal.span {(p : ℤ_[p]) ^ 1} ∧ e₁ (x.1 1) (y.1 1) = ζ₁ ^ r)
    (hperf : ∀ x : PicardZero K F, (p ^ 1) • x = 0 → x ≠ 0 → ∃ y : PicardZero K F, (p ^ 1) • y = 0 ∧ e₁ x y ≠ 1)
    (hlift : ∀ y : PicardZero K F, (p ^ 1) • y = 0 → ∃ t : TateMod K F p, t.1 1 = y) :
    IsUnit Bz.det := by
  by_contra hu
  have : Fact (p ^ 1).Prime := ⟨by rw [pow_one]; exact hp.out⟩
  set M : Matrix ι ι (ZMod (p ^ 1)) := Bz.map (PadicInt.toZModPow 1) with hM
  have hdet : M.det = 0 := by
    rw [hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have h1 : Bz.det ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal _).2 hu
    rw [PadicInt.maximalIdeal_eq_span_p, ← pow_one (p : ℤ_[p])] at h1
    exact (mem_span_pow_iff_toZModPow_eq_zero _ _).1 h1
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  set w : ι → ℤ_[p] := fun i => ((v i).val : ℤ_[p]) with hwdef
  have hw : ∀ i, PadicInt.toZModPow 1 (w i) = v i := fun i => by
    rw [hwdef, map_natCast, ZMod.natCast_zmod_val]
  set x : TateMod K F p := φ.symm w with hxdef
  have hφx : φ x = w := by rw [hxdef, AddEquiv.apply_symm_apply]
  have hx : x.1 1 ≠ 0 := by
    intro h
    apply hv0
    funext i
    have h2 := (exists_eq_pow_mul_iff_toZModPow_eq_zero _ _).1 ((hφ x 1).1 h i)
    rw [hφx, hw] at h2
    exact h2
  obtain ⟨y, hy, hne⟩ := hperf _ (weil_torsion_tateMod_pow_nsmul_level_eq_zero x 1) hx
  obtain ⟨t, rfl⟩ := hlift y hy
  obtain ⟨r, hr, he⟩ := hB x t
  apply hne
  rw [he]
  have hvj : ∀ j, ∑ i, v i * PadicInt.toZModPow 1 (Bz i j) = 0 := fun j => by
    have h3 := congrFun hv j
    simpa [Matrix.vecMul, dotProduct, hM] using h3
  have h0 : PadicInt.toZModPow 1 (φ x ⬝ᵥ (Bz *ᵥ φ t)) = 0 := by
    simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, hφx, hw, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h4 : ∑ i, v i * (PadicInt.toZModPow 1 (Bz i j) * PadicInt.toZModPow 1 (φ t j)) =
        (∑ i, v i * PadicInt.toZModPow 1 (Bz i j)) * PadicInt.toZModPow 1 (φ t j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h4, hvj, zero_mul]
  have h5 := (mem_span_pow_iff_toZModPow_eq_zero _ _).1 hr
  rw [map_sub, map_natCast, h0, sub_zero, ZMod.natCast_eq_zero_iff] at h5
  exact (hζ₁.pow_eq_one_iff_dvd r).2 h5

end C

end V
end PadicSections
