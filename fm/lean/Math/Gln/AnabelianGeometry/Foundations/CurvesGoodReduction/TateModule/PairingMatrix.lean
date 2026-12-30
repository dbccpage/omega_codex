import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.EndomorphismMatrices
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements

namespace PadicSections
namespace V

open B Matrix

section Bil

variable {K F : Type} [Field K] [Field F] [Algebra K F] {N : ℕ} {e : PicardZero K F → PicardZero K F → K}

theorem weilPairing_zero_left (hP : WeilPairingProperties₂ N e) (hN : N ≠ 0) (y : PicardZero K F) (hy : N • y = 0) :
    e 0 y = 1 := by
  have h := hP.2.1 0 0 y (smul_zero _) (smul_zero _) hy
  rw [add_zero] at h
  have hne : e 0 y ≠ 0 := fun h0 => by
    have h1 := hP.1 0 y (smul_zero _) hy
    rw [h0, zero_pow hN] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (by rw [mul_one]; exact h.symm)

theorem weilPairing_nsmul_left₃ (hP : WeilPairingProperties₂ N e) (hN : N ≠ 0) (x y : PicardZero K F) (hx : N • x = 0)
    (hy : N • y = 0) (c : ℕ) : e (c • x) y = e x y ^ c := by
  induction c with
  | zero => rw [zero_nsmul, pow_zero, weilPairing_zero_left hP hN y hy]
  | succ c ih =>
    have hcx : N • (c • x) = 0 := by rw [smul_comm, hx, smul_zero]
    rw [succ_nsmul, hP.2.1 _ _ y hcx hx hy, ih, pow_succ]

theorem weilPairing_sum_left₂ (hP : WeilPairingProperties₂ N e) (hN : N ≠ 0) {ι : Type} (s : Finset ι)
    (c : ι → ℕ) (a : ι → PicardZero K F) (ha : ∀ i, N • a i = 0) (y : PicardZero K F) (hy : N • y = 0) :
    e (∑ i ∈ s, c i • a i) y = ∏ i ∈ s, e (a i) y ^ c i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, weilPairing_zero_left hP hN y hy]
  | insert j s hj ih =>
    have h1 : N • (c j • a j) = 0 := by rw [smul_comm, ha, smul_zero]
    have h2 : N • (∑ i ∈ s, c i • a i) = 0 := by
      rw [Finset.smul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ha, smul_zero]
    rw [Finset.sum_insert hj, Finset.prod_insert hj, hP.2.1 _ _ y h1 h2 hy, ih,
      weilPairing_nsmul_left₃ hP hN _ _ (ha j) hy]

theorem weilPairing_sum_right₂ (hP : WeilPairingProperties₂ N e) (hN : N ≠ 0) {ι : Type} (s : Finset ι)
    (d : ι → ℕ) (b : ι → PicardZero K F) (hb : ∀ i, N • b i = 0) (x : PicardZero K F) (hx : N • x = 0) :
    e x (∑ j ∈ s, d j • b j) = ∏ j ∈ s, e x (b j) ^ d j := by
  have h2 : N • (∑ j ∈ s, d j • b j) = 0 := by
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, hb, smul_zero]
  rw [hP.2.2.1 _ _ h2 hx, weilPairing_sum_left₂ hP hN s d b hb x hx, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← inv_pow, hP.2.2.1 _ _ (hb j) hx]

end Bil

section Main

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} [hp : Fact p.Prime] {ι : Type}
  [Fintype ι] [DecidableEq ι]

theorem tateMod_apply_eq_sum_basis (φ : TateMod K F p ≃+ (ι → ℤ_[p])) (hφ : IsTateBasis p φ)
    (x : TateMod K F p) (n : ℕ) :
    x.1 n = ∑ i, (PadicInt.toZModPow n (φ x i)).val • (φ.symm (Pi.single i 1)).1 n := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hw : (x - ∑ i, (PadicInt.toZModPow n (φ x i)).val • φ.symm (Pi.single i 1)).1 n = 0 := by
    apply (hφ _ n).2
    intro j
    apply (exists_eq_pow_mul_iff_toZModPow_eq_zero _ _).2
    rw [map_sub, map_sum]
    simp only [map_nsmul, AddEquiv.apply_symm_apply, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rw [nsmul_eq_mul, mul_one, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  change TateModLevelProj n (x - ∑ i, (PadicInt.toZModPow n (φ x i)).val • φ.symm (Pi.single i 1)) = 0
    at hw
  rw [map_sub, map_sum] at hw
  simp only [map_nsmul] at hw
  exact sub_eq_zero.1 hw

theorem exists_pairing_matrix_tate_basis (φ : TateMod K F p ≃+ (ι → ℤ_[p])) (hφ : IsTateBasis p φ) (ζ : ℕ → K)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hζc : ∀ n, ζ (n + 1) ^ p = ζ n)
    (e : ℕ → PicardZero K F → PicardZero K F → K) (hP : ∀ n, WeilPairingProperties₂ (p ^ n) (e n))
    (hL : ∀ n (x y : PicardZero K F), (p ^ n) • x = 0 → (p ^ (n + 1)) • y = 0 →
      e (n + 1) x y = e n x (p • y)) :
    ∃ Bz : Matrix ι ι ℤ_[p], ∀ (x y : TateMod K F p) (n : ℕ), ∃ c : ℕ,
      ((c : ℤ_[p]) - φ x ⬝ᵥ (Bz *ᵥ φ y)) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧
      e n (x.1 n) (y.1 n) = ζ n ^ c := by
  have hpos : ∀ n, 0 < p ^ n := fun n => pow_pos hp.out.pos n
  have ut : ∀ i n, (p ^ n) • (φ.symm (Pi.single i 1)).1 n = 0 :=
    fun i n => ((φ.symm (Pi.single i 1)).2 n).1
  have uc : ∀ i n, p • (φ.symm (Pi.single i 1)).1 (n + 1) = (φ.symm (Pi.single i 1)).1 n :=
    fun i n => ((φ.symm (Pi.single i 1)).2 n).2
  have ex : ∀ n i j, ∃ c : ℕ, ζ n ^ c =
      e n ((φ.symm (Pi.single i 1)).1 n) ((φ.symm (Pi.single j 1)).1 n) := fun n i j =>
    exists_log_of_isPrimitiveRoot_of_pow_eq_one (hpos n) (hζ n) ((hP n).1 _ _ (ut i n) (ut j n))
  choose b hb using ex
  have compat : ∀ n i j, ((b (n + 1) i j : ℕ) : ZMod (p ^ n)) = b n i j := by
    intro n i j
    apply (primitiveRoot_pow_eq_pow_iff_zmod₂ (hpos n) (hζ n) _ _).1
    rw [hb n i j, ← hζc n, ← pow_mul, mul_comm, pow_mul, hb (n + 1) i j,
      ← weilPairing_nsmul_left₃ (hP (n + 1)) (hpos (n + 1)).ne' _ _ (ut i (n + 1)) (ut j (n + 1)),
      uc i n, hL n _ _ (ut i n) (ut j (n + 1)), uc j n]
  have hf : ∀ i j n, (p : ℤ) ^ n ∣ ((b (n + 1) i j : ℕ) : ℤ) - ((b n i j : ℕ) : ℤ) := by
    intro i j n
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub ((b n i j : ℕ) : ℤ) ((b (n + 1) i j : ℕ) : ℤ)
      (p ^ n)).1 (by rw [Int.cast_natCast, Int.cast_natCast, compat n i j])
    simpa using h
  choose Bz hBz using fun i j => exists_padicInt_toZModPow_eq_of_dvd_sub (fun n => ((b n i j : ℕ) : ℤ)) (hf i j)
  refine ⟨Bz, fun x y n => ?_⟩
  have : NeZero (p ^ n) := ⟨(hpos n).ne'⟩
  have hS : ∀ c : ι → ℕ, (p ^ n) • (∑ j, c j • (φ.symm (Pi.single j 1)).1 n) = 0 := by
    intro c
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_comm, ut j n, smul_zero]
  refine ⟨∑ i, (∑ j, b n i j * (PadicInt.toZModPow n (φ y j)).val) *
    (PadicInt.toZModPow n (φ x i)).val, ?_, ?_⟩
  · rw [mem_span_pow_iff_toZModPow_eq_zero, map_sub, sub_eq_zero]
    simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, Nat.cast_sum, Nat.cast_mul,
      map_natCast, hBz, Int.cast_natCast, ZMod.natCast_zmod_val]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  · have inner : ∀ i, e n ((φ.symm (Pi.single i 1)).1 n)
        (∑ j, (PadicInt.toZModPow n (φ y j)).val • (φ.symm (Pi.single j 1)).1 n) =
          ζ n ^ (∑ j, b n i j * (PadicInt.toZModPow n (φ y j)).val) := by
      intro i
      rw [weilPairing_sum_right₂ (hP n) (hpos n).ne' _ _ _ (fun j => ut j n) _ (ut i n),
        ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← hb n i j, pow_mul]
    rw [tateMod_apply_eq_sum_basis φ hφ x n, tateMod_apply_eq_sum_basis φ hφ y n,
      weilPairing_sum_left₂ (hP n) (hpos n).ne' _ _ _ (fun i => ut i n) _ (hS _),
      ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [inner i, pow_mul]

end Main

end V
end PadicSections
