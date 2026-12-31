import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.PairingMatrix

namespace PadicSections
namespace V

open B Matrix

section C

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} [hp : Fact p.Prime] {ι : Type}
  [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem padicInt_eq_of_rootOfUnity_pow_eq (ζ : ℕ → K) (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (z z' : ℤ_[p])
    (h : ∀ n, ∃ c c' : ℕ, ((c : ℤ_[p]) - z) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧
      ((c' : ℤ_[p]) - z') ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧ ζ n ^ c = ζ n ^ c') : z = z' := by
  apply padicInt_eq_of_forall_toZModPow_eq
  intro n
  obtain ⟨c, c', hc, hc', he⟩ := h n
  have h2 := (primitiveRoot_pow_eq_pow_iff_zmod₂ (pow_pos hp.out.pos n) (hζ n) c c').1 he
  rw [mem_span_pow_iff_toZModPow_eq_zero, map_sub, sub_eq_zero, map_natCast] at hc hc'
  rw [← hc, ← hc', h2]

theorem pairingMatrix_alternating (φ : TateMod K F p ≃+ (ι → ℤ_[p])) (ζ : ℕ → K)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (e : ℕ → PicardZero K F → PicardZero K F → K)
    (hP : ∀ n, WeilPairingProperties₂ (p ^ n) (e n))
    (hL : ∀ n (x y : PicardZero K F), (p ^ n) • x = 0 → (p ^ (n + 1)) • y = 0 →
      e (n + 1) x y = e n x (p • y)) (Bz : Matrix ι ι ℤ_[p])
    (hR : ∀ (x y : TateMod K F p) (n : ℕ), ∃ c : ℕ,
      ((c : ℤ_[p]) - φ x ⬝ᵥ (Bz *ᵥ φ y)) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧
      e n (x.1 n) (y.1 n) = ζ n ^ c) (v : ι → ℤ_[p]) : v ⬝ᵥ (Bz *ᵥ v) = 0 := by
  apply padicInt_eq_of_rootOfUnity_pow_eq ζ hζ
  intro n
  set x := φ.symm v with hx
  have tn : ∀ m, (p ^ m) • x.1 m = 0 := fun m => (x.2 m).1
  have cn : ∀ m, p • x.1 (m + 1) = x.1 m := fun m => (x.2 m).2
  have hN : p ^ (n + 1) ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  set w := e (n + 1) (x.1 (n + 1)) (x.1 (n + 1)) with hw
  have hwN : w ^ (p ^ (n + 1)) = 1 := (hP (n + 1)).1 _ _ (tn (n + 1)) (tn (n + 1))
  have hw0 : w ≠ 0 := fun h0 => by rw [h0, zero_pow hN] at hwN; exact zero_ne_one hwN
  have hw2 : w ^ 2 = 1 := by
    have hs : w = w⁻¹ := (hP (n + 1)).2.2.1 _ _ (tn (n + 1)) (tn (n + 1))
    rw [sq]
    conv_lhs => arg 2; rw [hs]
    exact mul_inv_cancel₀ hw0
  have hwp : w ^ p = 1 := by
    by_cases h2 : p = 2
    · rw [h2]; exact hw2
    · have hcop : Nat.Coprime 2 (p ^ (n + 1)) :=
        Nat.Coprime.pow_right (n + 1) ((Nat.coprime_primes Nat.prime_two hp.out).2 (Ne.symm h2))
      have h1 : w ^ Nat.gcd 2 (p ^ (n + 1)) = 1 := pow_gcd_eq_one.2 ⟨hw2, hwN⟩
      rw [hcop.gcd_eq_one, pow_one] at h1
      rw [h1, one_pow]
  have hdiag : e n (x.1 n) (x.1 n) = 1 := by
    calc e n (x.1 n) (x.1 n) = e n (x.1 n) (p • x.1 (n + 1)) := by rw [cn n]
      _ = e (n + 1) (x.1 n) (x.1 (n + 1)) := (hL n _ _ (tn n) (tn (n + 1))).symm
      _ = e (n + 1) (p • x.1 (n + 1)) (x.1 (n + 1)) := by rw [cn n]
      _ = w ^ p := weilPairing_nsmul_left₃ (hP (n + 1)) hN _ _ (tn (n + 1)) (tn (n + 1)) p
      _ = 1 := hwp
  obtain ⟨c, hc, hec⟩ := hR x x n
  rw [hx, AddEquiv.apply_symm_apply] at hc
  refine ⟨c, 0, hc, by simp, ?_⟩
  rw [← hec, pow_zero]
  exact hdiag

theorem pairingMatrix_mulVec_similitude (φ : TateMod K F p ≃+ (ι → ℤ_[p])) (ζ : ℕ → K)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (e : ℕ → PicardZero K F → PicardZero K F → K)
    (hP : ∀ n, WeilPairingProperties₂ (p ^ n) (e n)) (Bz : Matrix ι ι ℤ_[p])
    (hR : ∀ (x y : TateMod K F p) (n : ℕ), ∃ c : ℕ,
      ((c : ℤ_[p]) - φ x ⬝ᵥ (Bz *ᵥ φ y)) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧
      e n (x.1 n) (y.1 n) = ζ n ^ c)
    (s : ConstantPreservingAut₃ K F) (M : Matrix ι ι ℤ_[p]) (hM : ActsBy p φ s M) (τ : K ≃+* K)
    (hτ : ActsOnConstantsBy s τ) (u : ℤ_[p])
    (hu : ∀ n, ∃ c : ℕ, ((c : ℤ_[p]) - u) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧ τ (ζ n) = ζ n ^ c)
    (v w : ι → ℤ_[p]) : (M *ᵥ v) ⬝ᵥ (Bz *ᵥ (M *ᵥ w)) = u * (v ⬝ᵥ (Bz *ᵥ w)) := by
  apply padicInt_eq_of_rootOfUnity_pow_eq ζ hζ
  intro n
  set x := φ.symm v with hx
  set y := φ.symm w with hy
  obtain ⟨c1, hc1, he1⟩ := hR (TateMod.push p s x) (TateMod.push p s y) n
  obtain ⟨c2, hc2, he2⟩ := hR x y n
  obtain ⟨c, hc, hτc⟩ := hu n
  rw [hM, hM, hx, hy, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at hc1
  rw [hx, hy, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at hc2
  refine ⟨c1, c * c2, hc1, ?_, ?_⟩
  · rw [mem_span_pow_iff_toZModPow_eq_zero, map_sub, sub_eq_zero] at hc hc2 ⊢
    rw [Nat.cast_mul, map_mul, map_mul, hc, hc2]
  · rw [← he1, tateMod_push_apply, tateMod_push_apply,
      (hP n).2.2.2 placeDegreeAutInvariant_holds s τ hτ _ _ (x.2 n).1 (y.2 n).1, he2, map_pow, hτc,
      ← pow_mul]

theorem isUnit_det_pairingMatrix (φ : TateMod K F p ≃+ (ι → ℤ_[p])) (hφ : IsTateBasis p φ) (ζ : ℕ → K)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (e : ℕ → PicardZero K F → PicardZero K F → K)
    (hP : ∀ n, WeilPairingProperties₂ (p ^ n) (e n)) (Bz : Matrix ι ι ℤ_[p])
    (hR : ∀ (x y : TateMod K F p) (n : ℕ), ∃ c : ℕ,
      ((c : ℤ_[p]) - φ x ⬝ᵥ (Bz *ᵥ φ y)) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧
      e n (x.1 n) (y.1 n) = ζ n ^ c)
    (hsurj : ∀ a : PicardZero K F, (p ^ 1) • a = 0 → ∃ x : TateMod K F p, x.1 1 = a)
    (hperf : ∀ x : PicardZero K F, (p ^ 1) • x = 0 → x ≠ 0 → ∃ y : PicardZero K F, (p ^ 1) • y = 0 ∧ e 1 x y ≠ 1) :
    IsUnit Bz.det := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have key : ∀ z : ℤ_[p], PadicInt.toZMod z = 0 ↔ PadicInt.toZModPow 1 z = 0 := by
    intro z
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, ← mem_span_pow_iff_toZModPow_eq_zero,
      pow_one]
  by_contra hnu
  have hd : PadicInt.toZMod Bz.det = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact hnu
  rw [RingHom.map_det] at hd
  obtain ⟨a, ha0, ha⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hd
  set v : ι → ℤ_[p] := fun i => ((a i).val : ℤ_[p]) with hv
  have hva : ∀ i, PadicInt.toZMod (v i) = a i := fun i => by
    rw [hv, map_natCast, ZMod.natCast_zmod_val]
  set x := φ.symm v with hx
  have hx0 : x.1 1 ≠ 0 := by
    intro h0
    apply ha0
    funext i
    have h1 := (exists_eq_pow_mul_iff_toZModPow_eq_zero _ _).1 ((hφ x 1).1 h0 i)
    rw [hx, AddEquiv.apply_symm_apply, ← key, hva] at h1
    exact h1
  obtain ⟨y', hy', hne⟩ := hperf _ (x.2 1).1 hx0
  obtain ⟨y, rfl⟩ := hsurj y' hy'
  obtain ⟨c, hc, hec⟩ := hR x y 1
  apply hne
  rw [hec]
  have hz : PadicInt.toZMod (φ x ⬝ᵥ (Bz *ᵥ φ y)) = 0 := by
    rw [RingHom.map_dotProduct]
    have e1 : (PadicInt.toZMod ∘ φ x) = a := funext fun i => by
      simp only [Function.comp_apply, hx, AddEquiv.apply_symm_apply, hva]
    have e2 : (PadicInt.toZMod ∘ (Bz *ᵥ φ y)) = (Bz.map PadicInt.toZMod) *ᵥ (PadicInt.toZMod ∘ φ y) :=
      funext fun i => RingHom.map_mulVec _ _ _ i
    rw [e1, e2, Matrix.dotProduct_mulVec]
    change (a ᵥ* (PadicInt.toZMod).mapMatrix Bz) ⬝ᵥ _ = 0
    rw [ha, zero_dotProduct]
  rw [key] at hz
  rw [mem_span_pow_iff_toZModPow_eq_zero, map_sub, hz, sub_zero, map_natCast] at hc
  have hdv : p ^ 1 ∣ c := (ZMod.natCast_eq_zero_iff _ _).1 hc
  exact (hζ 1).pow_eq_one_iff_dvd c |>.2 hdv

end C

end V
end PadicSections
