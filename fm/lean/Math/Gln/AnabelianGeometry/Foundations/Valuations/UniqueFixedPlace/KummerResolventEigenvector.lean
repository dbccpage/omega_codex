import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.RootsOfUnityFixed

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem proPrimeKummerEigenvector_holds (r : ℕ) : ProPrimeKummerEigenvector E A r := by
  intro hAC hr hs z hz1 hz
  classical
  have hroots := isProPrimeElement_fixes_rootsOfUnity r hr hs z hz
  obtain ⟨ζ0, hζ⟩ := exists_isPrimitiveRoot_of_natCast_mul_eq_one (A := A) r hs
  have hζ0 : ζ0 ≠ 0 := hζ.ne_zero hr.ne_zero
  have hrA : (r : A) ≠ 0 := by
    intro h0; obtain ⟨s, hs⟩ := hs; rw [h0, zero_mul] at hs; exact zero_ne_one hs
  obtain ⟨x, hx⟩ : ∃ x : A, z x ≠ x := by
    by_contra h
    push Not at h
    exact hz1 (AlgEquiv.ext h)
  have hex : ∃ n : ℕ, (z ^ (r ^ n)) x = x := hz x
  have hn : (z ^ (r ^ Nat.find hex)) x = x := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h0; apply hx; have h2 := hn; rw [h0, pow_zero, pow_one] at h2; exact h2
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  set g := z ^ (r ^ m) with hgdef
  have hgx : g x ≠ x := Nat.find_min hex (by omega : m < Nat.find hex)
  have hgr : (g ^ r) x = x := by
    rw [hgdef, ← pow_mul, ← pow_succ]; rw [hm] at hn; exact hn
  have hzk : ∀ w : A, w ^ r = 1 → ∀ k : ℕ, (z ^ k) w = w := by
    intro w hw k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, hroots w hw, ih]
  have hgroot : ∀ w : A, w ^ r = 1 → g w = w := fun w hw => hzk w hw _
  have hroot_pow : ∀ a b : ℕ, ((ζ0 ^ a)⁻¹) ^ b = ((ζ0 ^ b)⁻¹) ^ a := by
    intro a b; rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hinvr : ∀ a : ℕ, ((ζ0 ^ a)⁻¹) ^ r = 1 := by
    intro a; rw [hroot_pow, hζ.pow_eq_one, inv_one, one_pow]
  let Y : ℕ → A := fun j => ∑ i ∈ Finset.range r, ((ζ0 ^ j)⁻¹) ^ i * (g ^ i) x
  have heig : ∀ j : ℕ, g (Y j) = ζ0 ^ j * Y j := by
    intro j
    set β := (ζ0 ^ j)⁻¹ with hβdef
    have hβr : β ^ r = 1 := hinvr j
    have hβ : g β = β := hgroot β hβr
    have hαβ : ζ0 ^ j * β = 1 := mul_inv_cancel₀ (pow_ne_zero _ hζ0)
    let f : ℕ → A := fun i => ζ0 ^ j * β ^ i * (g ^ i) x
    have hL : g (Y j) = ∑ i ∈ Finset.range r, f (i + 1) := by
      simp only [Y, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, map_pow, hβ, ← AlgEquiv.mul_apply, ← pow_succ']
      simp only [f]
      linear_combination (-(β ^ i * (g ^ (i + 1)) x)) * hαβ
    have hR : ζ0 ^ j * Y j = ∑ i ∈ Finset.range r, f i := by
      simp only [Y, f, Finset.mul_sum, mul_assoc, hβdef]
    have e1 := Finset.sum_range_succ' f r
    have e2 := Finset.sum_range_succ f r
    have hfr : f r = f 0 := by
      simp only [f]; rw [hβr, hgr, pow_zero, pow_zero, mul_one, AlgEquiv.one_apply]
    rw [hL, hR]
    rw [e2, hfr] at e1
    exact (add_right_cancel e1).symm
  have hsum : ∑ j ∈ Finset.range r, Y j = (r : A) * x := by
    simp only [Y]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi hi0
      have hi' : i < r := Finset.mem_range.1 hi
      simp_rw [hroot_pow _ i]
      have hne : (ζ0 ^ i)⁻¹ ≠ 1 := by
        rw [Ne, inv_eq_one]; exact hζ.pow_ne_one_of_pos_of_lt hi0 hi'
      rw [geom_sum_eq hne, hinvr i, sub_self, zero_div, zero_mul]
    · intro h0; exact absurd (Finset.mem_range.2 hr.pos) h0
  obtain ⟨j, hj1, hjr, hYj⟩ : ∃ j : ℕ, 0 < j ∧ j < r ∧ Y j ≠ 0 := by
    by_contra hc
    push Not at hc
    have hY0 : Y 0 = (r : A) * x := by
      rw [← hsum, Finset.sum_eq_single 0]
      · intro b hb hb0
        exact hc b (Nat.pos_of_ne_zero hb0) (Finset.mem_range.1 hb)
      · intro h0; exact absurd (Finset.mem_range.2 hr.pos) h0
    have h3 := heig 0
    rw [pow_zero, one_mul, hY0, map_mul, map_natCast] at h3
    exact hgx (mul_left_cancel₀ hrA h3)
  refine ⟨m, ζ0 ^ j, Y j, ?_, hζ.pow_ne_one_of_pos_of_lt hj1.ne' hjr, hroots, hYj, heig j⟩
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

end G
end PadicSections
