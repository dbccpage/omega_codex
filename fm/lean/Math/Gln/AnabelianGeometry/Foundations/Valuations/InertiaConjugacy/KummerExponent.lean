import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.KummerRatios

namespace PadicSections
namespace G

theorem inertiaKummerExponent_holds (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (r : ℕ) [Fact r.Prime] : InertiaKummerExponent p ka E A r := by
  intro hS hrp W hW τ t s ζ hI hK x hx
  obtain ⟨ht0, -, hsN⟩ := hK
  have : Fact p.Prime := ⟨hS.1⟩
  have : CharP ka p := hS.2.2.1
  have : CharP A p := charP_of_injective_ringHom
    (f := (algebraMap E A).comp (algebraMap ka E))
    ((algebraMap E A).injective.comp (algebraMap ka E).injective) p
  have hr : r.Prime := Fact.out
  have hvN : ∀ N : ℕ, W.valuation ((r ^ N : ℕ) : A) = 1 := valuation_natCast_prime_pow_eq_one W hr hrp
  have hfix : ∀ (N : ℕ) (z : A), z ^ (r ^ N) = 1 → ∀ g : GaloisClosureAutGroup E A, IsInertiaElement g W →
      g z = z := fun N z hz g hg =>
    inert_fix_root hg (pow_ne_zero _ hr.ne_zero) (hvN N) hz
  have hta : algebraMap E A t ≠ 0 := fun h =>
    ht0 ((map_eq_zero_iff _ (algebraMap E A).injective).mp h)
  have hs0 : ∀ N, s N ≠ 0 := by
    intro N h
    have := (hsN N).1
    rw [h, zero_pow (pow_ne_zero _ hr.ne_zero)] at this
    exact hta this.symm
  have hNZ : ∀ N : ℕ, NeZero (r ^ N) := fun N => ⟨pow_ne_zero _ hr.ne_zero⟩
  have hk : ∀ N : ℕ, ∃ k < r ^ N, x (s N) = ζ N ^ k * s N := fun N =>
    exists_apply_root_eq_primitiveRoot_pow_mul x (hsN N).1 (hs0 N) (hsN N).2.1
  choose k _ hkx using hk
  have hy : ∀ N : ℕ, s (N + 1) ^ (r ^ N * r) = algebraMap E A t := fun N => by
    rw [← pow_succ]; exact (hsN (N + 1)).1
  have hnr : ∀ N : ℕ, r ^ N * r ≠ 0 := fun N => by rw [← pow_succ]; exact pow_ne_zero _ hr.ne_zero
  have hζ : ∀ N : ℕ, ζ (N + 1) ^ r = ζ N := fun N =>
    kummer_ratio_pow_eq τ (hsN N).1 (hy N) (hs0 N) (hnr N) (fun z hz => hfix N z hz τ hI)
      (hsN N).2.2 (hsN (N + 1)).2.2
  have hkc : ∀ N : ℕ, ζ N ^ k (N + 1) = ζ N ^ k N := by
    intro N
    have e := kummer_ratio_pow_eq x (hsN N).1 (hy N) (hs0 N) (hnr N) (fun z hz => hfix N z hz x hx)
      (hkx N) (hkx (N + 1))
    rw [← pow_mul, mul_comm, pow_mul, hζ N] at e
    exact e
  have hzp : ∀ (N a b : ℕ), ζ N ^ a = ζ N ^ b → ((r : ℤ) ^ N) ∣ (a : ℤ) - b := by
    intro N a b h
    have h0 : ζ N ≠ 0 := (hsN N).2.1.ne_zero (pow_ne_zero _ hr.ne_zero)
    have e : ζ N ^ ((a : ℤ) - b) = 1 := by
      rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast, h, div_self (pow_ne_zero _ h0)]
    have := ((hsN N).2.1.zpow_eq_one_iff_dvd _).mp e
    exact_mod_cast this
  obtain ⟨L, hL⟩ := PadicSections.B.PLog.lim_exists (fun j => ((k (j + 1) : ℕ) : ℤ_[r])) (by
    intro j
    have e := map_dvd (Int.castRingHom ℤ_[r]) (hzp (j + 1) _ _ (hkc (j + 1)))
    simpa using e)
  refine ⟨L, fun N => ?_⟩
  rw [hkx N]
  congr 1
  cases N with
  | zero =>
    have h1 := (hsN 0).2.1
    rw [pow_zero, IsPrimitiveRoot.one_right_iff] at h1
    rw [h1, one_pow, one_pow]
  | succ n =>
    have h1 := hL n
    have h2 := Ideal.mem_span_singleton.mp (PadicInt.appr_spec (n + 1) L)
    have h3 : (r : ℤ_[r]) ^ (n + 1) ∣
        ((PadicInt.appr L (n + 1) : ℕ) : ℤ_[r]) - ((k (n + 1) : ℕ) : ℤ_[r]) := by
      have e := dvd_sub h1 h2
      have e2 : (L - ((k (n + 1) : ℕ) : ℤ_[r])) - (L - ((PadicInt.appr L (n + 1) : ℕ) : ℤ_[r])) =
          ((PadicInt.appr L (n + 1) : ℕ) : ℤ_[r]) - ((k (n + 1) : ℕ) : ℤ_[r]) := by ring
      rwa [e2] at e
    have hm : ((PadicInt.appr L (n + 1) : ℕ) : ℤ_[r]) - ((k (n + 1) : ℕ) : ℤ_[r]) ∈
        RingHom.ker (PadicInt.toZModPow (p := r) (n + 1)) := by
      rw [PadicInt.ker_toZModPow]; exact Ideal.mem_span_singleton.mpr h3
    rw [RingHom.mem_ker, map_sub, map_natCast, map_natCast, sub_eq_zero] at hm
    have h5 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hm
    have hp1 : ∀ a : ℕ, ζ (n + 1) ^ a = ζ (n + 1) ^ (a % r ^ (n + 1)) := fun a => by
      conv_lhs => rw [← Nat.div_add_mod a (r ^ (n + 1))]
      rw [pow_add, pow_mul, (hsN (n + 1)).2.1.pow_eq_one, one_pow, one_mul]
    rw [hp1 (k (n + 1)), hp1 (PadicInt.appr L (n + 1)), h5]

end G
end PadicSections
