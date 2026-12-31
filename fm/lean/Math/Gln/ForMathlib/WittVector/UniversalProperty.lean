import Gln.ForMathlib.Compatibility02.Lemmas
later_mathlib

theorem MonoidHom.exists_ringHom_of_add_eq_one {K Q : Type*} [Field K] [Infinite K] [CommRing Q]
    (f : Kˣ →* Q) (one : ∀ s t : Kˣ, (s + t : K) = 1 → f s + f t = 1) :
    ∃ φ : K →+* Q, ∀ t : Kˣ, φ t = f t := by
  classical
  let φ := MulChar.ofUnitHom f.toHomUnits
  have units (t : Kˣ) : φ t = f t := MulChar.ofUnitHom_coe _ t
  have add {a b} (ne : a + b ≠ 0) : φ (a + b) = φ a + φ b := by
    obtain rfl | ha := eq_or_ne a 0
    · simp [φ.map_zero]
    obtain rfl | hb := eq_or_ne b 0
    · simp [φ.map_zero]
    have scaled : φ (a / (a + b)) + φ (b / (a + b)) = 1 := by
      simpa [← units] using one (.mk0 _ (div_ne_zero ha ne)) (.mk0 _ (div_ne_zero hb ne))
        (by simp [← add_div, ne])
    simpa [mul_add, ← map_mul, mul_div_cancel₀ _ ne] using congr(φ (a + b) * $scaled).symm
  refine ⟨.mk' φ.toMonoidHom fun a b => ?_, units⟩
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({-a, -(a + b)} : Finset K)
  have shifted := calc φ c + φ (a + b)
    _ = φ (c + a + b) := by rw [add_assoc, add (a := c) (by grind)]
    _ = φ c + (φ a + φ b) := by rw [add (by grind), add (by grind), add_assoc]
  exact add_left_cancel shifted

namespace WittVector

variable {p n : ℕ} [Fact p.Prime]

theorem exists_ringHom_teichmuller_mk {A : Type*} [CommRing A] (torsion : (p : A) ^ n = 0) :
    ∃ ghost : WittVector p (A ⧸ Ideal.span {(p : A)}) →+* A,
      ∀ a, ghost (teichmuller p (Ideal.Quotient.mk _ a)) = a ^ p ^ n := by
  have vanishes (a) (mem : a ∈ Ideal.span {(p : A)} ^ (n + 1)) : RingHom.id A a = 0 := by
    simpa [Ideal.span_singleton_pow, pow_succ (p : A), torsion] using mem
  exact ⟨(Ideal.Quotient.lift _ (.id A) vanishes).comp (ghostComponentModPPow n),
    by simp [← map_teichmuller]⟩

open scoped IsMulCommutative in
theorem exists_ringHom_teichmuller {K E : Type*} [Field K] [CharP K p] [PerfectRing K p]
    [Infinite K] [Ring E] (torsion : (p : E) ^ n = 0)
    (f : Kˣ →* E) (one : ∀ s t : Kˣ, (s + t : K) = 1 → (f s + f t - 1) ^ n = 0) :
    ∃ θ : WittVector p K →+* E, ∀ t : Kˣ, θ (teichmuller p t) = f t := by
  let A := Subring.closure (.range f)
  have : IsMulCommutative A := Subring.isMulCommutative_closure <| by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ -
    exact (Commute.all s t).map f
  let g : Kˣ →* A := f.codRestrict _ fun t => Subring.subset_closure ⟨t, rfl⟩
  let π := Ideal.Quotient.mk (.span {(p : A)})
  let q := p ^ n
  have power (a b : A) : π ((a + b) ^ q) = π (a ^ q) + π (b ^ q) := by
    simp [q, π, add_pow_prime_pow_eq (Fact.out : p.Prime) a b n, -map_natCast]
  obtain ⟨φ, units⟩ : ∃ φ : K →+* _, ∀ t : Kˣ, φ t = π (g t ^ q) :=
    (π.toMonoidHom.comp (g ^ q)).exists_ringHom_of_add_eq_one fun s t sum => by
      have nilpotent : (g s + g t - 1) ^ q = 0 := pow_eq_zero_of_le
        (n.lt_pow_self (Fact.out : p.Prime).one_lt).le (Subtype.ext (one s t sum))
      simpa [nilpotent, power, -map_pow] using power (g s + g t - 1) 1
  obtain ⟨ghost, value⟩ := exists_ringHom_teichmuller_mk (A := A) (Subtype.ext torsion)
  let root := (iterateFrobeniusEquiv K p (n + n)).symm
  refine ⟨(A.subtype.comp ghost).comp (map (φ.comp root)), fun t => ?_⟩
  let s : Kˣ := .map root t
  have root_pow : (s ^ q) ^ q = t := by
    rw [← pow_mul, ← pow_add]
    exact Units.ext (root.symm_apply_apply t)
  calc _ = (ghost (teichmuller p (φ s)) : E) := by simp [s]
    _ = g ((s ^ q) ^ q) := by rw [units, value, map_pow g, map_pow g]
    _ = f t := congrArg f root_pow

end WittVector
