import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.GluingAtInfinity

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneLocalToGlobal
open NumberField IsDedekindDomain AbsoluteGrothendieck.DegreeOnePrimeRigidity WithZero AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
noncomputable section

variable {k : Type} [Field k] [NumberField k] {v : HeightOneSpectrum (𝓞 k)} {K : Type} [Field K] [Algebra k K]
  {w : Valuation K (WithZero (Multiplicative ℤ))}

theorem bezout_exists_eq_pow_mul_of_coprime {u s z : K} (hu : u ≠ 0) {a b : ℕ} (h : Nat.Coprime a b) (hs : u = s ^ a) (hz : u = z ^ b) :
    ∃ r : K, u = r ^ (a * b) := by
  refine ⟨z ^ Nat.gcdA a b * s ^ Nat.gcdB a b, ?_⟩
  have e := Nat.gcd_eq_gcd_ab a b
  rw [h.gcd_eq_one, Nat.cast_one] at e
  have e1 : (z ^ Nat.gcdA a b) ^ (a * b) = u ^ ((a : ℤ) * Nat.gcdA a b) := by
    rw [hz, ← zpow_natCast, ← zpow_natCast z b, ← zpow_mul, ← zpow_mul]; congr 1; push_cast; ring
  have e2 : (s ^ Nat.gcdB a b) ^ (a * b) = u ^ ((b : ℤ) * Nat.gcdB a b) := by
    rw [hs, ← zpow_natCast, ← zpow_natCast s a, ← zpow_mul, ← zpow_mul]; congr 1; push_cast; ring
  rw [mul_pow, e1, e2, ← zpow_add₀ hu, ← e, zpow_one]

theorem ex_one (hI : Imm v K w) {u : K} (hu : u ≠ 0)
    (H : ∀ a : ℕ, ∃ z : K, u = z ^ ((Ideal.absNorm v.asIdeal - 1) * Ideal.absNorm v.asIdeal ^ a)) : u = 1 := by
  set q := Ideal.absNorm v.asIdeal with hq
  have hq2 : 2 ≤ q := two_le_absNorm_asIdeal₂ v
  have hwu0 : w u ≠ 0 := (Valuation.ne_zero_iff w).2 hu
  have hl : log (w u) = 0 := by
    obtain ⟨z, hz⟩ := H (log (w u)).natAbs
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (((q - 1) * q ^ (log (w u)).natAbs : ℕ) : ℤ))
      ⟨log (w z), by rw [← nsmul_eq_mul, ← log_pow, ← map_pow, ← hz]⟩ ?_
    rw [Int.natAbs_natCast]
    exact lt_of_lt_of_le (Nat.lt_pow_self (by omega)) (Nat.le_mul_of_pos_left _ (by omega))
  have hwu : w u = 1 := withZero_eq_one_of_log_eq_zero hwu0 hl
  have hroot : ∀ (M : ℕ+) (z : K), u = z ^ (M : ℕ) → w z = 1 := by
    intro M z hz
    have hz0 : w z ≠ 0 := by
      rintro h; apply hwu0; rw [hz, map_pow, h, zero_pow M.ne_zero]
    have h2 : (M : ℕ) • log (w z) = 0 := by rw [← log_pow, ← map_pow, ← hz, hwu, log_one]
    refine withZero_eq_one_of_log_eq_zero hz0 ?_
    rw [nsmul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast M.ne_zero)
  have hb : ∀ a : ℕ, w (u - 1) ≤ exp (-((a : ℤ) + 1)) := by
    intro a
    obtain ⟨z, hz⟩ := H a
    have hwz := hroot ⟨(q - 1) * q ^ a, Nat.mul_pos (by omega) (pow_pos (by omega) a)⟩ z hz
    set s := z ^ (q - 1) with hsd
    have hs : w (s - 1) < 1 := fermat_valuation_pow_sub_one_lt_one hI hwz (by omega)
    have key : ∀ b : ℕ, w (s ^ q ^ b - 1) ≤ exp (-((b : ℤ) + 1)) := by
      intro b
      induction b with
      | zero => simpa using le_exp_neg_one_of_lt_one₂ hs
      | succ n ih =>
        have hlt : w (s ^ q ^ n - 1) < 1 :=
          lt_of_le_of_lt ih (by rw [← exp_zero (M := ℤ), exp_lt_exp]; omega)
        rw [pow_succ, pow_mul]
        calc _ ≤ w (s ^ q ^ n - 1) * exp (-1) := valuation_pow_absNorm_sub_one_le hI hlt
          _ ≤ exp (-((n : ℤ) + 1)) * exp (-1) := by gcongr
          _ = _ := by rw [← exp_add]; congr 1
    have e : u = s ^ q ^ a := by rw [hz, hsd, ← pow_mul]
    rw [e]; exact key a
  by_contra hne
  have h0 : w (u - 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_exp_neg_natCast_lt h0
  have := lt_of_lt_of_le hn (hb n)
  rw [exp_lt_exp] at this
  omega

theorem exactPointFromLevels_of_coprime : ExactPointFromLevels := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x d v p K _ _ w y hp hε hM hd hI hv ⟨hy, ε', e1, e2, e3⟩
  have hl : ∀ M : ℕ+, IsCyclotomicLevel p M → Line pr ε x K y M 1 := fun M h => by
    have h1 := levelGenusAndPoints_holds k E pr ε' m x K y e1 hM (GenusZeroProLGluing.co_full e2) M
    unfold Line at h1 ⊢
    rwa [e3 M h] at h1
  have hp0 : ∀ a : ℕ, 0 < p ^ a := fun a => pow_pos hp.pos a
  refine ⟨⟨hI, hy, fun M h => hl M (Or.inl (h.trans hv)), fun B => ⟨⟨p ^ B, hp0 B⟩, 1, Nat.lt_pow_self hp.one_lt,
    isUnit_one, hl _ (Or.inr ⟨B, rfl⟩)⟩⟩, fun z z0 hz j => ?_⟩
  by_cases hj : j = 0
  · subst hj; simp [uu, z0]
  have hj0 := Fin.pos_iff_ne_zero.2 hj
  obtain ⟨u, hu, he⟩ := hz 0 j hj0
  rw [z0, sub_zero] at hu
  rw [← hu]
  have hu0 : algebraMap k K (u : k) ≠ 0 := (map_ne_zero _).2 u.ne_zero
  have hne := mul_ne_zero (uu_ne_zero_of_injective hy hj0) (inv_ne_zero hu0)
  have key : ∀ M : ℕ+, IsCyclotomicLevel p M → ∃ V : K, uu y 0 j * (algebraMap k K (u : k))⁻¹ = V ^ (M : ℕ) := fun M h => by
    obtain ⟨V, hV⟩ := pt_ratio eigenbasisWeightCount_holds₂ hε hM hy hd j hj0 u he M (hl M h)
    exact ⟨V, by rw [hV, mul_comm, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]⟩
  have h2 := hp.two_le
  have h1 : uu y 0 j * (algebraMap k K (u : k))⁻¹ = 1 := ex_one hI hne fun a => by
    rw [hv]
    obtain ⟨s, hs⟩ := key ⟨p - 1, by omega⟩ (Or.inl (by simp only [PNat.mk_coe]; omega))
    obtain ⟨r, hr⟩ := key ⟨p ^ a, hp0 a⟩ (Or.inr ⟨a, rfl⟩)
    refine bezout_exists_eq_pow_mul_of_coprime hne (Nat.Coprime.pow_right a ?_) hs hr
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = n + 1 := ⟨p - 1, by omega⟩
    simp
  rwa [mul_inv_eq_one₀ hu0] at h1

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneLocalToGlobal
