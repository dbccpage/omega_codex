import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.Statement

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

noncomputable section

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

theorem af1_step (ξ : WittVector p (PreTilt R p)) (hT : af1_NoPTorsion R p)
    (hξ : af1_IsKerGen R p ξ) (z : WittVector p (PreTilt R p)) (hz : fontaineTheta R p z = 0) :
    ∃ c z' : WittVector p (PreTilt R p),
      z = ξ * c + (p : WittVector p (PreTilt R p)) * z' ∧ fontaineTheta R p z' = 0 := by
  have h0 : PreTilt.coeff 0 (z.coeff 0) = 0 := by
    rw [← mk_fontaineTheta, hz, map_zero]
  obtain ⟨y, hy⟩ := hξ.2 _ h0
  have hmem : z - ξ * teichmuller p y ∈ Ideal.span {(p : WittVector p (PreTilt R p))} := by
    rw [mem_span_p_iff_coeff_zero_eq_zero, ← constantCoeff_apply, map_sub, map_mul,
      constantCoeff_apply, constantCoeff_apply, constantCoeff_apply, teichmuller_coeff_zero, hy,
      sub_self]
  obtain ⟨z', hz'⟩ := Ideal.mem_span_singleton'.mp hmem
  refine ⟨teichmuller p y, z', by linear_combination (-1 : WittVector p (PreTilt R p)) * hz', ?_⟩
  apply hT
  calc (p : R) * fontaineTheta R p z' = fontaineTheta R p (z' * p) := by
        rw [map_mul, map_natCast, mul_comm]
    _ = 0 := by rw [hz', map_sub, map_mul, hz, hξ.1, zero_mul, sub_zero]

theorem af1_KerTheta_thm : af1_KerTheta R p := by
  intro ξ hT hξ
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have step := fun z (hz : fontaineTheta R p z = 0) => af1_step R p ξ hT hξ z hz
    choose! C Z hCZ using step
    set zs : ℕ → WittVector p (PreTilt R p) := fun n => Z^[n] x with hzsdef
    have hzs : ∀ n, fontaineTheta R p (zs n) = 0 := by
      intro n
      induction n with
      | zero => simpa [zs] using hx
      | succ n ih =>
        simp only [zs, Function.iterate_succ_apply']
        exact (hCZ _ ih).2
    have hsucc : ∀ n, zs (n + 1) = Z (zs n) := by
      intro n; simp only [zs, Function.iterate_succ_apply']
    set S : ℕ → WittVector p (PreTilt R p) :=
      fun n => ∑ i ∈ Finset.range n, (p : WittVector p (PreTilt R p)) ^ i * C (zs i) with hSdef
    have hS : ∀ n, x = ξ * S n + (p : WittVector p (PreTilt R p)) ^ n * zs n := by
      intro n
      induction n with
      | zero => simp [S, zs]
      | succ n ih =>
        have h1 := (hCZ _ (hzs n)).1
        rw [hsucc]
        simp only [S, Finset.sum_range_succ] at ih ⊢
        linear_combination ih + (p : WittVector p (PreTilt R p)) ^ n * h1
    have hcompat : ∀ {m n : ℕ}, m ≤ n → S m ≡ S n
        [SMOD ((Ideal.span {(p : WittVector p (PreTilt R p))}) ^ m •
          (⊤ : Submodule (WittVector p (PreTilt R p)) (WittVector p (PreTilt R p))))] := by
      intro m n hmn
      simp only [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
      rw [Ideal.mem_span_singleton]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have : S m - S (m + k) = -∑ i ∈ Finset.range k,
          (p : WittVector p (PreTilt R p)) ^ (m + i) * C (zs (m + i)) := by
        simp only [S, Finset.sum_range_add]; ring
      rw [this, dvd_neg]
      exact Finset.dvd_sum fun i _ => Dvd.dvd.mul_right (pow_dvd_pow _ (Nat.le_add_right _ _)) _
    obtain ⟨L, hL⟩ := IsPrecomplete.prec inferInstance hcompat
    have hx0 : x - ξ * L = 0 := by
      refine IsHausdorff.haus (I := Ideal.span {(p : WittVector p (PreTilt R p))})
        inferInstance _ fun n => ?_
      have hn := hL n
      simp only [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, SModEq.sub_mem,
        sub_zero] at hn ⊢
      rw [Ideal.mem_span_singleton] at hn ⊢
      have : x - ξ * L = ξ * (S n - L) + (p : WittVector p (PreTilt R p)) ^ n * zs n := by
        rw [hS n]; ring
      rw [this]
      exact dvd_add (Dvd.dvd.mul_left hn _) (Dvd.intro _ rfl)
    exact Ideal.mem_span_singleton'.mpr ⟨L, by rw [mul_comm]; exact (sub_eq_zero.mp hx0).symm⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    exact hξ.1

theorem af1_QuotXi_thm : af1_QuotXi R p := by
  intro ξ hT hF hξ
  refine ⟨(Ideal.quotEquivOfEq (af1_KerTheta_thm R p ξ hT hξ).symm).trans
    (RingHom.quotientKerEquivOfSurjective (surjective_fontaineTheta hF)), fun a => ?_⟩
  rfl

end

end AbsoluteGrothendieck.GaussFields.H1
