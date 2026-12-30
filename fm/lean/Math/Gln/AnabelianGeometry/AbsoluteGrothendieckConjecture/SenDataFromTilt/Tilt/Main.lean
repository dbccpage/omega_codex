import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Tilt.RootsOfUnity

namespace AbsoluteGrothendieck.SenDataFromTilt.T1

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_tiltFieldSharp_add_sub_le (x y : TiltField p) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖tiltFieldSharp p (x + y) - tiltFieldSharp p x - tiltFieldSharp p y‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨a, rfl⟩ := exists_tiltIntegers_of_norm_tiltFieldSharp_le_one hx
  obtain ⟨b, rfl⟩ := exists_tiltIntegers_of_norm_tiltFieldSharp_le_one hy
  rw [← map_add, tiltFieldSharp_alg, tiltFieldSharp_alg, tiltFieldSharp_alg, ← padicComplex_norm_prime₄]
  exact untiltHom_add_sub a b

theorem exists_norm_tiltFieldSharp_sub_le (y : ℂ_[p]) (hy : ‖y‖ ≤ 1) :
    ∃ x : TiltField p, ‖x‖ ≤ 1 ∧ ‖tiltFieldSharp p x - y‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨a, ha⟩ := exists_untiltHom_eq_of_norm_le_one y hy
  refine ⟨tiltIntegersInclusion p a, ?_, ?_⟩
  · rw [tiltField_norm_eq_norm_untiltHom, ha]; exact hy
  · rw [tiltFieldSharp_alg, ha, sub_self, norm_zero]; positivity

theorem tiltFieldSharp_tiltIntegersEpsilon_pow (n : ℕ) : tiltFieldSharp p (tiltIntegersInclusion p (tiltIntegersEpsilon p n)) ^ (p ^ n) = 1 ∧
    (0 < n → tiltFieldSharp p (tiltIntegersInclusion p (tiltIntegersEpsilon p n)) ^ (p ^ (n - 1)) ≠ 1) := by
  rw [tiltFieldSharp_alg, tiltIntegersEpsilon_s0]
  refine ⟨compatibleRootOfUnity_pow p n, fun hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h := pow_prime_pow_eq_of_compatible_roots (r := fun k => compatibleRootOfUnity p (1 + k))
    (fun k => compatibleRootOfUnity_succ p (1 + k)) m
  simp only [add_zero] at h
  rw [Nat.add_comm 1 m] at h
  rw [h, compatibleRootOfUnity_one]
  exact (primitivePthRoot_prim p).ne_one hp.out.one_lt

variable (p)

def padicComplexPreTiltData : PreTiltData p (TiltField p) where
  isom := tiltField_norm_galois_smul
  orbit_cont := tiltField_continuous_orbit
  sharp := tiltFieldSharp p
  sharp_norm _ := rfl
  sharp_add := norm_tiltFieldSharp_add_sub_le
  sharp_equiv := tiltFieldSharp_smul
  sharp_lift := exists_norm_tiltFieldSharp_sub_le
  eps n := tiltIntegersInclusion p (tiltIntegersEpsilon p n)
  eps_pow n := by rw [← map_pow, tiltIntegersEpsilon_pow]
  eps_sharp := tiltFieldSharp_tiltIntegersEpsilon_pow
  eps_act σ n a ha := (smul_tiltIntegers_to_tiltField σ _).trans (by rw [tiltIntegersEpsilon_act p σ n a ha, map_pow])
  norm_eps_sub_one := norm_tiltIntegersEpsilon_sub_one p

theorem preTiltDataExists_holds : PreTiltDataExists p :=
  ⟨TiltField p, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨padicComplexPreTiltData p⟩⟩

end

end AbsoluteGrothendieck.SenDataFromTilt.T1
