import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.RootsOfUnityResidues

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (Qb p) K] {O : ValuationSubring K}

theorem exists_padic_exponent_uniformiser_change (hR : constantsSurjectOnResidue p O) {ε : ℕ → Qb p} (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε) {s s' : K} (hs0 : s ≠ 0)
    (hs0' : s' ≠ 0) {r r' : ℕ → K} (hr : IsCompatiblePPowerRootsModOneUnits p O s r) (hr' : IsCompatiblePPowerRootsModOneUnits p O s' r') {ρ : ℕ → Qb p}
    (hρ : ∀ m : ℕ, ρ (m + 1) ^ p = ρ m) (hρ0 : ρ 0 ≠ 0) (hss : congruentToConstant O (s' / s) (ρ 0)) :
    ∃ a : ℤ_[p], ∀ m : ℕ,
      congruentToConstant O (r' m / (r m * algebraMap (Qb p) K (ρ m))) (ε m ^ (PadicInt.toZModPow m a).val) := by
  have hp : p.Prime := Fact.out
  have hk := hR.1
  have hρm : ∀ m, ρ m ≠ 0 := fun m h => hρ0 (by rw [← compatible_roots_pow_prime_pow hρ m, h, zero_pow (pow_ne_zero _ hp.ne_zero)])
  have hA : ∀ m, algebraMap (Qb p) K (ρ m) ≠ 0 := fun m => (map_ne_zero _).2 (hρm m)
  refine exists_padic_exponent_of_congruent_system hR hε (fun m => ?_) (fun m => ?_)
  · obtain ⟨hr0, hr1, -⟩ := hr m
    obtain ⟨hr0', hr1', -⟩ := hr' m
    have e : (r' m / (r m * algebraMap (Qb p) K (ρ m))) ^ p ^ m =
        (r' m ^ p ^ m / s') / (r m ^ p ^ m / s) * ((s' / s) / algebraMap (Qb p) K (ρ 0)) := by
      rw [← compatible_roots_pow_prime_pow hρ m, map_pow, div_pow, mul_pow]
      have := hA m
      field_simp
    rw [e]
    have h1 := congruentToConstant_mul hk (congruentToConstant_div hk one_ne_zero hr1' hr1) (congruentToConstant_div hk hρ0 hss (eq_cst (ρ 0)))
    rwa [div_one, div_self hρ0, mul_one] at h1
  · obtain ⟨hr0, -, hq⟩ := hr m
    obtain ⟨hr0', -, hq'⟩ := hr' m
    obtain ⟨hr0s, -, -⟩ := hr (m + 1)
    obtain ⟨hr0s', -, -⟩ := hr' (m + 1)
    have e : (r' (m + 1) / (r (m + 1) * algebraMap (Qb p) K (ρ (m + 1)))) ^ p /
        (r' m / (r m * algebraMap (Qb p) K (ρ m))) = (r' (m + 1) ^ p / r' m) / (r (m + 1) ^ p / r m) := by
      rw [← hρ m, map_pow, div_pow, mul_pow]
      have := hA (m + 1)
      field_simp
    rw [e]
    have h1 := congruentToConstant_div hk one_ne_zero hq' hq
    rwa [div_one] at h1

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
