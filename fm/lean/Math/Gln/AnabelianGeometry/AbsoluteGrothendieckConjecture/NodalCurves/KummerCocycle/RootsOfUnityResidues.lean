import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.ExponentCocycle

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (Qb p) K] {O : ValuationSubring K}

theorem exists_padic_exponent_of_congruent_system (hR : constantsSurjectOnResidue p O) {ε : ℕ → Qb p} (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε) {u : ℕ → K}
    (hu1 : ∀ m : ℕ, congruentToConstant O (u m ^ p ^ m) (1 : Qb p)) (hu2 : ∀ m : ℕ, congruentToConstant O (u (m + 1) ^ p / u m) (1 : Qb p)) :
    ∃ x : ℤ_[p], ∀ m : ℕ, congruentToConstant O (u m) (ε m ^ (PadicInt.toZModPow m x).val) := by
  have hp : p.Prime := Fact.out
  have hk := hR.1
  have hj : ∀ m : ℕ, ∃ j : ℕ, j < p ^ m ∧ congruentToConstant O (u m) (ε m ^ j) := by
    intro m
    obtain ⟨c, hc, hcu⟩ := exists_rootOfUnity_congruent_of_residue_surj hR (pow_ne_zero _ hp.ne_zero) (hu1 m)
    have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨j, hj, hje⟩ := (hε m).1.eq_pow_of_pow_eq_one hc
    exact ⟨j, hj, hje ▸ hcu⟩
  choose j hj hju using hj
  have hcomp : ∀ m : ℕ, ε m ^ j (m + 1) = ε m ^ j m := by
    intro m
    have hne : ε m ^ j m ≠ 0 := pow_ne_zero _ ((hε m).1.ne_zero (pow_ne_zero _ hp.ne_zero))
    have h2 := congruentToConstant_div hk hne (congruentToConstant_pow hk (hju (m + 1)) p) (hju m)
    have h3 := congruentToConstant_unique hk (hu2 m) h2
    rw [← pow_mul, mul_comm, pow_mul, (hε m).2] at h3
    exact (div_eq_one_iff_eq hne).1 h3.symm
  have hz : ∀ m : ℕ, ZMod.castHom (pow_dvd_pow p m.le_succ) (ZMod (p ^ m)) (j (m + 1) : ZMod (p ^ (m + 1))) =
      (j m : ZMod (p ^ m)) := by
    intro m
    have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rw [map_natCast]
    exact pow_eq_cast (hε m).1 (hcomp m)
  obtain ⟨x, hx⟩ := exists_padicInt_of_compatible_residues (fun m => (j m : ZMod (p ^ m))) hz
  refine ⟨x, fun m => ?_⟩
  rw [hx m, ZMod.val_natCast, Nat.mod_eq_of_lt (hj m)]
  exact hju m

omit [Fact p.Prime] in
theorem compatible_roots_pow_prime_pow {L : Type} [CommMonoid L] {ρ : ℕ → L} (hρ : ∀ m : ℕ, ρ (m + 1) ^ p = ρ m) (m : ℕ) :
    ρ m ^ (p ^ m) = ρ 0 := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, hρ, ih]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
