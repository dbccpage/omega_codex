import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.RatioResidues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Defs

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (Qb p) K] {O : ValuationSubring K}

variable (p) in
def IsCompatiblePPowerRootsModOneUnits (O : ValuationSubring K) (s : K) (r : ℕ → K) : Prop :=
  ∀ m : ℕ, r m ≠ 0 ∧ congruentToConstant O (r m ^ p ^ m / s) (1 : Qb p) ∧ congruentToConstant O (r (m + 1) ^ p / r m) (1 : Qb p)

theorem exp_m (hR : constantsSurjectOnResidue p O) {T : K ≃+* K} {σ : padicAbsGaloisGroup p} (hT : preservesValuationOver p O T σ) {ε : ℕ → Qb p}
    (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε) {s : K} (hs0 : s ≠ 0) (hs : T s = s) {r : ℕ → K} (hr : IsCompatiblePPowerRootsModOneUnits p O s r) (m : ℕ) :
    ∃ j : ℕ, j < p ^ m ∧ congruentToConstant O (T (r m) / r m) (ε m ^ j) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hr0, hr1, -⟩ := hr m
  have h1 : congruentToConstant O ((T (r m) / r m) ^ p ^ m) (1 : Qb p) := by
    have e : (T (r m) / r m) ^ p ^ m = T (r m ^ p ^ m / s) / (r m ^ p ^ m / s) := by
      rw [map_div₀, map_pow, hs, div_pow, div_div_div_cancel_right₀ hs0]
    rw [e]
    have := congruentToConstant_div hR.1 one_ne_zero (congruentToConstant_one_map hT hr1) hr1
    rwa [div_one] at this
  obtain ⟨c, hc, hcu⟩ := exists_rootOfUnity_congruent_of_residue_surj hR (pow_ne_zero _ hp.ne_zero) h1
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨j, hj, hje⟩ := (hε m).1.eq_pow_of_pow_eq_one hc
  exact ⟨j, hj, hje ▸ hcu⟩

theorem exists_padic_exponent_root_ratio (hR : constantsSurjectOnResidue p O) {T : K ≃+* K} {σ : padicAbsGaloisGroup p} (hT : preservesValuationOver p O T σ) {ε : ℕ → Qb p}
    (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε) {s : K} (hs0 : s ≠ 0) (hs : T s = s) {r : ℕ → K} (hr : IsCompatiblePPowerRootsModOneUnits p O s r) :
    ∃ x : ℤ_[p], ∀ m : ℕ, congruentToConstant O (T (r m) / r m) (ε m ^ (PadicInt.toZModPow m x).val) := by
  have hp : p.Prime := Fact.out
  have hk := hR.1
  choose j hj hju using exp_m hR hT hε hs0 hs hr
  have hcomp : ∀ m : ℕ, ε m ^ j (m + 1) = ε m ^ j m := by
    intro m
    obtain ⟨hr0, -, hq⟩ := hr m
    obtain ⟨hr0', -, -⟩ := hr (m + 1)
    have h1 := congruentToConstant_div hk one_ne_zero (congruentToConstant_one_map hT hq) hq
    rw [div_one] at h1
    have e : T (r (m + 1) ^ p / r m) / (r (m + 1) ^ p / r m) =
        (T (r (m + 1)) / r (m + 1)) ^ p / (T (r m) / r m) := by
      rw [map_div₀, map_pow, div_pow]
      field_simp
    rw [e] at h1
    have hne : ε m ^ j m ≠ 0 := pow_ne_zero _ ((hε m).1.ne_zero (pow_ne_zero _ hp.ne_zero))
    have h2 := congruentToConstant_div hk hne (congruentToConstant_pow hk (hju (m + 1)) p) (hju m)
    have h3 := congruentToConstant_unique hk h1 h2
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

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
