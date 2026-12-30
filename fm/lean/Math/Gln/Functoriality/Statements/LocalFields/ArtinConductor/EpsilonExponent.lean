import Gln.Functoriality.Statements.LocalFields.ArtinConductor.Defs
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor.EpsilonExponentProperties₃
variable (x : Pt)
theorem isEpsZ : IsEps deligneEpsilon := E.isEps ClassFieldsTheory.deligne41
theorem goodPsi_psi₂ : GoodPsi x (psi x) := (LocalCoefficients.Loc.WeilGroupRankOne.psi.std x).2
theorem isAddHaarMeasure_selfDual : (sd x (psi x)).IsAddHaarMeasure := (LocalCoefficients.Loc.WeilGroupRankOne.psi.sd x _ (goodPsi_psi₂ x)).1
theorem q_gt : 1 < x.q := (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi x).2.2.1
theorem q_pos : (0 : ℝ) < x.q := by have := q_gt x; positivity
theorem residueCard_cast_ne_zero₈ : (x.q : ℂ) ≠ 0 := by have := q_gt x; exact_mod_cast (by omega : x.q ≠ 0)
theorem isCharacter_mul_norm_power {n θ} (h : IsCh x.k x.P n θ) (s : ℂ) : IsCh x.k x.P n (θ * nrm x.k x.P s) :=
  ((isWeilCharacter_iff.1 h).tw LocalCoefficients.Loc.WeilGroupRankOne.weil (z := s) False.elim).isWeilCharacter₂
theorem mul_nrm_zero (θ : G → ℂ) : θ * nrm x.k x.P 0 = θ := by
  funext g; simp
theorem nrm_addZ (a b : ℂ) : nrm x.k x.P (a + b) = nrm x.k x.P a * nrm x.k x.P b := by
  funext g
  simp only [nrm, Pi.mul_apply]
  rw [← Complex.cpow_add _ _ (residueCard_cast_ne_zero₈ x)]
  congr 1; ring
theorem cpow_real (r : ℝ) (z : ℂ) : (x.q : ℂ) ^ ((r : ℂ) * z) = ((((x.q : ℝ) ^ r : ℝ)) : ℂ) ^ z := by
  rw [← Complex.ofReal_natCast, Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _)]
theorem epsilonExponent_unique₂ {θ : G → ℂ} {m m' : ℝ} (h : HasEpsilonExponent₅ x θ m) (h' : HasEpsilonExponent₅ x θ m') : m = m' := by
  obtain ⟨c, c0, e⟩ := h
  obtain ⟨c', -, e'⟩ := h'
  have e0 : c = c' := by simpa using (e 0).symm.trans (e' 0)
  subst e0
  have e1 := mul_left_cancel₀ c0 ((e 1).symm.trans (e' 1))
  have r : ∀ t : ℝ, (x.q : ℂ) ^ (-((t : ℂ) * 1)) = (((x.q : ℝ) ^ (-t) : ℝ) : ℂ) := fun t => by
    have := cpow_real x (-t) 1
    rw [Complex.cpow_one] at this
    rw [← this]; congr 1; push_cast; ring
  rw [r, r] at e1
  have e2 := Complex.ofReal_injective e1
  have := (Real.strictMono_rpow_of_base_gt_one (by exact_mod_cast q_gt x : (1 : ℝ) < x.q)).injective e2
  linarith
theorem epsilonExponent_add₂ {n n' : ℕ} {θ θ' : G → ℂ} {m m' : ℝ} (a : IsCh x.k x.P n θ) (a' : IsCh x.k x.P n' θ')
    (h : HasEpsilonExponent₅ x θ m) (h' : HasEpsilonExponent₅ x θ' m') : HasEpsilonExponent₅ x (θ + θ') (m + m') := by
  obtain ⟨c, c0, e⟩ := h
  obtain ⟨c', c0', e'⟩ := h'
  refine ⟨c * c', mul_ne_zero c0 c0', fun s => ?_⟩
  rw [add_mul, isEpsZ.add x _ _ n n' _ _ (goodPsi_psi₂ x) (isAddHaarMeasure_selfDual x) (isCharacter_mul_norm_power x a s) (isCharacter_mul_norm_power x a' s), e, e']
  rw [show -(((m + m' : ℝ) : ℂ) * s) = -((m : ℂ) * s) + -((m' : ℂ) * s) by push_cast; ring,
    Complex.cpow_add _ _ (residueCard_cast_ne_zero₈ x)]
  ring
theorem exists_epsilonExponent₂ {n : ℕ} {θ : G → ℂ} (a : IsCh x.k x.P n θ) : ∃ m, HasEpsilonExponent₅ x θ m := by
  obtain ⟨A, a0, hA⟩ := (E.eps' ClassFieldsTheory.deligne41 LocalCoefficients.Loc.WeilGroupRankOne.rc LocalCoefficients.Loc.WeilGroupRankOne.psi trGood).shape x _ _ n θ (goodPsi_psi₂ x) (isAddHaarMeasure_selfDual x) a
  have l0 : 0 < Real.log x.q := Real.log_pos (by exact_mod_cast q_gt x)
  refine ⟨-(Real.log A / Real.log x.q), _, isEpsZ.ne x _ _ n θ (goodPsi_psi₂ x) (isAddHaarMeasure_selfDual x) a, fun s => ?_⟩
  have eA : A = (x.q : ℝ) ^ (Real.log A / Real.log x.q) := by
    rw [Real.rpow_def_of_pos (q_pos x), mul_div_cancel₀ _ l0.ne', Real.exp_log a0]
  rw [hA, show -(((-(Real.log A / Real.log x.q) : ℝ) : ℂ) * s) = ((Real.log A / Real.log x.q : ℝ) : ℂ) * s by
    push_cast; ring, cpow_real, ← eA]
theorem epsilonExponent_mul_norm {θ : G → ℂ} {m : ℝ} (z : ℂ) (h : HasEpsilonExponent₅ x θ m) : HasEpsilonExponent₅ x (θ * nrm x.k x.P z) m := by
  obtain ⟨c, c0, e⟩ := h
  refine ⟨c * (x.q : ℂ) ^ (-((m : ℂ) * z)), mul_ne_zero c0 fun e =>
    residueCard_cast_ne_zero₈ x ((Complex.cpow_eq_zero_iff _ _).1 e).1, fun s => ?_⟩
  rw [mul_assoc, ← nrm_addZ, e, show -((m : ℂ) * (z + s)) = -((m : ℂ) * z) + -((m : ℂ) * s) by ring,
    Complex.cpow_add _ _ (residueCard_cast_ne_zero₈ x)]
  ring
variable {x}
theorem epsilonExponent_induced₂ {y : Pt} {n : ℕ} {θ : G → ℂ} {m : ℝ} {f : ℕ} (l : x.IsLocalExtension y) (hf : y.q = x.q ^ f)
    (a : IsCh y.k y.P n θ) (h : HasEpsilonExponent₅ y θ m) : HasEpsilonExponent₅ x (induceCharacter x.W y.W θ) (f * m) := by
  obtain ⟨c, c0, e⟩ := h
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  refine ⟨_, isEpsZ.ne x _ _ _ _ (goodPsi_psi₂ x) (isAddHaarMeasure_selfDual x) ((isWeilCharacter_iff.1 a).ind W l).isWeilCharacter₂, fun s => ?_⟩
  have e1 := isEpsZ.ind x y (psi x) (psi y) (sd x (psi x)) (sd y (psi y)) n (θ * nrm y.k y.P s) θ l (goodPsi_psi₂ x)
    (LocalCoefficients.Loc.WeilGroupRankOne.psi.tr x y l) (isAddHaarMeasure_selfDual x) (isAddHaarMeasure_selfDual y) (isCharacter_mul_norm_power y a s) a
  have e0 : deligneEpsilon y (psi y) (sd y (psi y)) θ = c := by
    have := e 0
    rw [mul_nrm_zero] at this
    simpa using this
  have eq : (y.q : ℂ) ^ (-((m : ℂ) * s)) = (x.q : ℂ) ^ (-(((f * m : ℝ) : ℂ) * s)) := by
    rw [show -(((f * m : ℝ) : ℂ) * s) = ((f : ℝ) : ℂ) * (-((m : ℂ) * s)) by push_cast; ring, cpow_real,
      Real.rpow_natCast, hf]
    push_cast
    rfl
  rw [E.induceCharacter_mul_norm l a, e s, e0, eq] at e1
  exact mul_right_cancel₀ c0 (by linear_combination e1)
variable (x)
theorem epsilonExponent_weilCharacter (χ : x.Kˣ →* ℂˣ) (h : Continuous χ) : HasEpsilonExponent₅ x (chQ x χ) ((cond x χ : ℝ) + (nPsi x (psi x) : ℝ)) := by
  have D := isEpsZ
  have R := LocalCoefficients.Loc.WeilGroupRankOne.rc
  have t0 := D.ne x _ _ 1 (chQ x χ) (goodPsi_psi₂ x) (isAddHaarMeasure_selfDual x) ((R.ch1 x _).2 ⟨χ, h, rfl⟩)
  rw [D.one x _ _ χ (goodPsi_psi₂ x) (isAddHaarMeasure_selfDual x) h] at t0
  refine ⟨_, t0, fun s => ?_⟩
  rw [← E.character_mul_normQuasicharacter R, D.one x _ _ _ (goodPsi_psi₂ x) (isAddHaarMeasure_selfDual x) (h.mul (E.continuous_normQuasicharacter s)), E.tate_mul_normQuasicharacter]
  congr 1
  rw [show -((((cond x χ : ℝ) + (nPsi x (psi x) : ℝ) : ℝ) : ℂ) * s) =
    ((-((cond x χ : ℝ) + (nPsi x (psi x) : ℝ)) : ℝ) : ℂ) * s by push_cast; ring, cpow_real, ← Real.rpow_intCast]
  push_cast
  rfl
end WeilDeligneDictionary.EpsilonArtinConductor.EpsilonExponentProperties₃
namespace WeilDeligneDictionary.EpsilonArtinConductor
theorem epsF : EpsilonExponentProperties₂ where
  uniq x _ _ _ h h' := EpsilonExponentProperties₃.epsilonExponent_unique₂ x h h'
  add x _ _ _ _ _ _ a a' h h' := EpsilonExponentProperties₃.epsilonExponent_add₂ x a a' h h'
  exi x _ _ a := EpsilonExponentProperties₃.exists_epsilonExponent₂ x a
  twist x _ _ z h := EpsilonExponentProperties₃.epsilonExponent_mul_norm x z h
  ind _ _ _ _ _ _ l hf a h := EpsilonExponentProperties₃.epsilonExponent_induced₂ l hf a h
  one x χ h := EpsilonExponentProperties₃.epsilonExponent_weilCharacter x χ h
end WeilDeligneDictionary.EpsilonArtinConductor
