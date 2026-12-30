import Gln.GaussianModel.AbcAndZeta.Lift.FullNorm.ShearSwap
import Gln.GaussianModel.AbcAndZeta.Lift.FullNorm.Rules
import Gln.ForMathlib.Polynomial.ProjectiveLine.FourNodes
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Tree.FamilyFibre
later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone ModP Filter ParabolicBundle
  LimitBundleFiltration Finset FiltrationCone.LocalFrame DigitProfile
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

namespace FiltrationCone

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

theorem InterpolationProblem.HasFullContact.le_inner_harderNarasimhanFibre {𝒞 : InterpolationProblem A}
    {r : ℝ≥0} (exact : 𝒞.HasFullContact r) {I : 𝓞 F}
    (sq_eq : (I : F) ^ 2 = -1) (m : ℕ) {z u : Fin 4 → A} {c b : Fin 4 → ℝ}
    (tests : ∀ v, 𝒞.IsCondition (fourMarkedPoints _ v) (z v) (c v))
    (seen : ∀ v (s : 𝓞 F), b v ≤ ⟪𝒞.fibre s, u v⟫) :
    ∑ v, ((2 * m + 1) * c v + b v) - (4 * m + 1) * 𝒞.degree ≤
      ⟪𝒞.fibre I,
      harderNarasimhanFibre (fourMarkedPoints F) (fun v => (2 * m + 1 : ℝ≥0) • z v ∔ u v) (I : F)⟫ := by
  classical
  obtain ⟨γ, nodes, centre⟩ := exists_smul_fourthRoots sq_eq
  rw [← centre, ← harderNarasimhanFibre_mobius _ _ _ γ nodes]
  set ν := fourthRoots sq_eq
  set y := fun v => (2 * m + 1 : ℝ≥0) • z v ∔ u v
  obtain ⟨φ, degree_le, fixes, value⟩ := RationalMap.exists_fixes_fourthRoots F m
  let κ (v) := localParabolicDegree (fourMarkedPoints F v) (z v) 𝒞.solution
  have tested : 𝒞.solution.DegreeLE (∑ v, κ v - (∑ v, c v - 𝒞.degree)) := by
    simpa only [map_fourMarkedPoints] using exact.degreeLE_solution tests
      (fourMarkedPoints _).injective
  have untested : 𝒞.solution.DegreeLE 𝒞.degree := by
    simpa using exact.degreeLE_solution (C := Empty) (s := nofun) (z := nofun)
      (c := nofun) nofun nofun
  let moved := 𝒞.solution.pullback (.mobius γ)
  let Ω := moved.pullback φ
  have finite : 𝒞.solution.HasFiniteDegree := ⟨_, tested⟩
  have pullback_le := calc Ω.degree
    _ ≤ φ.degree * ((1 : ℕ) * 𝒞.solution.degree) :=
        ((finite.degreeLE.pullback _).pullback φ).degree_le
    _ ≤ (4 * m + 1 : ℕ) * 𝒞.solution.degree := by
        grw [Nat.cast_one, one_mul, degree_le]
        exact degree_nonneg _
  have ramified (v) := calc (2 * m + 1) * κ v
    _ ≤ (2 * m + 1) * localParabolicDegree (ν v) (z v) moved := by
        gcongr
        simpa using mul_localParabolicDegree_le_pullback _ _ _
          ((RationalMap.hasFibres_mobius γ nodes).le_multiplicity v)
    _ ≤ localParabolicDegree (ν v) ((2 * m + 1 : ℝ≥0) • z v) Ω := by
        simpa using! mul_localParabolicDegree_le_pullback _ _ _
          (fixes _ (fourthRoot_pow_four sq_eq v))
  have node (v) := calc (2 * m + 1) * κ v + b v
    _ ≤ localParabolicDegree (ν v) ((2 * m + 1 : ℝ≥0) • z v) Ω + ⟪𝒞.solution, const (u v)⟫ :=
        add_le_add (ramified v) (exact.le_inner_solution (seen v))
    _ ≤ localParabolicDegree (ν v) (y v) Ω := by
        grw [← localParabolicDegree_add_inner_le, ← inner_const_le_pullback,
          ← inner_const_le_pullback,
          inner_comm]
  calc ∑ v, ((2 * m + 1) * c v + b v) - (4 * m + 1) * 𝒞.degree
    _ ≤ ∑ v, ((2 * m + 1) * κ v + b v) - (4 * m + 1 : ℕ) * 𝒞.solution.degree := by
        push_cast [sum_add_distrib, ← mul_sum]
        linear_combination (2 * m + 1 : ℝ) * tested.degree_le + (2 * m : ℝ) * untested.degree_le
    _ ≤ ∑ v, localParabolicDegree (ν v) (y v) Ω - Ω.degree := by grw [node, pullback_le]
    _ ≤ ⟪Ω, harderNarasimhanFiltration₂ ν y⟫ :=
        parabolicDegree_le_inner_harderNarasimhanFiltration₂ _ _ ((finite.pullback _).pullback φ)
    _ ≤ ⟪Ω.fibre (0 : F), harderNarasimhanFibre ν y (0 : F)⟫ :=
        inner_le_inner_fibre _ (fibre_eq_limitFibre ..).symm
    _ = ⟪𝒞.fibre I, harderNarasimhanFibre ν y (0 : F)⟫ := by
        rw [fibre_pullback, value, fibre_pullback, ← exact.fibre_solution, ← centre]
        rfl

variable {κ : Type} [Fintype κ] {n : ℕ} {l l' : ℝ} {a c δ : κ → DigitProfile}

theorem IsPencilProfile.le_sum_gapWeight (ha : IsPencilProfile n l l' a c)
    {d e : ℝ≥0} {t : Fin 4 → ℝ≥0}
    (le : ∀ k j μ, a k j μ ≠ c k j μ → d * μ + δ k j μ ≤ ∑ v, min (e * t v : ℝ) (e * μ)) :
    d * gapWeight a c l' + (profileInner a δ - profileInner c δ) ≤ ∑ v, e * gapWeight a c
    (t v) := by
  let R (t : ℝ) (_ : κ) := onAllDigits (.ramp t.toNNReal)
  let b := d • R l' + δ
  let b' := ∑ v, e • R (t v)
  have on_gaps (k j μ) (ne : a k j μ ≠ c k j μ) : b k j μ ≤ b' k j μ := by
    obtain ⟨-, lt, le'⟩ := ha.mem_of_ne ne
    simpa [b, b', R, Profile.ramp, ← NNReal.coe_le_coe, DigitProfile.sum_apply,
      (ha.pos.trans lt).le, le', mul_min_of_nonneg, min_comm] using le k j μ ne
  have products : profileInner a b - profileInner c b ≤ profileInner a b' - profileInner c b' :=
    ha.profileInner_sub_le_sub_of_le_on_gaps on_gaps
  have tops (k) : (a k).IsCompactlySupported := ha.isCompactlySupported (.inl k)
  have bottoms (k) : (c k).IsCompactlySupported := ha.isCompactlySupported (.inr k)
  simp only [b, b', profileInner_add_right tops, profileInner_add_right bottoms,
    profileInner_sum_right tops,
    profileInner_sum_right bottoms, profileInner_smul_right] at products
  simp only [gapWeight, mul_sub, sum_sub_distrib]
  linarith

end FiltrationCone
