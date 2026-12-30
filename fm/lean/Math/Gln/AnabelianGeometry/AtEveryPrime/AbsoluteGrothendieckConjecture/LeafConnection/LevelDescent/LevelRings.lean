import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.LevelRings
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.ClassSeparation

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m) (n : ℕ) (a : Fin m → ℕ∞)

theorem leafExponent_eq_sum_single_atEveryPrime : ∀ i x, Z.β i x = ∑ l, Z.G.io (GaussFieldAbelConverse.zc p (x l)) * Z.β i (Pi.single l 1) :=
  fun i => (Z.tan.2.2 i).2.1

theorem levelExponent_eq_sum_single_atEveryPrime : ∀ i x, lev Z.j Z.β i x = ∑ l, Z.G.io (GaussFieldAbelConverse.zc p (x l)) * lev Z.j Z.β i (Pi.single l 1) := fun i x => by
  refine Fin.cases ?_ (fun i => leafExponent_eq_sum_single_atEveryPrime Z i.succ x) i
  simp only [lev, Fin.cons_zero]
  rw [leafExponent_eq_sum_single_atEveryPrime Z 0 x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem linear_leafExponent_atEveryPrime : Lin Z.G.io Z.β := ⟨Z.tan.1, fun i => ⟨(Z.tan.2.2 i).1, leafExponent_eq_sum_single_atEveryPrime Z i⟩⟩

theorem linear_levelExponent_atEveryPrime : Lin Z.G.io (lev Z.j Z.β) := by
  refine ⟨Z.tan.1, fun i => ⟨?_, levelExponent_eq_sum_single_atEveryPrime Z i⟩⟩
  refine Fin.cases (fun h0 => ?_) (fun i => (Z.tan.2.2 i.succ).1) i
  have := congrFun h0 (Z.M.δ Z.r0)
  simp only [lev, Fin.cons_zero, Pi.zero_apply] at this
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) Z.r0_ne this

theorem levelExponent_add_atEveryPrime : ∀ i x y, lev Z.j Z.β i (x + y) = lev Z.j Z.β i x + lev Z.j Z.β i y :=
  beta_add_of_lin Z.G.io (levelExponent_eq_sum_single_atEveryPrime Z)

theorem leafRadius_nonneg_atEveryPrime : ∀ i, 0 ≤ rd p Z.R Z.δ n a i := fun i => (m1_gen_atEveryPrime Z n a i).1.le

def levelZeroRingAtEveryPrime : Subring (PS m Z.G.CC) := specializedHolomorphicRing Z.β (rd p Z.R Z.δ n a) (leafRadius_nonneg_atEveryPrime Z n a) (m1_add_atEveryPrime Z) a

def higherLevelRingAtEveryPrime : Subring (PS m Z.G.CC) := specializedHolomorphicRing (lev Z.j Z.β) (rd p Z.R Z.δ n a) (leafRadius_nonneg_atEveryPrime Z n a) (levelExponent_add_atEveryPrime Z) a

abbrev levelZeroNormAtEveryPrime : PS m Z.G.CC → ℝ := Z.Q0.nu (rd p Z.R Z.δ n a)

abbrev higherLevelNormAtEveryPrime : PS m Z.G.CC → ℝ := Z.Q1.nu (rd p Z.R Z.δ n a)

abbrev levelZeroBoundedFractionAtEveryPrime : LeafSeriesFractionField m Z.G.CC → ℝ → Prop := isBoundedFraction (levelZeroRingAtEveryPrime Z n a) (levelZeroNormAtEveryPrime Z n a)

abbrev higherLevelBoundedFractionAtEveryPrime : LeafSeriesFractionField m Z.G.CC → ℝ → Prop := isBoundedFraction (higherLevelRingAtEveryPrime Z n a) (higherLevelNormAtEveryPrime Z n a)

theorem ultrametricNorm_levelZeroRing_atEveryPrime : isUltrametricMulNormOn (levelZeroRingAtEveryPrime Z n a) (levelZeroNormAtEveryPrime Z n a) := V_nu Z.Q0 (m1_gen_atEveryPrime Z n a)

theorem ultrametricNorm_higherLevelRing_atEveryPrime : isUltrametricMulNormOn (higherLevelRingAtEveryPrime Z n a) (higherLevelNormAtEveryPrime Z n a) := V_nu Z.Q1 (m1_gen_lev_atEveryPrime Z n a)

theorem exists_levelExponent_eq_leafExponent_atEveryPrime : ∀ i x, ∃ y, lev Z.j Z.β i x = Z.β i y := fun i x =>
  Fin.cases ⟨(p : ℤ_[p]) ^ Z.j • x, (beta_prime_pow_smul_level_atEveryPrime Z 0 Z.j x).symm⟩ (fun _ => ⟨x, rfl⟩) i

theorem mem_levelZeroRing_of_mem_higherLevelRing_atEveryPrime {f : PS m Z.G.CC} (hf : f ∈ higherLevelRingAtEveryPrime Z n a) : f ∈ levelZeroRingAtEveryPrime Z n a :=
  let ⟨⟨K, hK⟩, h2⟩ := mem_specializedHolomorphicRing.1 hf
  mem_specializedHolomorphicRing.2 ⟨⟨K, HLe_tr (leafRadius_nonneg_atEveryPrime Z n a) (exists_levelExponent_eq_leafExponent_atEveryPrime Z) hK⟩, h2⟩

theorem character_mem_levelZeroRing_atEveryPrime (x : Fin Z.M.h → ℤ_[p]) : br (zb a Z.β) x ∈ levelZeroRingAtEveryPrime Z n a := by
  rw [← specialisation_bracket_eq_bracket_zb]
  exact specialisation_mem_O ⟨1, HLe_ex_one fun _ => x⟩

theorem specialize_mem_levelZeroRing_atEveryPrime {f : PS m Z.G.CC} (hf : f ∈ DD Z.β Set.univ) : sp a f ∈ levelZeroRingAtEveryPrime Z n a :=
  specialisation_mem_O (holomorphic_of_mem_genericCharacterSums hf (m1_gen_atEveryPrime Z n a))

theorem specialize_mem_higherLevelRing_atEveryPrime {f : PS m Z.G.CC} (hf : f ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β)) : sp a f ∈ higherLevelRingAtEveryPrime Z n a := by
  obtain ⟨K, T, g, hT, rfl, hg⟩ := hf _ (m1_gen_atEveryPrime Z n a)
  refine specialisation_mem_O ⟨K, HLe_sum (leafRadius_nonneg_atEveryPrime Z n a) _ _ fun x hx => ?_⟩
  obtain ⟨x', hx'⟩ := hT x hx
  have e : br Z.β x = ex fun i => lev Z.j Z.β i ((Fin.cons x' fun _ => x : Fin (m + 1) → _) i) := by
    unfold br
    congr 1
    funext i
    exact Fin.cases hx' (fun _ => rfl) i
  rw [e]
  exact HLe_ex _ (hg x hx)

theorem specializedExponent_zero_apply_atEveryPrime (x : Fin Z.M.h → ℤ_[p]) : zb a Z.β 0 x = Z.β 0 x := rfl

def levelCharSubOneAtEveryPrime : PS m Z.G.CC := br (zb a Z.β) ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) - 1

theorem levelCharSubOne_mem_higherLevelRing_atEveryPrime : levelCharSubOneAtEveryPrime Z a ∈ higherLevelRingAtEveryPrime Z n a := by
  refine Subring.sub_mem _ ?_ (Subring.one_mem _)
  rw [← specialisation_bracket_eq_bracket_zb]
  exact specialize_mem_higherLevelRing_atEveryPrime Z n a (character_mem_genericCharacterSums (prime_pow_smul_mem_powerDivisibleExponents_atEveryPrime Z _))

theorem levelCharSubOne_ne_zero_atEveryPrime : levelCharSubOneAtEveryPrime Z a ≠ 0 := fun h0 => by
  have := congrFun (eq_zero_of_expSeries_eq_one (sub_eq_zero.1 h0)) 0
  rw [specializedExponent_zero_apply_atEveryPrime, beta_prime_pow_smul_level_atEveryPrime] at this
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) Z.r0_ne this

theorem specialisation_q_eq_X_mul_atEveryPrime : sp a Z.q = MvPowerSeries.X 0 * levelCharSubOneAtEveryPrime Z a := by
  rw [LeafData₂AtEveryPrime.q, specialize_mul, specialisation_X_zero, ← specializeRingHom_apply, map_sub, map_one, specializeRingHom_apply, specialisation_bracket_eq_bracket_zb, levelCharSubOneAtEveryPrime]

theorem specialize_q_mem_higherLevelRing_atEveryPrime : sp a Z.q ∈ higherLevelRingAtEveryPrime Z n a := by
  rw [specialisation_q_eq_X_mul_atEveryPrime]; exact Subring.mul_mem _ X_zero_mem_specializedHolomorphicRing (levelCharSubOne_mem_higherLevelRing_atEveryPrime Z n a)

theorem specialize_q_ne_zero_atEveryPrime : sp a Z.q ≠ 0 := by
  rw [specialisation_q_eq_X_mul_atEveryPrime]; exact mul_ne_zero (mvPowerSeries_X_ne_zero₂ 0) (levelCharSubOne_ne_zero_atEveryPrime Z a)

theorem exists_higherLevelBoundedFraction_matrix_atEveryPrime (W' : Z.M1) {M : Matrix _ _ (PS m Z.G.CC)} (hM : ∀ i j, M i j ∈ DD Z.β (PowerDivisibleExponents Z.j Z.β)) :
    ∃ c, 0 ≤ c ∧ ∀ i j, higherLevelBoundedFractionAtEveryPrime Z n a (W'.mK a M i j) c := by
  obtain ⟨c, hc, h⟩ := exists_uniform_boundedFraction (ultrametricNorm_higherLevelRing_atEveryPrime Z n a) (fun x : _ × _ => W'.mK a M x.1 x.2) fun x => ⟨_, by
    have := isBoundedFraction_div (ultrametricNorm_higherLevelRing_atEveryPrime Z n a) (specialize_mem_higherLevelRing_atEveryPrime Z n a (hM x.1 x.2)) (Subring.pow_mem _ (specialize_q_mem_higherLevelRing_atEveryPrime Z n a) W'.N)
      (pow_ne_zero _ (specialize_q_ne_zero_atEveryPrime Z a))
    rw [map_pow] at this
    exact this⟩
  exact ⟨c, hc, fun i j => h (i, j)⟩

theorem level_norms_X_zero_atEveryPrime (hN : CoordinateNormProperties p) : levelZeroNormAtEveryPrime Z n a (MvPowerSeries.X 0) = rd p Z.R Z.δ n a 0 ∧
    higherLevelNormAtEveryPrime Z n a (MvPowerSeries.X 0) = rd p Z.R Z.δ n a 0 := by
  have hX := (gaussLe_X (CC := Z.G.CC) (leafRadius_nonneg_atEveryPrime Z n a) 0).1
  have e := polyradiusGaussNorm_X (C' := Z.G.CC) (fun i => (m1_gen_atEveryPrime Z n a i).1) 0
  exact ⟨((hN _ _ _ _ _ Z.Q0 _ (linear_leafExponent_atEveryPrime Z) (m1_gen_atEveryPrime Z n a)).1 _ hX).trans e,
    ((hN _ _ _ _ _ Z.Q1 _ (linear_levelExponent_atEveryPrime Z) (m1_gen_lev_atEveryPrime Z n a)).1 _ hX).trans e⟩

theorem levelZeroNorm_le_mul_higherLevelNorm_atEveryPrime : ∃ C, 0 ≤ C ∧ ∀ f ∈ higherLevelRingAtEveryPrime Z n a, levelZeroNormAtEveryPrime Z n a f ≤ C * higherLevelNormAtEveryPrime Z n a f := by
  obtain ⟨C, hC, h⟩ := exists_holomorphicBound_mul_coordinateNorm Z.Q1 (m1_gen_lev_atEveryPrime Z n a)
  exact ⟨C, hC, fun f hf => coordinateNorm_le_of_holomorphicBound Z.Q0 (m1_gen_atEveryPrime Z n a) (mul_nonneg hC ((ultrametricNorm_higherLevelRing_atEveryPrime Z n a).nn f))
    (HLe_tr (leafRadius_nonneg_atEveryPrime Z n a) (exists_levelExponent_eq_leafExponent_atEveryPrime Z) (h f (mem_specializedHolomorphicRing.1 hf).1))⟩
variable {n a} (hC : ComparisonStatementAtEveryPrime p) (ok : FiniteEntriesLe n a)
include hC ok

theorem exists_higherLevelRing_decomposition_atEveryPrime {f : PS m Z.G.CC} (hf : f ∈ levelZeroRingAtEveryPrime Z n a) :
    ∃ u : Fin Z.Nx → PS m Z.G.CC, (∀ i, u i ∈ higherLevelRingAtEveryPrime Z n a) ∧ f = ∑ i, br (zb a Z.β) (Z.ξ i) * u i := by
  obtain ⟨C, h⟩ := (hC m Z n a ok).2
  obtain ⟨u, e, hu⟩ := h f (mem_specializedHolomorphicRing.1 hf).1 (mem_specializedHolomorphicRing.1 hf).2
  exact ⟨u, fun i => mem_specializedHolomorphicRing.2 ⟨(hu i).1, (hu i).2.1⟩, e⟩

theorem higherLevelNorm_component_le_atEveryPrime : ∃ C, 0 ≤ C ∧ ∀ F : Fin Z.Nx → PS m Z.G.CC, (∀ i, F i ∈ higherLevelRingAtEveryPrime Z n a) → ∀ i,
    higherLevelNormAtEveryPrime Z n a (F i) ≤ C * levelZeroNormAtEveryPrime Z n a (∑ i, br (zb a Z.β) (Z.ξ i) * F i) := by
  obtain ⟨h0, C, h⟩ := hC m Z n a ok
  refine ⟨max C 0, le_max_right _ _, fun F hF i => ?_⟩
  have hf := mem_specializedHolomorphicRing.1 (Subring.sum_mem (levelZeroRingAtEveryPrime Z n a) (t := Finset.univ) fun i _ =>
    Subring.mul_mem _ (character_mem_levelZeroRing_atEveryPrime Z n a (Z.ξ i)) (mem_levelZeroRing_of_mem_higherLevelRing_atEveryPrime Z n a (hF i)))
  obtain ⟨u, e, hu⟩ := h _ hf.1 hf.2
  have e2 : F - u = 0 := h0 _ (fun i => (mem_specializedHolomorphicRing.1 (Subring.sub_mem (higherLevelRingAtEveryPrime Z n a) (hF i)
    (mem_specializedHolomorphicRing.2 ⟨(hu i).1, (hu i).2.1⟩))).1) (by simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← e, sub_self])
  rw [congrFun (sub_eq_zero.1 e2) i]
  exact (hu i).2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ((ultrametricNorm_levelZeroRing_atEveryPrime Z n a).nn _))

theorem higherLevelNorm_le_mul_levelZeroNorm_atEveryPrime : ∃ C, 0 ≤ C ∧ ∀ g ∈ higherLevelRingAtEveryPrime Z n a, higherLevelNormAtEveryPrime Z n a g ≤ C * levelZeroNormAtEveryPrime Z n a g := by
  classical
  obtain ⟨C, hC0, h⟩ := higherLevelNorm_component_le_atEveryPrime Z hC ok
  obtain ⟨i, -⟩ := Z.reps 0
  refine ⟨C * levelZeroNormAtEveryPrime Z n a (br (zb a Z.β) (Z.ξ i)), mul_nonneg hC0 ((ultrametricNorm_levelZeroRing_atEveryPrime Z n a).nn _), fun g hg => ?_⟩
  have := h (Pi.single i g) (fun k => by
    by_cases e : k = i
    · subst e; simpa using hg
    · simpa [e] using Subring.zero_mem _) i
  rw [Finset.sum_eq_single i (fun k _ e => by simp [e]) (by simp), Pi.single_eq_same,
    (ultrametricNorm_levelZeroRing_atEveryPrime Z n a).mul _ (character_mem_levelZeroRing_atEveryPrime Z n a _) _ (mem_levelZeroRing_of_mem_higherLevelRing_atEveryPrime Z n a hg)] at this
  rwa [mul_assoc]

theorem levelZeroBoundedFraction_of_higherLevel_atEveryPrime : ∃ C, 0 ≤ C ∧ ∀ x K, higherLevelBoundedFractionAtEveryPrime Z n a x K → levelZeroBoundedFractionAtEveryPrime Z n a x (C * K) := by
  obtain ⟨C, hC0, h⟩ := levelZeroNorm_le_mul_higherLevelNorm_atEveryPrime Z n a
  obtain ⟨C', hC1, h'⟩ := higherLevelNorm_le_mul_levelZeroNorm_atEveryPrime Z hC ok
  refine ⟨C * C', mul_nonneg hC0 hC1, fun x K hx => ?_⟩
  have hK := nonneg_of_isBoundedFraction (ultrametricNorm_higherLevelRing_atEveryPrime Z n a) hx
  obtain ⟨f, g, hf, hg, g0, e, b⟩ := hx
  refine ⟨f, g, mem_levelZeroRing_of_mem_higherLevelRing_atEveryPrime Z n a hf, mem_levelZeroRing_of_mem_higherLevelRing_atEveryPrime Z n a hg, g0, e, ?_⟩
  calc _ ≤ C * (K * (C' * levelZeroNormAtEveryPrime Z n a g)) :=
        (h f hf).trans (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left (h' g hg) hK)) hC0)
    _ = _ := by ring

theorem higherLevelBoundedFraction_component_atEveryPrime : ∃ C, 0 ≤ C ∧ ∀ y : Fin Z.Nx → LeafSeriesFractionField m Z.G.CC, (∀ i, ∃ K, higherLevelBoundedFractionAtEveryPrime Z n a (y i) K) → ∀ K,
    levelZeroBoundedFractionAtEveryPrime Z n a (∑ i, ik (br (zb a Z.β) (Z.ξ i)) * y i) K → ∀ i, higherLevelBoundedFractionAtEveryPrime Z n a (y i) (C * K) := by
  obtain ⟨C, hC0, h⟩ := levelZeroNorm_le_mul_higherLevelNorm_atEveryPrime Z n a
  obtain ⟨C', hC1, h'⟩ := higherLevelNorm_component_le_atEveryPrime Z hC ok
  refine ⟨C' * C, mul_nonneg hC1 hC0, fun y hy K hz i => ?_⟩
  have hK := nonneg_of_isBoundedFraction (ultrametricNorm_levelZeroRing_atEveryPrime Z n a) hz
  obtain ⟨g, hg, g0, f, hf⟩ := Fr_den y hy
  have b := Fr_indep (ultrametricNorm_levelZeroRing_atEveryPrime Z n a) hz (Subring.sum_mem (levelZeroRingAtEveryPrime Z n a) (t := Finset.univ) fun i _ =>
    Subring.mul_mem _ (character_mem_levelZeroRing_atEveryPrime Z n a (Z.ξ i)) (mem_levelZeroRing_of_mem_higherLevelRing_atEveryPrime Z n a (hf i).1)) (mem_levelZeroRing_of_mem_higherLevelRing_atEveryPrime Z n a hg)
    (by simp only [Finset.sum_mul, map_sum, map_mul, mul_assoc, (hf _).2])
  refine ⟨f i, g, (hf i).1, hg, g0, (hf i).2, ?_⟩
  calc _ ≤ C' * (K * (C * higherLevelNormAtEveryPrime Z n a g)) := (h' f (fun i => (hf i).1) i).trans
        (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left (h g hg) hK)) hC1)
    _ = _ := by ring

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
