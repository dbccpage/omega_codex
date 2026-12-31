import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudes.IntegralAdelesLattice
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Statement
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Form
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.PresentationComparison
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudes.SimilitudeCharacter
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PrincipalLevels
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RingValuedPoints
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ComplexAnalysis
import Gln.Functoriality.SmallRank.Topology.EuclideanSpace.InvarianceOfDomain
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.HermitianDomain
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Purity
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Smoothness
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.SmoothnessSpreading
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ComplexStructure
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.IsogenyAction
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.TangentPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Existence
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.FiniteBirationalIsomorphism
import Gln.Functoriality.SmallRank.LinearAlgebra.HermitianForms.LandherrRankFour
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.Statement
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.PresentationsInFamilies
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.FiniteCoverings
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.GenericSmoothness
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RiemannForm
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace LevelSubgroupEquality
open AdelicSimilitudeCharacter LevelSubgroupConjugation PrincipalLevelCofinal
theorem levelGroup_eq_of_level_eq₂ {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k} (i i' : MiddleDegreeVanishing.SG.Lev D) (hr : i.r = 0)
    (hr' : i'.r = 0) (hn : 0 < i.n) (e : i.n = i'.n) : i.K = i'.K :=
  Subgroup.ext fun δ => by rw [mem_levelGroup_iff_stabilises_and_congruent i hr hn, mem_levelGroup_iff_stabilises_and_congruent i' hr' (e ▸ hn), e]
end LevelSubgroupEquality
open AdelicSimilitudeCharacter PrincipalLevelCofinal in
def unitarySimilitudeGroupData (c : UnitarySimilitudeSetting F) : UnitarySimilitudeLevelData F where
  Γ := GUq F
  𝒢 := GUa F
  ι := iotaMap
  e := eMap
  ε := epsMap
  e_inj := eMap_inj
  ε_inj := epsMap_inj
  nrm := range_normal
  sq := sq_eq
  K := principalLevel c
  rat := fun _ γ k hk h => RationalLevelSimilitude.rat_level c _ γ k hk h
  cof := fun J m hJ hm => cof_ex c J m hJ hm
  prd := fun n _ => LocalProductDecomposition.prodAt_principalLevel_almost_all_primes₂ c n
open AdelicSimilitudeCharacter PrincipalLevelCofinal LevelSubgroupConjugation in
theorem exists_groupData_principalLevel (c : UnitarySimilitudeSetting F) : ∃ (g : UnitarySimilitudeLevelData F) (e𝒢 : g.𝒢 ≃* GUa F) (eΓ : g.Γ ≃* GUq F),
    (∀ γ, ∃ h, e𝒢 (g.ι γ) = ⟨rationalToAdelicGL₆ (eΓ γ).1, h⟩) ∧
    ∀ (n t : ℕ) (hn : 10 ≤ n) (ht : 4 ≤ t), (g.K n).map e𝒢.toMonoidHom = Kof c (principalLevelOfType₂ c.D n t (by omega) ht) := by
  refine ⟨unitarySimilitudeGroupData c, MulEquiv.refl _, MulEquiv.refl _, fun γ => ⟨rat_mem γ, rfl⟩, fun n t hn ht => ?_⟩
  have e : (principalLevelMaxThree₂ c.D n).K = (principalLevelOfType₂ c.D n t (by omega) ht).K :=
    LevelSubgroupEquality.levelGroup_eq_of_level_eq₂ _ _ rfl rfl (lt_of_lt_of_le (by norm_num) (le_max_right n 3)) (max_eq_left (by omega))
  show Subgroup.map _ (Subgroup.map c.eG.toMonoidHom (principalLevelMaxThree₂ c.D n).K) = Subgroup.map c.eG.toMonoidHom _
  rw [e]
  exact Subgroup.map_id _
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
noncomputable section
namespace MiddleDegreeVanishing
open AdelicSimilitudeCharacter PrincipalLevelCofinal LevelSubgroupConjugation in
theorem grpEx : GrpEx := fun F _ _ _ c _ _ => by
  refine ⟨unitarySimilitudeGroupData c, MulEquiv.refl _, MulEquiv.refl _, fun γ => ⟨rat_mem γ, rfl⟩, fun _ => rfl, fun n t hn ht => ?_⟩
  have e : (principalLevelMaxThree₂ c.D n).K = (principalLevelOfType₂ c.D n t (by omega) ht).K :=
    LevelSubgroupEquality.levelGroup_eq_of_level_eq₂ _ _ rfl rfl (lt_of_lt_of_le (by norm_num) (le_max_right n 3)) (max_eq_left (by omega))
  show Subgroup.map _ (Subgroup.map c.eG.toMonoidHom (principalLevelMaxThree₂ c.D n).K) = Subgroup.map c.eG.toMonoidHom _
  rw [e]
  exact Subgroup.map_id _
end MiddleDegreeVanishing
end
end
section
section
open NumberField Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

@[reducible] def ringOfIntegersStarRing₂ : StarRing (𝓞 F) where
  star := RingOfIntegers.mapRingHom (starRingEnd F)
  star_involutive b := RingOfIntegers.ext (star_star (b : F))
  star_mul x y := by rw [map_mul, mul_comm]
  star_add x y := map_add _ x y

theorem den_int (a : F) : ∃ n : ℕ, 0 < n ∧ IsIntegral ℤ ((n : F) * a) := by
  obtain ⟨y, hy, hi⟩ := exists_integral_multiples ℤ ℚ (L := F) {a}
  replace hi := hi a (Finset.mem_singleton_self a)
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy, ?_⟩
  rcases Int.natAbs_eq y with e | e
  · rw [zsmul_eq_mul] at hi; convert hi using 2; rw [e]; simp
  · rw [zsmul_eq_mul] at hi; convert hi.neg using 1; rw [e]; simp

theorem den_ad (x : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ∃ n : ℕ, 0 < n ∧ n • x ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F := by
  obtain ⟨a, z, hz, e⟩ := UnitaryShimuraModels.PELDatumExistence.approx x 1 one_pos
  rw [one_smul] at e
  obtain ⟨n, hn, hi⟩ := den_int a
  refine ⟨n, hn, ?_⟩
  rw [e, smul_add]
  refine add_mem ?_ (nsmul_mem hz _)
  rw [← map_nsmul, DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff, nsmul_eq_mul]; exact hi

theorem den_vec (y : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ∃ n : ℕ, 0 < n ∧ ∀ j, n • y j ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F := by
  choose m hm h using fun j => den_ad (y j)
  refine ⟨∏ j, m j, Finset.prod_pos fun j _ => hm j, fun j => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ j)
  show (∏ j, m j) • y j ∈ _
  rw [hc, mul_comm, ← smul_smul]; exact nsmul_mem (h j) _

theorem alg_int (b : 𝓞 F) : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b : F) ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F :=
  (DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff _).2 (RingOfIntegers.isIntegral_coe b)

theorem star_fin {χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt} (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) {z : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (hz : z ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F) :
    star z ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F := UnitaryShimuraModels.PELDatumExistence.c_fin hχ (UnitaryLift.cA F) hz

theorem chi_star {χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt} (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (x : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : χ (star x) = χ x :=
  hχ.conj (UnitaryLift.cA F) x

theorem star_alg (a : F) : star (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (star a) := (UnitaryLift.cA F).ext a

variable (χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt) (ξ : F)

def dualAdeleSubgroup : AddSubgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F) where
  carrier := {w | ∀ z ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F, χ (algebraMap F _ ξ * z * w) = 0}
  zero_mem' z _ := by simp
  add_mem' {a b} ha hb z hz := by rw [mul_add, map_add, ha z hz, hb z hz, add_zero]
  neg_mem' {a} ha z hz := by rw [mul_neg, map_neg, ha z hz, neg_zero]

def integralDualSumLattice : Submodule (𝓞 F) (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) where
  carrier := {y | ∀ i, y (.inl i) ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F ∧ y (.inr i) ∈ dualAdeleSubgroup χ ξ}
  zero_mem' i := ⟨zero_mem _, zero_mem _⟩
  add_mem' {a b} ha hb i := ⟨add_mem (ha i).1 (hb i).1, add_mem (ha i).2 (hb i).2⟩
  smul_mem' b y hy i := by
    have e : ∀ x : AutomorphicRepresentationsGL.FiniteAdeles₄ F, b • x = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b : F) * x := fun x => by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 F) F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)]
    refine ⟨by simp only [Pi.smul_apply, e]; exact mul_mem (alg_int b) (hy i).1, fun z hz => ?_⟩
    simp only [Pi.smul_apply, e]
    rw [← mul_assoc, mul_assoc _ z]
    exact (hy i).2 _ (mul_mem hz (alg_int b))

variable {χ ξ}

theorem mem_integralDualSumLattice {y : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F} : y ∈ integralDualSumLattice χ ξ ↔ ∀ i, y (.inl i) ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F ∧ y (.inr i) ∈ dualAdeleSubgroup χ ξ :=
  Iff.rfl

theorem exists_nsmul_mem_dualAdeleSubgroup (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) : ∃ m : ℕ, 0 < m ∧ ∀ z ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F, m • z ∈ dualAdeleSubgroup χ ξ := by
  obtain ⟨m, hm, hi⟩ := den_int ξ
  refine ⟨m, hm, fun z hz r hr => hχ.int _ ?_⟩
  have : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ξ * r * (m • z) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((m : F) * ξ) * (r * z) := by
    rw [nsmul_eq_mul, map_mul, map_natCast]; ring
  rw [this]; exact mul_mem ((DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff _).2 hi) (mul_mem hr hz)

theorem exists_nsmul_integral_of_mem_dualAdeleSubgroup (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ : ξ ≠ 0) : ∃ m : ℕ, 0 < m ∧ ∀ w ∈ dualAdeleSubgroup χ ξ, m • w ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F := by
  obtain ⟨D, hD, h⟩ := hχ.den
  obtain ⟨N, hN, hi⟩ := den_int ξ⁻¹
  refine ⟨D * N, Nat.mul_pos hD hN, fun w hw => ?_⟩
  have h1 := h (algebraMap F _ ξ * w) fun z hz => by rw [← mul_assoc, mul_comm z]; exact hw z hz
  have : (D * N) • w = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((N : F) * ξ⁻¹) * (D • (algebraMap F _ ξ * w)) := by
    rw [nsmul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, Nat.cast_mul]
    rw [show ((D : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * N) * w = D * N * (algebraMap F _ ξ⁻¹ * algebraMap F _ ξ) * w by
      rw [← map_mul, inv_mul_cancel₀ hξ, map_one, mul_one]]
    ring
  rw [this]; exact mul_mem ((DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff _).2 hi) h1

theorem mul_mem_dualAdeleSubgroup (hz : z ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F) (hw : w ∈ dualAdeleSubgroup χ ξ) : z * w ∈ dualAdeleSubgroup χ ξ := fun r hr => by
  rw [← mul_assoc, mul_assoc _ r]; exact hw _ (mul_mem hr hz)

end MiddleDegreeVanishing.SetEx
end
end

section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem splitHermitianMatrix_mulVec (y : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :
    UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ y = Sum.elim (fun i => y (.inr i)) (fun i => y (.inl i)) := by
  funext j
  rcases j with i | i <;> simp [UnitaryLift.EvenFormMatrix, mulVec, dotProduct, Fintype.sum_sum_type, one_apply]

theorem dot_eq (y y' : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : star y ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ y') =
    ∑ i, (star (y (.inl i)) * y' (.inr i) + star (y (.inr i)) * y' (.inl i)) := by
  rw [splitHermitianMatrix_mulVec]; simp [dotProduct, Fintype.sum_sum_type, Finset.sum_add_distrib]

def herm (ξ : F) (y y' : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F :=
  algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ξ * (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ y'))

def hermitianCharacterPairing₂ (χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt) (ξ : F) : (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) →+ (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) →+ UnitaryShimuraModels.RatModInt :=
  AddMonoidHom.mk' (fun y => AddMonoidHom.mk' (fun y' => χ (herm ξ y y'))
    (fun a b => by simp only [herm, mulVec_add, dotProduct_add, mul_add, map_add]))
    (fun a b => by ext y'; simp only [herm, star_add, add_dotProduct, mul_add, map_add]; rfl)

variable {χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt} {ξ : F}

theorem psi_apply (y y' : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : hermitianCharacterPairing₂ χ ξ y y' = χ (herm ξ y y') := rfl

theorem herm_eq (y y' : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : herm ξ y y' =
    ∑ i, (algebraMap F _ ξ * (star (y (.inl i)) * y' (.inr i)) + algebraMap F _ ξ * (star (y (.inr i)) * y' (.inl i))) := by
  rw [herm, dot_eq, Finset.mul_sum]; simp only [mul_add]

theorem star_hf (hξ : star ξ = -ξ) (y y' : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : star (herm ξ y y') = - herm ξ y' y := by
  rw [herm_eq, herm_eq, star_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [star_add, star_mul', star_star, star_alg, hξ, map_neg]; ring

theorem chi_skew (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ : star ξ = -ξ) (a b : AutomorphicRepresentationsGL.FiniteAdeles₄ F) :
    χ (algebraMap F _ ξ * (star a * b)) = - χ (algebraMap F _ ξ * (star b * a)) := by
  rw [← chi_star hχ, ← map_neg]; congr 1
  simp only [star_mul', star_star, star_alg, hξ, map_neg]; ring

theorem psi_skew (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ : star ξ = -ξ) (y y' : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :
    hermitianCharacterPairing₂ χ ξ y y' = - hermitianCharacterPairing₂ χ ξ y' y := by
  rw [psi_apply, psi_apply, ← chi_star hχ, star_hf hξ, map_neg]

theorem smul_apply' (b : 𝓞 F) (y : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) (j) : (b • y) j = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b : F) * y j := by
  rw [Pi.smul_apply, Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 F) F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)]

theorem psi_adj (b : 𝓞 F) (y y' : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :
    hermitianCharacterPairing₂ χ ξ (b • y) y' = hermitianCharacterPairing₂ χ ξ y ((RingOfIntegers.mapRingHom (starRingEnd F) b) • y') := by
  rw [psi_apply, psi_apply, herm_eq, herm_eq]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_apply', star_mul', star_alg]
  show _ = algebraMap F _ ξ * (star (y (.inl i)) * (algebraMap F _ (star (b : F)) * y' (.inr i))) +
    algebraMap F _ ξ * (star (y (.inr i)) * (algebraMap F _ (star (b : F)) * y' (.inl i)))
  ring

theorem psi_single_l (y : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) (i : Fin 2) (z : AutomorphicRepresentationsGL.FiniteAdeles₄ F) :
    hermitianCharacterPairing₂ χ ξ y (Pi.single (.inl i) z) = χ (algebraMap F _ ξ * (star (y (.inr i)) * z)) := by
  rw [psi_apply, herm_eq]; simp [Pi.single_apply]

theorem psi_single_r (y : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) (i : Fin 2) (w : AutomorphicRepresentationsGL.FiniteAdeles₄ F) :
    hermitianCharacterPairing₂ χ ξ y (Pi.single (.inr i) w) = χ (algebraMap F _ ξ * (star (y (.inl i)) * w)) := by
  rw [psi_apply, herm_eq]; simp [Pi.single_apply]

theorem single_l_mem {i : Fin 2} {z : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (hz : z ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F) :
    (Pi.single (.inl i) z : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) ∈ integralDualSumLattice χ ξ := fun j => by
  by_cases e : j = i
  · subst e; simp [hz]
  · simp [e]

theorem single_r_mem {i : Fin 2} {w : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (hw : w ∈ dualAdeleSubgroup χ ξ) :
    (Pi.single (.inr i) w : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) ∈ integralDualSumLattice χ ξ := fun j => by
  by_cases e : j = i
  · subst e; simp [hw]
  · simp [e]

end MiddleDegreeVanishing.SetEx
end
end

section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt} {ξ : F}

theorem integral_of_dual_dualAdeleSubgroup (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ : ξ ≠ 0) {x : AutomorphicRepresentationsGL.FiniteAdeles₄ F}
    (h : ∀ w ∈ dualAdeleSubgroup χ ξ, χ (algebraMap F _ ξ * x * w) = 0) : x ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F := by
  intro w
  by_contra hx
  obtain ⟨d, hd0, hd⟩ := hχ.loc w
  have hc : (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ξ) w ≠ 0 := (map_ne_zero (algebraMap F (DefiniteUnitaryGroup.Ew F w))).2 hξ
  set c := (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ξ) w
  set t := (d * c)⁻¹
  have h1 : ¬ Valued.v (d * (x w * c * t)) ≤ 1 := by
    rwa [show d * (x w * c * t) = x w by simp only [t]; field_simp]
  obtain ⟨z, hz, hne⟩ : ∃ z, Valued.v z ≤ 1 ∧ χ (DefiniteUnitaryGroup.singleTerm₂ w (z * (x w * c * t))) ≠ 0 := by
    by_contra H; push Not at H; exact h1 ((hd _).1 H)
  apply hne
  have hW : DefiniteUnitaryGroup.singleTerm₂ w (z * t) ∈ dualAdeleSubgroup χ ξ := fun r hr => by
    rw [mul_comm, UnitaryShimuraModels.PELDatumExistence.single_adele_mul, DefiniteUnitaryGroup.ad_mul]
    have := (hd (c * t)).2 (by rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hd0 hc), map_one]) (z * r w)
      (by rw [map_mul]; exact mul_le_one' hz (hr w))
    rw [← this]; congr 2; ring
  have := h _ hW
  rw [mul_comm, UnitaryShimuraModels.PELDatumExistence.single_adele_mul, DefiniteUnitaryGroup.ad_mul] at this
  rw [← this]; congr 2; ring

theorem perf (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ : star ξ = -ξ) (hξ0 : ξ ≠ 0) (y : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :
    y ∈ integralDualSumLattice χ ξ ↔ ∀ y' ∈ integralDualSumLattice χ ξ, hermitianCharacterPairing₂ χ ξ y y' = 0 := by
  constructor
  · intro hy y' hy'
    rw [psi_apply, herm_eq, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_add, ← mul_assoc, (hy' i).2 _ (star_fin hχ (hy i).1), zero_add, chi_skew hχ hξ, ← mul_assoc,
      (hy i).2 _ (star_fin hχ (hy' i).1), neg_zero]
  · intro h i
    refine ⟨?_, fun z hz => ?_⟩
    · have := integral_of_dual_dualAdeleSubgroup hχ hξ0 (x := star (y (.inl i))) fun w hw => by
        rw [mul_assoc, ← psi_single_r]; exact h _ (single_r_mem hw)
      simpa using star_fin hχ this
    · have := h _ (single_l_mem (i := i) (star_fin hχ hz))
      rw [psi_single_l, chi_skew hχ hξ, star_star, neg_eq_zero] at this
      rw [mul_assoc]; exact this

theorem exists_nsmul_integral_of_mem_integralDualSumLattice (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ0 : ξ ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ y ∈ integralDualSumLattice χ ξ, ∀ j, m • y j ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F := by
  obtain ⟨m, hm, h⟩ := exists_nsmul_integral_of_mem_dualAdeleSubgroup hχ hξ0
  refine ⟨m, hm, fun y hy j => ?_⟩
  rcases j with i | i
  · exact nsmul_mem (hy i).1 _
  · exact h _ (hy i).2

theorem exists_nsmul_mem_integralDualSumLattice (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) :
    ∃ m : ℕ, 0 < m ∧ ∀ y : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F, (∀ j, y j ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F) → m • y ∈ integralDualSumLattice χ ξ := by
  obtain ⟨m, hm, h⟩ := exists_nsmul_mem_dualAdeleSubgroup (ξ := ξ) hχ
  exact ⟨m, hm, fun y hy i => ⟨nsmul_mem (hy _) _, h _ (hy _)⟩⟩

theorem tors (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (y : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ∃ n : ℕ, 0 < n ∧ n • y ∈ integralDualSumLattice χ ξ := by
  obtain ⟨m, hm, h⟩ := exists_nsmul_mem_integralDualSumLattice (ξ := ξ) hχ
  obtain ⟨n, hn, hy⟩ := den_vec y
  exact ⟨m * n, Nat.mul_pos hm hn, by rw [← smul_smul]; exact h _ hy⟩

end MiddleDegreeVanishing.SetEx
end
end
end
section
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt} {ξ : F}

@[reducible] def finiteAdelicRatModule : Module ℚ (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
  Module.compHom _ ((algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).comp (algebraMap ℚ F))

theorem den_fam {ι : Type} [Fintype ι] (y : ι → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ∃ n : ℕ, 0 < n ∧ ∀ j, n • y j ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F := by
  choose m hm h using fun j => den_ad (y j)
  refine ⟨∏ j, m j, Finset.prod_pos fun j _ => hm j, fun j => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ j)
  show (∏ j, m j) • y j ∈ _
  rw [hc, mul_comm, ← smul_smul]; exact nsmul_mem (h j) _

theorem g_lin (δ : GUa F) (b : 𝓞 F) (y : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : δ • b • y = b • δ • y :=
  Matrix.mulVec_smul _ b y

theorem exists_nsmul_smul_mem_integralDualSumLattice (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ0 : ξ ≠ 0) (δ : GUa F) :
    ∃ n : ℕ, 0 < n ∧ ∀ y ∈ integralDualSumLattice χ ξ, n • δ • y ∈ integralDualSumLattice χ ξ := by
  obtain ⟨m₁, h₁, f₁⟩ := exists_nsmul_mem_integralDualSumLattice (ξ := ξ) hχ
  obtain ⟨m₂, h₂, f₂⟩ := exists_nsmul_integral_of_mem_integralDualSumLattice hχ hξ0
  obtain ⟨N, hN, fN⟩ := den_fam (fun p : UnitaryLift.EvenUnitaryIndex 2 × UnitaryLift.EvenUnitaryIndex 2 => δ.1.val p.1 p.2)
  refine ⟨m₁ * (N * m₂), Nat.mul_pos h₁ (Nat.mul_pos hN h₂), fun y hy => ?_⟩
  rw [← smul_smul]
  refine f₁ _ fun i => ?_
  have : ((N * m₂) • (δ • y)) i = ∑ j, (N • δ.1.val i j) * (m₂ • y j) := by
    show (N * m₂) • (δ.1.val *ᵥ y) i = _
    simp only [mulVec, dotProduct, Finset.smul_sum, nsmul_eq_mul, Nat.cast_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  exact sum_mem fun j _ => mul_mem (fN (i, j)) (f₂ y hy j)

theorem herm_mul (M : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (y y' : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :
    herm ξ (M *ᵥ y) (M *ᵥ y') = algebraMap F _ ξ * (star y ⬝ᵥ ((Mᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * M) *ᵥ y')) := by
  rw [herm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

theorem g_sim (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (δ : GUa F) : ∃ (c : ℚ) (u : UnitaryShimuraModels.RatModInt ≃+ UnitaryShimuraModels.RatModInt), 0 < c ∧ ∀ y y',
    hermitianCharacterPairing₂ χ ξ (δ • y) (δ • y') = u (hermitianCharacterPairing₂ χ ξ (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (algebraMap ℚ F c) • y) y') := by
  obtain ⟨ν, hν⟩ := δ.2
  obtain ⟨c, u, hc, h⟩ := hχ.sim ν
  refine ⟨c, u, hc, fun y y' => ?_⟩
  rw [psi_apply, psi_apply]
  show χ (herm ξ (δ.1.val *ᵥ y) (δ.1.val *ᵥ y')) = _
  rw [herm_mul, hν, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_left_comm, h, herm, star_smul, smul_dotProduct,
    smul_eq_mul, star_alg, eq_ratCast, star_ratCast, ← eq_ratCast (algebraMap ℚ F)]
  congr 2; ring

end MiddleDegreeVanishing.SetEx
end
end

section
open NumberField Matrix IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt} {ξ : F}

theorem faith_ad (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) {x : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (h : ∀ a, χ (a * x) = 0) : x = 0 := by
  refine FiniteAdeleRing.ext _ fun w => ?_
  by_contra hx
  have hx' : x w ≠ 0 := fun e => hx (by rw [e]; rfl)
  obtain ⟨d, hd0, hd⟩ := hχ.loc w
  obtain ⟨t, ht⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F w (WithZero.exp 1)
  have h1 : ¬ Valued.v (d * (d⁻¹ * t)) ≤ 1 := by
    rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul, ht, ← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num
  obtain ⟨z, -, hne⟩ : ∃ z, Valued.v z ≤ 1 ∧ χ (DefiniteUnitaryGroup.singleTerm₂ w (z * (d⁻¹ * t))) ≠ 0 := by
    by_contra H; push Not at H; exact h1 ((hd _).1 H)
  apply hne
  have := h (DefiniteUnitaryGroup.singleTerm₂ w (z * (d⁻¹ * t) * (x w)⁻¹))
  rw [UnitaryShimuraModels.PELDatumExistence.single_adele_mul, mul_assoc, inv_mul_cancel₀ hx', mul_one] at this
  exact this

theorem g_faith (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ0 : ξ ≠ 0) (δ : GUa F) (h : ∀ y, δ • y - y ∈ integralDualSumLattice χ ξ) : δ = 1 := by
  obtain ⟨m, hm, hL⟩ := exists_nsmul_integral_of_mem_integralDualSumLattice hχ hξ0
  have e0 : ∀ i j, δ.1.val i j - (1 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) i j = 0 := fun i j => by
    have key : m • (δ.1.val i j - (1 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) i j) = 0 := faith_ad hχ fun a => by
      refine hχ.int _ ?_
      have := hL _ (h (Pi.single j a : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F)) i
      convert this using 1
      simp only [Pi.sub_apply]
      show _ = m • ((δ.1.val *ᵥ (Pi.single j a : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F)) i - (Pi.single j a : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) i)
      rw [mulVec_single]
      by_cases e : i = j
      · subst e; simp [nsmul_eq_mul]; ring
      · simp [e, one_apply_ne e, nsmul_eq_mul]; ring
    have hm0 : (m : F) ≠ 0 := by exact_mod_cast hm.ne'
    rw [← one_mul (_ - _), ← map_one (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← inv_mul_cancel₀ hm0, map_mul, map_natCast,
      mul_assoc, ← nsmul_eq_mul, key, mul_zero]
  exact Subtype.ext (Units.ext (Matrix.ext fun i j => sub_eq_zero.1 (e0 i j)))

end MiddleDegreeVanishing.SetEx
end
end

section
open NumberField Matrix Module
open scoped nonZeroDivisors
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

section coord
variable (X : AddSubgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (I : FractionalIdeal (𝓞 F)⁰ F)

def idealBasisVector (i : Free.ChooseBasisIndex ℤ I) : F := (fractionalIdealBasis F I i : F)

variable {X I}

theorem exists_eq_sum_idealBasisVector {a : F} (ha : a ∈ (I : Submodule (𝓞 F) F)) : ∃ c : Free.ChooseBasisIndex ℤ I → ℤ, a = ∑ i, c i • idealBasisVector I i := by
  refine ⟨(fractionalIdealBasis F I).repr ⟨a, ha⟩, ?_⟩
  have := congrArg Subtype.val ((fractionalIdealBasis F I).sum_repr ⟨a, ha⟩)
  rw [Submodule.coe_sum] at this
  exact this.symm.trans (Finset.sum_congr rfl fun i _ => rfl)

theorem eq_zero_of_sum_idealBasisVector_eq_zero {c : Free.ChooseBasisIndex ℤ I → ℤ} (h : ∑ i, c i • idealBasisVector I i = 0) : c = 0 := by
  have li := (fractionalIdealBasis F I).linearIndependent.map' ((I : Submodule (𝓞 F) F).subtype.restrictScalars ℤ)
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  funext i; exact linearIndependent_iff'.1 li Finset.univ c h i (Finset.mem_univ i)

theorem idealBasisVector_mem (i) : idealBasisVector I i ∈ (I : Submodule (𝓞 F) F) := (fractionalIdealBasis F I i).2

variable (h1 : ∀ a, algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a ∈ X ↔ a ∈ (I : Submodule (𝓞 F) F))
  (h2 : ∀ x ∈ X, ∀ n : ℕ, 0 < n → ∃ a : F, ∃ z ∈ X, x = algebraMap F _ a + n • z)
include h1

theorem co_mem (c : Free.ChooseBasisIndex ℤ I → ℤ) : ∑ i, c i • algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (idealBasisVector I i) ∈ X :=
  sum_mem fun i _ => zsmul_mem ((h1 _).2 (idealBasisVector_mem i)) _

include h2 in
theorem co_span {x : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (hx : x ∈ X) {n : ℕ} (hn : 0 < n) :
    ∃ c : Free.ChooseBasisIndex ℤ I → ℤ, ∃ z ∈ X, x = ∑ i, c i • algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (idealBasisVector I i) + n • z := by
  obtain ⟨a, z, hz, rfl⟩ := h2 x hx n hn
  have ha : a ∈ (I : Submodule (𝓞 F) F) := (h1 a).1 (by
    have := sub_mem hx (nsmul_mem hz n); rwa [add_sub_cancel_right] at this)
  obtain ⟨c, rfl⟩ := exists_eq_sum_idealBasisVector ha
  exact ⟨c, z, hz, by simp [map_sum]⟩

theorem co_ind {n : ℕ} (hn : 0 < n) (c : Free.ChooseBasisIndex ℤ I → ℤ) {z : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (hz : z ∈ X)
    (h : ∑ i, c i • algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (idealBasisVector I i) = n • z) : ∀ i, (n : ℤ) ∣ c i := by
  have hn' : (n : F) ≠ 0 := by exact_mod_cast hn.ne'
  set q : F := (n : F)⁻¹ * ∑ i, c i • idealBasisVector I i
  have hq : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) q = z := by
    rw [map_mul, map_sum]; simp only [map_zsmul]; rw [h, nsmul_eq_mul, ← mul_assoc,
      show ((n : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (n : F) from (map_natCast _ n).symm, ← map_mul,
      inv_mul_cancel₀ hn', map_one, one_mul]
  obtain ⟨d, hd⟩ := exists_eq_sum_idealBasisVector ((h1 q).1 (hq ▸ hz))
  have : (fun i => c i - n * d i) = 0 := eq_zero_of_sum_idealBasisVector_eq_zero (by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul]
    rw [sub_eq_zero, ← Finset.smul_sum, ← hd]; simp only [q, zsmul_eq_mul]; push_cast
    rw [mul_inv_cancel_left₀ hn'])
  intro i; exact ⟨d i, sub_eq_zero.1 (congrFun this i)⟩

end coord
end MiddleDegreeVanishing.SetEx
end
end

section
open NumberField Matrix Module
open scoped nonZeroDivisors
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {X : UnitaryLift.EvenUnitaryIndex 2 → AddSubgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} {I : UnitaryLift.EvenUnitaryIndex 2 → FractionalIdeal (𝓞 F)⁰ F}

def sigmaBasisVector₂ (I : UnitaryLift.EvenUnitaryIndex 2 → FractionalIdeal (𝓞 F)⁰ F) (p : Σ j, Free.ChooseBasisIndex ℤ (I j)) : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F :=
  Pi.single p.1 (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (idealBasisVector (I p.1) p.2))

theorem sum_sigmaBasisVector_apply₂ (c : (Σ j, Free.ChooseBasisIndex ℤ (I j)) → ℤ) (j : UnitaryLift.EvenUnitaryIndex 2) :
    (∑ p, c p • sigmaBasisVector₂ I p) j = ∑ i, c ⟨j, i⟩ • algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (idealBasisVector (I j) i) := by
  rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp [sigmaBasisVector₂]
  · intro j' _ hj; simp [sigmaBasisVector₂, Ne.symm hj]
  · simp

theorem card_sig (hI : ∀ j, I j ≠ 0) :
    Fintype.card (Σ j, Free.ChooseBasisIndex ℤ (I j)) = 2 * (2 * finrank ℤ (𝓞 F)) := by
  rw [Fintype.card_sigma]
  have : ∀ j, Fintype.card (Free.ChooseBasisIndex ℤ (I j)) = finrank ℤ (𝓞 F) := fun j => by
    rw [← finrank_eq_card_chooseBasisIndex]; exact fractionalIdeal_rank F (Units.mk0 (I j) (hI j))
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul]; ring

theorem ex_e (hI : ∀ j, I j ≠ 0) (h1 : ∀ j a, algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a ∈ X j ↔ a ∈ (I j : Submodule (𝓞 F) F))
    (h2 : ∀ j, ∀ x ∈ X j, ∀ n : ℕ, 0 < n → ∃ a : F, ∃ z ∈ X j, x = algebraMap F _ a + n • z) :
    ∃ e : Fin (2 * (2 * finrank ℤ (𝓞 F))) → UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F, (∀ k j, e k j ∈ X j) ∧
      (∀ (n : ℕ) (y : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F), 0 < n → (∀ j, y j ∈ X j) →
        ∃ (c : Fin _ → ℤ) (z : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F), (∀ j, z j ∈ X j) ∧ y = ∑ k, c k • e k + n • z) ∧
      (∀ (n : ℕ) (c : Fin _ → ℤ) (z : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F), (∀ j, z j ∈ X j) → ∑ k, c k • e k = n • z →
        ∀ k, (n : ℤ) ∣ c k) := by
  let q := Fintype.equivFinOfCardEq (card_sig hI)
  refine ⟨fun k => sigmaBasisVector₂ I (q.symm k), fun k j => ?_, fun n y hn hy => ?_, fun n c z hz h k => ?_⟩
  · simp only [sigmaBasisVector₂, Pi.single_apply]; split_ifs with e
    · subst e; exact (h1 _ _).2 (idealBasisVector_mem _)
    · exact zero_mem _
  · choose c z hz e using fun j => co_span (h1 j) (h2 j) (hy j) hn
    refine ⟨fun k => c (q.symm k).1 (q.symm k).2, z, hz, funext fun j => ?_⟩
    rw [Pi.add_apply, Equiv.sum_comp q.symm (fun p => c p.1 p.2 • sigmaBasisVector₂ I p), sum_sigmaBasisVector_apply₂, Pi.smul_apply]; exact e j
  · have hs : ∀ j, ∑ i, c (q ⟨j, i⟩) • algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (idealBasisVector (I j) i) = n • z j := fun j => by
      rw [← sum_sigmaBasisVector_apply₂ (fun p => c (q p)), ← Equiv.sum_comp q.symm]; simp only [Equiv.apply_symm_apply]
      rw [h]; rfl
    rw [← q.apply_symm_apply k]
    generalize q.symm k = p
    obtain ⟨j, i⟩ := p
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ m : ℕ, 0 < m → (m : ℤ) ∣ c (q ⟨j, i⟩) := fun m hm =>
        co_ind (h1 j) hm (fun i => c (q ⟨j, i⟩)) (zero_mem _) (by rw [hs]; simp) i
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h0 _ (Nat.succ_pos (c (q ⟨j, i⟩)).natAbs))
        (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
      simp [this]
    · exact co_ind (h1 j) hn (fun i => c (q ⟨j, i⟩)) (hz j) (hs j) i

end MiddleDegreeVanishing.SetEx
end
end
end
section
section
open NumberField Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem ex_prim : ∃ α : F, IsIntegral ℤ α ∧ IntermediateField.adjoin ℚ {α} = ⊤ := by
  obtain ⟨α₀, h₀⟩ := Field.exists_primitive_element ℚ F
  obtain ⟨n, hn, hi⟩ := den_int α₀
  refine ⟨_, hi, eq_top_iff.2 (h₀ ▸ IntermediateField.adjoin_simple_le_iff.2 ?_)⟩
  have hn' : (n : F) ≠ 0 := by exact_mod_cast hn.ne'
  have : α₀ = algebraMap ℚ F (n : ℚ)⁻¹ * ((n : F) * α₀) := by
    rw [map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
  have h : algebraMap ℚ F (n : ℚ)⁻¹ * ((n : F) * α₀) ∈ IntermediateField.adjoin ℚ {(n : F) * α₀} :=
    mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self ℚ _)
  rwa [← this] at h

theorem alg_top {α : F} (hα : IntermediateField.adjoin ℚ {α} = ⊤) : Algebra.adjoin ℚ {α} = ⊤ := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α), hα]; rfl

theorem sep_of {α : F} (hα : IntermediateField.adjoin ℚ {α} = ⊤) :
    Function.Injective fun j : F →+* ℂ => j α := fun j j' e => by
  have := AlgHom.ext_of_adjoin_eq_top (alg_top hα) (φ₁ := j.toRatAlgHom) (φ₂ := j'.toRatAlgHom)
    (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact e)
  exact RingHom.ext fun x => AlgHom.congr_fun this x

theorem roots_eq {α : F} (hα : IntermediateField.adjoin ℚ {α} = ⊤) :
    ((minpoly ℚ α).map (algebraMap ℚ ℂ)).roots = Finset.univ.val.map fun j : F →+* ℂ => j α := by
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hdeg : (minpoly ℚ α).natDegree = Module.finrank ℚ F := by
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top']
  have nd : (((minpoly ℚ α).map (algebraMap ℚ ℂ)).roots).Nodup :=
    nodup_roots ((minpoly.irreducible hint).separable.map)
  have nd' : (Finset.univ.val.map fun j : F →+* ℂ => j α).Nodup :=
    Multiset.Nodup.map (sep_of hα) Finset.univ.nodup
  refine (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset nd').2 fun x hx => ?_) ?_).symm
  · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
    rw [mem_roots ((minpoly.monic hint).map _).ne_zero, IsRoot, eval_map_algebraMap]
    exact (minpoly.aeval_algHom ℚ j.toRatAlgHom α)
  · rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Embeddings.card F ℂ, ← hdeg,
      ← natDegree_map (algebraMap ℚ ℂ)]
    exact card_roots' _

theorem pol_spec {α : F} (hi : IsIntegral ℤ α) (hα : IntermediateField.adjoin ℚ {α} = ⊤) :
    (minpoly ℤ α).map (Int.castRingHom ℂ) = ∏ j : F →+* ℂ, (X - C (j α)) := by
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have e1 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  have e2 : (minpoly ℤ α).map (Int.castRingHom ℂ) = (minpoly ℚ α).map (algebraMap ℚ ℂ) := by
    rw [e1, Polynomial.map_map]; congr 1
  have hdeg : (minpoly ℚ α).natDegree = Module.finrank ℚ F := by
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top']
  have hc : Multiset.card ((minpoly ℚ α).map (algebraMap ℚ ℂ)).roots = ((minpoly ℚ α).map (algebraMap ℚ ℂ)).natDegree := by
    rw [roots_eq hα, Multiset.card_map, Finset.card_val, Finset.card_univ, Embeddings.card F ℂ, natDegree_map, hdeg]
  rw [e2, ← prod_multiset_X_sub_C_of_monic_of_roots_card_eq ((minpoly.monic hint).map _) hc, roots_eq hα,
    Multiset.map_map]
  rfl

theorem gen_of {α : F} (hi : IsIntegral ℤ α) (hα : IntermediateField.adjoin ℚ {α} = ⊤) :
    ∃ dZ : ℤ, dZ ≠ 0 ∧ ∀ b : 𝓞 F, ∃ Q : ℤ[X], (dZ : F) * (b : F) = aeval α Q := by
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  let PB : PowerBasis ℚ F := (IntermediateField.adjoin.powerBasis hint).map
    ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  have hg : PB.gen = α := by simp [PB]
  have hd := Algebra.discr_isIntegral ℚ (R := ℤ) (b := PB.basis) fun i => by
    rw [PB.basis_eq_pow, hg]; exact hi.pow _
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hd
  refine ⟨m, fun h0 => Algebra.discr_not_zero_of_basis ℚ PB.basis (by rw [← hm, h0, map_zero]), fun b => ?_⟩
  have := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := PB) (hg ▸ hi) (RingOfIntegers.isIntegral_coe b)
  rw [hg, Algebra.adjoin_singleton_eq_range_aeval] at this
  obtain ⟨Q, hQ⟩ := this
  refine ⟨Q, ?_⟩
  rw [show aeval α Q = _ from hQ, ← hm, Algebra.smul_def]; simp

end MiddleDegreeVanishing.SetEx
end
end

section
open NumberField
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx
variable (F : Type) [Field F] [NumberField F] [IsCMField F]

def embeddingCompositum₂ : IntermediateField ℚ ℂ := ⨆ j : F →+* ℂ, j.toRatAlgHom.fieldRange

instance finiteDimensional_compK : FiniteDimensional ℚ (embeddingCompositum₂ F) := by
  have : ∀ j : F →+* ℂ, FiniteDimensional ℚ j.toRatAlgHom.fieldRange := fun j =>
    (AlgEquiv.ofInjectiveField j.toRatAlgHom).toLinearEquiv.finiteDimensional
  exact IntermediateField.finiteDimensional_iSup_of_finite

instance numberFieldEmbeddingCompositum : NumberField (embeddingCompositum₂ F) := {}

variable {F}

def embeddingToCompositum₂ (j : F →+* ℂ) : F →+* embeddingCompositum₂ F :=
  j.codRestrict (embeddingCompositum₂ F) fun x => le_iSup (fun φ : F →+* ℂ => φ.toRatAlgHom.fieldRange) j ⟨x, rfl⟩

def integerEmbeddingToCompositum (j : F →+* ℂ) : 𝓞 F →+* 𝓞 (embeddingCompositum₂ F) := RingOfIntegers.mapRingHom (embeddingToCompositum₂ j)

variable (F) in
def integersToComplex : 𝓞 (embeddingCompositum₂ F) →+* ℂ := (embeddingCompositum₂ F).val.toRingHom.comp (algebraMap (𝓞 (embeddingCompositum₂ F)) (embeddingCompositum₂ F))

theorem integersToComplex_inj : Function.Injective (integersToComplex F) := fun _ _ h => RingOfIntegers.ext (Subtype.ext h)

theorem integersToComplex_tau (j : F →+* ℂ) (b : 𝓞 F) : integersToComplex F (integerEmbeddingToCompositum j b) = j (b : F) := rfl

theorem ex_xi : ∃ ξ : F, star ξ = -ξ ∧ ξ ≠ 0 ∧ ∀ w : InfinitePlace F, 0 < (w.embedding ξ).im := by
  obtain ⟨x, hx⟩ := UnitaryShimuraModels.PELDatumExistence.PELFormApproximation.approx_im (K := F) fun _ => 1
  have key : ∀ w : InfinitePlace F, 0 < (w.embedding (x - star x)).im := fun w => by
    rw [map_sub, show star x = IsCMField.complexConj F x from rfl,
      IsCMField.complexEmbedding_complexConj F w.embedding x, Complex.sub_im, Complex.conj_im]
    have := (abs_sub_lt_iff.1 (hx w)).2; linarith
  refine ⟨x - star x, by rw [star_sub, star_star, neg_sub], fun h0 => ?_, key⟩
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have := key (InfinitePlace.mk φ); rw [h0, map_zero, Complex.zero_im] at this; exact lt_irrefl _ this

end MiddleDegreeVanishing.SetEx
end
end

section
open NumberField Matrix Module
open scoped nonZeroDivisors
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt} {ξ : F}

variable (χ ξ) in
def DualRationalSubmodule : Submodule (𝓞 F) F where
  carrier := {a | algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a ∈ dualAdeleSubgroup χ ξ}
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact zero_mem _
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq, map_add] at *; exact add_mem ha hb
  smul_mem' b a ha := by
    simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul] at *
    rw [← IsScalarTower.algebraMap_apply]; exact mul_mem_dualAdeleSubgroup (alg_int b) ha

theorem dualRationalSubmodule_frac (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ0 : ξ ≠ 0) : IsFractional (𝓞 F)⁰ (DualRationalSubmodule χ ξ) := by
  obtain ⟨m, hm, h⟩ := exists_nsmul_integral_of_mem_dualAdeleSubgroup hχ hξ0
  refine ⟨(m : 𝓞 F), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hm.ne'), fun b hb => ?_⟩
  have h' : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((m : F) * b) ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F := by
    rw [map_mul, map_natCast, ← nsmul_eq_mul]; exact h _ hb
  refine ⟨⟨_, (DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff _).1 h'⟩, ?_⟩
  rw [Algebra.smul_def, map_natCast]; rfl

variable (χ ξ) in
def latticeFactor₃ (j : UnitaryLift.EvenUnitaryIndex 2) : AddSubgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := Sum.elim (fun _ => (DefiniteUnitaryGroup.finiteIntegralAdeles F).toAddSubgroup) (fun _ => dualAdeleSubgroup χ ξ) j

theorem mem_integralDualSumLattice_iff_latticeFactor {y : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F} : y ∈ integralDualSumLattice χ ξ ↔ ∀ j, y j ∈ latticeFactor₃ χ ξ j :=
  ⟨fun h j => by rcases j with i | i; exacts [(h i).1, (h i).2], fun h i => ⟨h (.inl i), h (.inr i)⟩⟩

theorem exists_basis_mod_integralDualSumLattice (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ0 : ξ ≠ 0) :
    ∃ e : Fin (2 * (2 * finrank ℤ (𝓞 F))) → UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F, (∀ k, e k ∈ integralDualSumLattice χ ξ) ∧
      (∀ (n : ℕ) (y : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F), 0 < n → y ∈ integralDualSumLattice χ ξ →
        ∃ (c : Fin _ → ℤ) (z : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F), z ∈ integralDualSumLattice χ ξ ∧ y = ∑ k, c k • e k + n • z) ∧
      (∀ (n : ℕ) (c : Fin _ → ℤ) (z : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F), z ∈ integralDualSumLattice χ ξ → ∑ k, c k • e k = n • z →
        ∀ k, (n : ℤ) ∣ c k) := by
  obtain ⟨m₁, h₁, f₁⟩ := exists_nsmul_mem_dualAdeleSubgroup (ξ := ξ) hχ
  obtain ⟨m₂, h₂, f₂⟩ := exists_nsmul_integral_of_mem_dualAdeleSubgroup hχ hξ0
  let I₂ : FractionalIdeal (𝓞 F)⁰ F := ⟨DualRationalSubmodule χ ξ, dualRationalSubmodule_frac hχ hξ0⟩
  have hI₂ : I₂ ≠ 0 := fun h0 => by
    have hm : (m₁ : F) ∈ (I₂ : Submodule (𝓞 F) F) := by
      show algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (m₁ : F) ∈ dualAdeleSubgroup χ ξ
      rw [map_natCast, ← mul_one (m₁ : AutomorphicRepresentationsGL.FiniteAdeles₄ F), ← nsmul_eq_mul]; exact f₁ 1 (one_mem _)
    rw [h0] at hm
    exact (Nat.cast_ne_zero.2 h₁.ne') ((FractionalIdeal.mem_zero_iff _).1 hm)
  let I : UnitaryLift.EvenUnitaryIndex 2 → FractionalIdeal (𝓞 F)⁰ F := Sum.elim (fun _ => 1) (fun _ => I₂)
  obtain ⟨e, he1, he2, he3⟩ := ex_e (X := latticeFactor₃ χ ξ) (I := I)
    (by rintro (i | i); exacts [one_ne_zero, hI₂])
    (by
      rintro (i | i) a
      · show algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F ↔ a ∈ ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
        rw [DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff, FractionalIdeal.coe_one, Submodule.mem_one]
        exact ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨b, e⟩ => e ▸ RingOfIntegers.isIntegral_coe b⟩
      · exact Iff.rfl)
    (by
      rintro (i | i) x hx n hn
      · obtain ⟨a, z, hz, e⟩ := UnitaryShimuraModels.PELDatumExistence.approx x n hn; exact ⟨a, z, hz, e⟩
      · obtain ⟨a, z, hz, e⟩ := UnitaryShimuraModels.PELDatumExistence.approx (m₂ • x) (n * m₁ * m₂) (by positivity)
        have hm2 : (m₂ : F) ≠ 0 := by exact_mod_cast h₂.ne'
        refine ⟨a / m₂, m₁ • z, f₁ z hz, ?_⟩
        have ee : x = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (m₂ : F)⁻¹ * (m₂ • x) := by
          rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul,
            inv_mul_cancel₀ hm2, map_one, one_mul]
        rw [ee, e, div_eq_mul_inv, map_mul, mul_add, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        rw [← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) m₂]
        have : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (m₂ : F)⁻¹ * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (m₂ : F) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hm2, map_one]
        linear_combination (↑n * ↑m₁ * z) * this)
  exact ⟨e, fun k => mem_integralDualSumLattice_iff_latticeFactor.2 (he1 k), fun n y hn hy => by
    obtain ⟨c, z, hz, h⟩ := he2 n y hn (mem_integralDualSumLattice_iff_latticeFactor.1 hy); exact ⟨c, z, mem_integralDualSumLattice_iff_latticeFactor.2 hz, h⟩,
    fun n c z hz h => he3 n c z (mem_integralDualSumLattice_iff_latticeFactor.1 hz) h⟩

end MiddleDegreeVanishing.SetEx
end
end

section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt} {ξ : F}

theorem mul_inv_nat {m : ℕ} (hm : 0 < m) (x : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : m • (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (m : F)⁻¹ * x) = x := by
  have hm' : (m : F) ≠ 0 := by exact_mod_cast hm.ne'
  rw [nsmul_eq_mul, ← mul_assoc, show ((m : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (m : F) from (map_natCast _ m).symm,
    ← map_mul, mul_inv_cancel₀ hm', map_one, one_mul]

theorem fin_open : IsOpen (DefiniteUnitaryGroup.finiteIntegralAdeles F : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := DefiniteUnitaryGroup.isOpen_finiteIntegralAdeles

theorem fin_cpt : IsCompact (DefiniteUnitaryGroup.finiteIntegralAdeles F : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := DefiniteUnitaryGroup.hat_cpt

theorem isOpen_dualAdeleSubgroup (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) : IsOpen (dualAdeleSubgroup χ ξ : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
  obtain ⟨m, hm, h⟩ := exists_nsmul_mem_dualAdeleSubgroup (ξ := ξ) hχ
  have hU : IsOpen ((fun x : AutomorphicRepresentationsGL.FiniteAdeles₄ F => algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (m : F)⁻¹ * x) ⁻¹' (DefiniteUnitaryGroup.finiteIntegralAdeles F : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) :=
    (continuous_const.mul continuous_id).isOpen_preimage _ fin_open
  refine AddSubgroup.isOpen_of_mem_nhds (g := 0) _ (Filter.mem_of_superset (hU.mem_nhds ?_) fun x hx => ?_)
  · show _ * 0 ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F; rw [mul_zero]; exact zero_mem _
  · rw [← mul_inv_nat hm x]; exact h _ hx

theorem isCompact_dualAdeleSubgroup (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ0 : ξ ≠ 0) : IsCompact (dualAdeleSubgroup χ ξ : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
  obtain ⟨m, hm, h⟩ := exists_nsmul_integral_of_mem_dualAdeleSubgroup hχ hξ0
  refine (fin_cpt.image (continuous_const.mul continuous_id :
    Continuous fun x : AutomorphicRepresentationsGL.FiniteAdeles₄ F => algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (m : F)⁻¹ * x)).of_isClosed_subset
    (AddSubgroup.isClosed_of_isOpen _ (isOpen_dualAdeleSubgroup hχ)) fun w hw => ⟨m • w, h w hw, ?_⟩
  show algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (m : F)⁻¹ * (m • w) = w
  rw [nsmul_eq_mul, ← mul_assoc, show ((m : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (m : F) from (map_natCast _ m).symm,
    ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), map_one, one_mul]

theorem integralDualSumLattice_eq_pi : (integralDualSumLattice χ ξ : Set (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = Set.univ.pi fun j => (latticeFactor₃ χ ξ j : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
  ext y; simp only [SetLike.mem_coe, Set.mem_pi, Set.mem_univ, true_implies]; exact mem_integralDualSumLattice_iff_latticeFactor

theorem isOpen_integralDualSumLattice (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) : IsOpen (integralDualSumLattice χ ξ : Set (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
  rw [integralDualSumLattice_eq_pi]; exact isOpen_set_pi Set.finite_univ fun j _ => by
    rcases j with i | i; exacts [fin_open, isOpen_dualAdeleSubgroup hχ]

theorem isCompact_integralDualSumLattice (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ0 : ξ ≠ 0) : IsCompact (integralDualSumLattice χ ξ : Set (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
  rw [integralDualSumLattice_eq_pi]; exact isCompact_univ_pi fun j => by
    rcases j with i | i; exacts [fin_cpt, isCompact_dualAdeleSubgroup hχ hξ0]

end MiddleDegreeVanishing.SetEx
end
end
end
section
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt} {ξ : F}

abbrev invN (N : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F := algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (N : F)⁻¹

theorem nsmul_invNat_smul {N : ℕ} (hN : 0 < N) (g : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : N • ((invN N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • g) = g := funext fun i => by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]; exact mul_inv_nat hN (g i)

theorem invNat_eq_nsmul_invNat_mul {m n : ℕ} (hm : 0 < m) : (invN n : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = m • invN (m * n) := by
  have hm' : (m : F) ≠ 0 := by exact_mod_cast hm.ne'
  rw [nsmul_eq_mul, show ((m : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (m : F) from (map_natCast _ m).symm, ← map_mul,
    Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hm', one_mul]

theorem lim_col {Q : Type} [AddCommGroup Q] (L : AddSubgroup (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (cL : IsCompact (L : Set (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F))) (π : (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) →+ Q) (hπ : ∀ y, π y = 0 ↔ y ∈ L)
    (hs : Function.Surjective π) (φ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ Q) :
    ∃ g : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F, ∀ N : ℕ, 0 < N → π ((invN N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • g) = φ (invN N) := by
  let P : ℕ → Set (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
    fun n => {g | π ((invN n.factorial : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • g) = φ (invN n.factorial)}
  have down : ∀ (m n : ℕ) g, 0 < m → π ((invN (m * n) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • g) = φ (invN (m * n)) →
      π ((invN n : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • g) = φ (invN n) := fun m n g hm e => by
    rw [invNat_eq_nsmul_invNat_mul (n := n) hm, smul_assoc, map_nsmul, map_nsmul, e]
  have ne : ∀ n, ∃ g₀ ∈ P n, P n =
      (fun g => (invN n.factorial : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • g - (invN n.factorial : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • g₀) ⁻¹' (L : Set _) := fun n => by
    obtain ⟨z, hz⟩ := hs (φ (invN n.factorial))
    have e : (invN n.factorial : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • (n.factorial • z) = z := by
      rw [smul_comm, nsmul_invNat_smul n.factorial_pos]
    refine ⟨n.factorial • z, ?_, ?_⟩
    · show π _ = _
      rw [e, hz]
    · ext g
      show π _ = _ ↔ _ ∈ L
      rw [e, ← hπ, map_sub, hz, sub_eq_zero]
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed P
    (fun n g hg => down (n + 1) n.factorial g n.succ_pos (by rw [← Nat.factorial_succ]; exact hg))
    (fun n => (ne n).imp fun _ h => h.1)
    (by
      obtain ⟨g₀, -, e⟩ := ne 0
      rw [e]
      have h1 : (invN (Nat.factorial 0) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = 1 := by simp [invN]
      simp only [h1, one_smul]
      exact (Homeomorph.subRight g₀).isCompact_preimage.2 cL)
    fun n => by
      obtain ⟨g₀, -, e⟩ := ne n
      rw [e]
      have hc : Continuous fun g : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F =>
          (invN n.factorial : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • g - (invN n.factorial : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • g₀ :=
        (continuous_id.const_smul (invN n.factorial : AutomorphicRepresentationsGL.FiniteAdeles₄ F)).sub continuous_const
      exact cL.isClosed.preimage hc
  exact ⟨g, fun N hN => down (N - 1).factorial N g (Nat.factorial_pos _) (by
    rw [mul_comm, Nat.mul_factorial_pred hN.ne']; exact Set.mem_iInter.1 hg N)⟩

theorem lift_col (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ0 : ξ ≠ 0)
    (f : ((UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) ⧸ integralDualSumLattice χ ξ) →ₗ[𝓞 F] ((UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) ⧸ integralDualSumLattice χ ξ)) (j : UnitaryLift.EvenUnitaryIndex 2) :
    ∃ g : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F, ∀ x : AutomorphicRepresentationsGL.FiniteAdeles₄ F,
      f ((integralDualSumLattice χ ξ).mkQ (Pi.single j x)) = (integralDualSumLattice χ ξ).mkQ (x • g) := by
  let φ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ ((UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) ⧸ integralDualSumLattice χ ξ) :=
    (f.toAddMonoidHom.comp (integralDualSumLattice χ ξ).mkQ.toAddMonoidHom).comp (AddMonoidHom.single (fun _ : UnitaryLift.EvenUnitaryIndex 2 => AutomorphicRepresentationsGL.FiniteAdeles₄ F) j)
  have hφ : ∀ x, φ x = f ((integralDualSumLattice χ ξ).mkQ (Pi.single j x)) := fun x => rfl
  obtain ⟨g, hn⟩ := lim_col (integralDualSumLattice χ ξ).toAddSubgroup (isCompact_integralDualSumLattice hχ hξ0) (integralDualSumLattice χ ξ).mkQ.toAddMonoidHom
    (fun y => Submodule.Quotient.mk_eq_zero _) (Submodule.mkQ_surjective (integralDualSumLattice χ ξ)) φ
  replace hn : ∀ N : ℕ, 0 < N → (integralDualSumLattice χ ξ).mkQ ((invN N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • g) = φ (invN N) := hn
  refine ⟨g, fun x => ?_⟩
  rw [← hφ]
  obtain ⟨m₁, h₁, f₁⟩ := exists_nsmul_mem_dualAdeleSubgroup (ξ := ξ) hχ
  obtain ⟨mL, hL, fL⟩ := exists_nsmul_mem_integralDualSumLattice (ξ := ξ) hχ
  obtain ⟨ng, hng, fg⟩ := den_vec g
  obtain ⟨a, z, hz, rfl⟩ := UnitaryShimuraModels.PELDatumExistence.approx x (m₁ * mL * ng) (by positivity)
  obtain ⟨N, hN, hi⟩ := den_int a
  have h0 : φ ((m₁ * mL * ng) • z) = 0 := by
    rw [hφ, show (integralDualSumLattice χ ξ).mkQ (Pi.single j ((m₁ * mL * ng) • z)) = 0 from (Submodule.Quotient.mk_eq_zero _).2 ?_, map_zero]
    refine mem_integralDualSumLattice_iff_latticeFactor.2 fun j' => ?_
    by_cases e : j' = j
    · subst e; rw [Pi.single_eq_same]
      rcases j' with i | i
      · exact nsmul_mem hz _
      · rw [mul_assoc, mul_nsmul']; exact f₁ _ (nsmul_mem hz _)
    · rw [Pi.single_eq_of_ne e]; exact zero_mem _
  have h1 : (integralDualSumLattice χ ξ).mkQ (((m₁ * mL * ng) • z) • g) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (by
    have : ((m₁ * mL * ng) • z) • g = mL • fun j' => (m₁ • z) * (ng • g j') := funext fun j' => by
      simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]; push_cast; ring
    rw [this]; exact fL _ fun j' => mul_mem (nsmul_mem hz _) (fg j'))
  let b : 𝓞 F := ⟨_, hi⟩
  have hb : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a = b • invN (F := F) N := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 F) F (AutomorphicRepresentationsGL.FiniteAdeles₄ F), ← map_mul]
    congr 1; show a = (N : F) * a * (N : F)⁻¹
    rw [mul_comm (N : F) a, mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hN.ne'), mul_one]
  have hφs : ∀ t : AutomorphicRepresentationsGL.FiniteAdeles₄ F, φ (b • t) = b • φ t := fun t => by
    rw [hφ, hφ, Pi.single_smul, map_smul, map_smul]
  rw [map_add, add_smul, map_add, h0, h1, add_zero, add_zero, hb, hφs, ← hn N hN, ← map_smul, smul_assoc]

end MiddleDegreeVanishing.SetEx
end
end

section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt} {ξ : F}

theorem lift_mat (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ0 : ξ ≠ 0)
    (f : ((UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) ⧸ integralDualSumLattice χ ξ) →ₗ[𝓞 F] ((UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) ⧸ integralDualSumLattice χ ξ)) :
    ∃ X : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F), ∀ y, f ((integralDualSumLattice χ ξ).mkQ y) = (integralDualSumLattice χ ξ).mkQ (X *ᵥ y) := by
  choose g hg using lift_col hχ hξ0 f
  refine ⟨Matrix.of fun i j => g j i, fun y => ?_⟩
  have e2 : (Matrix.of fun i j => g j i) *ᵥ y = ∑ j, y j • g j := funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [e2, map_sum]
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => hg j (y j)

theorem nat_cancel {m : ℕ} (hm : 0 < m) {x : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (h : m • x = 0) : x = 0 := by
  have := mul_inv_nat hm x
  rw [nsmul_eq_mul, mul_left_comm, ← nsmul_eq_mul, h, mul_zero] at this
  exact this.symm

theorem mv_single (N : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (j i : UnitaryLift.EvenUnitaryIndex 2) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) :
    (N *ᵥ (Pi.single j a : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F)) i = N i j * a := by
  rw [mulVec_single]; simp

theorem mat_zero (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ0 : ξ ≠ 0) {N : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)}
    (h : ∀ y, N *ᵥ y ∈ integralDualSumLattice χ ξ) : N = 0 := by
  obtain ⟨m, hm, hL⟩ := exists_nsmul_integral_of_mem_integralDualSumLattice hχ hξ0
  refine Matrix.ext fun i j => nat_cancel hm (faith_ad hχ fun a => hχ.int _ ?_)
  have := hL _ (h (Pi.single j a)) i
  rw [mv_single] at this
  convert this using 1
  rw [nsmul_eq_mul, nsmul_eq_mul]; ring

theorem zero_of_inv (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) {x : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (h : ∀ N : ℕ, 0 < N → (invN N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * x ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F) :
    x = 0 := faith_ad hχ fun a => hχ.int _ (by
  obtain ⟨D, hD, hd⟩ := den_ad a
  have := mul_mem hd (h D hD)
  convert this using 1
  conv_lhs => rw [← mul_inv_nat hD x]
  rw [nsmul_eq_mul, nsmul_eq_mul]; ring)

theorem small (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) {U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} (hU : U ∈ nhds (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :
    ∃ n : ℕ, 0 < n ∧ ∀ z ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F, n • z ∈ U := by
  by_contra hc
  push Not at hc
  obtain ⟨W, hWU, hW, h0⟩ := mem_nhds_iff.1 hU
  let t : ℕ → Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := fun n =>
    ((fun x => (invN n.factorial : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * x) ⁻¹' (DefiniteUnitaryGroup.finiteIntegralAdeles F : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) \ W
  have down : ∀ (m n : ℕ) x, 0 < m → (invN (m * n) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * x ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F → (invN n : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * x ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F :=
    fun m n x hm e => by rw [invNat_eq_nsmul_invNat_mul (n := n) hm, smul_mul_assoc]; exact nsmul_mem e m
  have hcl : ∀ n, IsClosed (t n) := fun n => (fin_cpt.isClosed.preimage (continuous_const.mul continuous_id)).sdiff hW
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun n x hx => ⟨down (n + 1) n.factorial x n.succ_pos (by rw [← Nat.factorial_succ]; exact hx.1), hx.2⟩)
    (fun n => by
      obtain ⟨z, hz, hn⟩ := hc n.factorial n.factorial_pos
      refine ⟨n.factorial • z, ?_, fun h => hn (hWU h)⟩
      show (invN n.factorial : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * _ ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F
      rw [mul_smul_comm, mul_inv_nat n.factorial_pos z]; exact hz)
    (fin_cpt.of_isClosed_subset (hcl 0) fun x hx => by
      have := hx.1
      simpa [invN] using this)
    hcl
  have hall : ∀ n, x ∈ t n := Set.mem_iInter.1 hx
  have : x = 0 := zero_of_inv hχ fun N hN => down (N - 1).factorial N x (Nat.factorial_pos _) (by
    rw [mul_comm (N - 1).factorial N, Nat.mul_factorial_pred hN.ne']; exact (hall N).1)
  exact (hall 0).2 (this ▸ h0)

end MiddleDegreeVanishing.SetEx
end
end

section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt} {ξ : F}

theorem star_invNat (N : ℕ) : star (invN N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = invN N := by
  rw [star_alg, star_inv₀, star_natCast]

theorem near (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ : star ξ = -ξ) (hξ0 : ξ ≠ 0)
    (X : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (u : UnitaryShimuraModels.RatModInt →+ UnitaryShimuraModels.RatModInt)
    (hX : ∀ (m : ℕ) (y y' : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F), 0 < m → m • y ∈ integralDualSumLattice χ ξ → m • y' ∈ integralDualSumLattice χ ξ →
      hermitianCharacterPairing₂ χ ξ (m • (X *ᵥ y)) (X *ᵥ y') = u (hermitianCharacterPairing₂ χ ξ (m • y) y')) {N : ℕ} (hN : 0 < N) :
    ∃ a : ℤ, ∀ Y ∈ integralDualSumLattice χ ξ, (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (Xᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * X) - (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • 1) *ᵥ
      ((invN N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • Y) ∈ integralDualSumLattice χ ξ := by
  obtain ⟨a, ha⟩ := UnitaryShimuraModels.PELDatumExistence.PELFormScalarApproximation.ratModInt_exists_int_smul_on_torsion u hN
  refine ⟨a, fun Y hY => ?_⟩
  rw [perf hχ hξ hξ0]
  intro Y' hY'
  rw [psi_skew hχ hξ, neg_eq_zero]
  set S := UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) with hSdef
  set H := Xᴴ * S * X with hH
  set w := (invN N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • Y with hwd
  have hS : S *ᵥ ((S * H - (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • 1) *ᵥ w) = H *ᵥ w - (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • (S *ᵥ w) := by
    rw [mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, hSdef, UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul, Matrix.sub_mulVec,
      Matrix.mul_smul, Matrix.mul_one, smul_mulVec]
  have e1 : herm ξ Y' ((S * H - (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • 1) *ᵥ w) =
      algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ξ * (star Y' ⬝ᵥ (H *ᵥ w)) - (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * herm ξ Y' w := by
    rw [herm, ← hSdef, hS, dotProduct_sub, dotProduct_smul, mul_sub, herm, ← hSdef, smul_eq_mul]; ring
  have hy : N • ((invN N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • Y') = Y' := nsmul_invNat_smul hN Y'
  have hw : N • w = Y := nsmul_invNat_smul hN Y
  have h1 := hX N ((invN N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • Y') w hN (by rw [hy]; exact hY') (by rw [hw]; exact hY)
  rw [hy] at h1
  have hq : N • hermitianCharacterPairing₂ χ ξ Y' w = 0 := by
    rw [← map_nsmul (hermitianCharacterPairing₂ χ ξ Y'), hw]; exact (perf hχ hξ hξ0 Y').1 hY' Y hY
  have h2 : hermitianCharacterPairing₂ χ ξ (N • (X *ᵥ ((invN N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • Y'))) (X *ᵥ w) =
      χ (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ξ * (star Y' ⬝ᵥ (H *ᵥ w))) := by
    rw [map_nsmul, AddMonoidHom.nsmul_apply, psi_apply, herm_mul, ← map_nsmul χ, star_smul, star_invNat, smul_dotProduct,
      smul_eq_mul, mul_left_comm, mul_inv_nat hN]
  rw [h2, ha _ hq] at h1
  rw [psi_apply, e1, map_sub, h1, psi_apply, ← zsmul_eq_mul, map_zsmul, sub_self]

end MiddleDegreeVanishing.SetEx
end
end

end
section
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt} {ξ : F}

theorem ent_near (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ0 : ξ ≠ 0) {T : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)}
    (hT : ∀ N : ℕ, 0 < N → ∃ a : ℤ, ∀ Y ∈ integralDualSumLattice χ ξ, (T - (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • 1) *ᵥ ((invN N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • Y) ∈ integralDualSumLattice χ ξ) :
    ∃ M : ℕ, 0 < M ∧ ∀ N : ℕ, 0 < N → ∃ a : ℤ, ∀ i j,
      (invN N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (M • (T - (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • 1) i j) ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F := by
  obtain ⟨m, hm, f₁⟩ := exists_nsmul_mem_integralDualSumLattice (ξ := ξ) hχ
  obtain ⟨m₂, h₂, f₂⟩ := exists_nsmul_integral_of_mem_integralDualSumLattice hχ hξ0
  refine ⟨m₂ * m, Nat.mul_pos h₂ hm, fun N hN => ?_⟩
  obtain ⟨a, ha⟩ := hT N hN
  refine ⟨a, fun i j => ?_⟩
  have hY : m • (Pi.single j 1 : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) ∈ integralDualSumLattice χ ξ := f₁ _ fun j' => by
    by_cases e : j' = j
    · subst e; simp
    · simp [e]
  have := f₂ _ (ha _ hY) i
  rw [mulVec_smul, mulVec_smul, Pi.smul_apply, Pi.smul_apply, mv_single] at this
  convert this using 1
  simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring

theorem scal (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ0 : ξ ≠ 0) {T : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)}
    (hT : ∀ N : ℕ, 0 < N → ∃ a : ℤ, ∀ Y ∈ integralDualSumLattice χ ξ, (T - (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • 1) *ᵥ ((invN N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • Y) ∈ integralDualSumLattice χ ξ) :
    ∃ ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F, T = ν • 1 ∧ ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles F := by
  obtain ⟨M, hM, ent⟩ := ent_near hχ hξ0 hT
  have off : ∀ i j, i ≠ j → T i j = 0 := fun i j e => nat_cancel hM (zero_of_inv hχ fun N hN => by
    obtain ⟨a, ha⟩ := ent N hN
    simpa [Matrix.sub_apply, Matrix.smul_apply, one_apply_ne e] using ha i j)
  have dg : ∀ i j, T i i = T j j := fun i j => sub_eq_zero.1 (nat_cancel hM (zero_of_inv hχ fun N hN => by
    obtain ⟨a, ha⟩ := ent N hN
    have := sub_mem (ha i i) (ha j j)
    convert this using 1
    simp [Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul]; ring))
  let i₀ : UnitaryLift.EvenUnitaryIndex 2 := .inl 0
  refine ⟨T i₀ i₀, Matrix.ext fun i j => ?_, ?_⟩
  · by_cases e : i = j
    · subst e; simp [dg i i₀]
    · simp [off i j e, one_apply_ne e]
  · show T i₀ i₀ ∈ closure (((algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).comp (algebraMap ℚ F)).range : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    rw [mem_closure_iff_nhds]
    intro t ht
    have hU : (fun x => T i₀ i₀ - x) ⁻¹' t ∈ nhds (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using ht)
    obtain ⟨n, hn, hs⟩ := small hχ hU
    obtain ⟨a, ha⟩ := ent (n * M) (Nat.mul_pos hn hM)
    have h1 := hs _ (ha i₀ i₀)
    have hx : (T - (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • 1) i₀ i₀ = T i₀ i₀ - a := by simp
    have h2 : n • ((invN (n * M) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (M • (T - (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • 1) i₀ i₀)) = T i₀ i₀ - a := by
      rw [← hx]
      calc _ = (n * M) • ((invN (n * M) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (T - (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • 1) i₀ i₀) := by
            simp only [nsmul_eq_mul]; push_cast; ring
        _ = _ := mul_inv_nat (Nat.mul_pos hn hM) _
    rw [Set.mem_preimage, h2, sub_sub_cancel] at h1
    exact ⟨_, h1, (a : ℚ), by simp⟩

theorem exists_similitudeFactor_of_pairing_compatible (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) (hξ : star ξ = -ξ) (hξ0 : ξ ≠ 0)
    (X : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (u : UnitaryShimuraModels.RatModInt →+ UnitaryShimuraModels.RatModInt)
    (hX : ∀ (m : ℕ) (y y' : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F), 0 < m → m • y ∈ integralDualSumLattice χ ξ → m • y' ∈ integralDualSumLattice χ ξ →
      hermitianCharacterPairing₂ χ ξ (m • (X *ᵥ y)) (X *ᵥ y') = u (hermitianCharacterPairing₂ χ ξ (m • y) y')) :
    ∃ ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles F, Xᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * X = ν • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  obtain ⟨ν, e, hν⟩ := scal hχ hξ0 (T := UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (Xᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * X))
    fun N hN => near hχ hξ hξ0 X u hX hN
  refine ⟨ν, hν, ?_⟩
  have := congrArg (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * ·) e
  rwa [← Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at this

end MiddleDegreeVanishing.SetEx
end
end

section
open NumberField Matrix Module Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx

def SimilitudesLiftToAdelicGroup : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt) (ξ : F),
  UnitaryShimuraModels.PELDatumExistence.IsChi χ → star ξ = -ξ → ξ ≠ 0 →
  ∀ (α : ((UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) ⧸ integralDualSumLattice χ ξ) ≃ₗ[𝓞 F] ((UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) ⧸ integralDualSumLattice χ ξ)) (u : UnitaryShimuraModels.RatModInt ≃+ UnitaryShimuraModels.RatModInt),
    (∀ (m : ℕ) (y y' z z' : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F), 0 < m → m • y ∈ integralDualSumLattice χ ξ → m • y' ∈ integralDualSumLattice χ ξ →
      α ((integralDualSumLattice χ ξ).mkQ y) = (integralDualSumLattice χ ξ).mkQ z → α ((integralDualSumLattice χ ξ).mkQ y') = (integralDualSumLattice χ ξ).mkQ z' →
      hermitianCharacterPairing₂ χ ξ (m • z) z' = u (hermitianCharacterPairing₂ χ ξ (m • y) y')) →
    ∃ δ : GUa F, (∀ y, δ • y ∈ integralDualSumLattice χ ξ ↔ y ∈ integralDualSumLattice χ ξ) ∧ ∀ y, (integralDualSumLattice χ ξ).mkQ (δ • y) = α ((integralDualSumLattice χ ξ).mkQ y)

theorem conj_ne {F : Type} [Field F] [NumberField F] [IsCMField F] (j : F →+* ℂ) :
    ComplexEmbedding.conjugate j ≠ j := fun h => by
  have hr : ComplexEmbedding.IsReal j := ComplexEmbedding.isReal_iff.2 h
  exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (InfinitePlace.mk j))
    (InfinitePlace.isReal_mk_iff.2 hr)

theorem settEx_of (hG : SimilitudesLiftToAdelicGroup) : MiddleDegreeVanishing.UnitarySettingExists := by
  intro F _ _ _ _ ⟨a, ha1, m, hm⟩
  obtain ⟨χ, hχ⟩ := UnitaryShimuraModels.PELDatumExistence.ex_chi (k := F)
  obtain ⟨ξ, hξ, hξ0, hξi⟩ := ex_xi (F := F)
  obtain ⟨α, hi, hα⟩ := ex_prim (F := F)
  obtain ⟨dZ, hdZ, hgen⟩ := gen_of hi hα
  obtain ⟨e, he1, he2, he3⟩ := exists_basis_mod_integralDualSumLattice hχ hξ0
  let _ : StarRing (𝓞 F) := ringOfIntegersStarRing₂
  let _ : Module ℚ (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) := finiteAdelicRatModule
  let αO : 𝓞 F := ⟨α, hi⟩
  have hαO : ∀ Q : ℤ[X], ((aeval αO Q : 𝓞 F) : F) = aeval α Q := fun Q => by
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 F) F) αO Q).symm
  have hs : ∀ b : 𝓞 F, algebraMap (𝓞 F) F (star b) = star (algebraMap (𝓞 F) F b) := fun _ => rfl
  let D : MiddleDegreeVanishing.SG.Dat (embeddingCompositum₂ F) :=
  { g := 2 * finrank ℤ (𝓞 F)
    O := 𝓞 F
    g_pos := by rw [RingOfIntegers.rank]; exact Nat.mul_pos two_pos finrank_pos
    rk := rfl
    a := ⟨a, Subring.mem_center_iff.2 fun _ => mul_comm _ _⟩
    t₀ := 1
    m₀ := m
    odd := odd_one
    a_tr := RingOfIntegers.ext (by simpa [hs] using ha1)
    a_mul_star := RingOfIntegers.ext (by simpa [hs] using hm)
    I := F →+* ℂ
    dI := Classical.decEq _
    τ := integerEmbeddingToCompositum
    cardI := by rw [Embeddings.card, RingOfIntegers.rank]
    cI := ComplexEmbedding.conjugate
    τ_c := fun j b => integersToComplex_inj (by
      rw [integersToComplex_tau, integersToComplex_tau]
      exact (IsCMField.complexEmbedding_complexConj F j b).symm)
    cI_ne := conj_ne
    α := αO
    sep := fun j j' h => sep_of hα (by have := congrArg (integersToComplex F) h; rwa [integersToComplex_tau, integersToComplex_tau] at this)
    pol := minpoly ℤ α
    pol_α := RingOfIntegers.ext (by rw [hαO]; exact minpoly.aeval ℤ α)
    pol_map := Polynomial.map_injective (integersToComplex F) integersToComplex_inj (by
      rw [Polynomial.map_map, Polynomial.map_prod]
      have : (integersToComplex F).comp (Int.castRingHom (𝓞 (embeddingCompositum₂ F))) = Int.castRingHom ℂ := RingHom.ext_int _ _
      rw [this, pol_spec hi hα]
      simp [integersToComplex_tau]; rfl)
    dZ := dZ
    dZ_ne_zero := hdZ
    gen := fun b => by
      obtain ⟨Q, hQ⟩ := hgen b
      exact ⟨Q, RingOfIntegers.ext (by rw [hαO, ← hQ]; simp)⟩
    V := UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F
    Λ := integralDualSumLattice χ ξ
    tors := tors hχ
    e := e
    e_mem := he1
    e_span := he2
    e_ind := he3
    ψ := hermitianCharacterPairing₂ χ ξ
    perf := perf hχ hξ hξ0
    ψ_skew := psi_skew hχ hξ
    ψ_adj := psi_adj
    G := GUa F
    G_lin := g_lin
    G_commensurable := exists_nsmul_smul_mem_integralDualSumLattice hχ hξ0
    G_sim := g_sim hχ
    G_full := hG F χ ξ hχ hξ hξ0
    G_faith := g_faith hχ hξ0 }
  exact ⟨{
    k := embeddingCompositum₂ F
    D := D
    eO := RingEquiv.refl _
    orderEquiv_star := fun _ => rfl
    eV := AddEquiv.refl _
    eV_lin := fun b y => funext fun j => smul_apply' b y j
    eG := MulEquiv.refl _
    groupEquiv_smul := fun _ _ => rfl
    Λ_open := by simpa using isOpen_integralDualSumLattice hχ
    Λ_cpt := by simpa using isCompact_integralDualSumLattice hχ hξ0
    ξ := ξ
    ξ_star := hξ
    ξ_im := hξi
    χ := χ
    χ_rat := hχ.rat
    χ_int := fun z hz => hχ.int z hz
    ψ_eq := fun _ _ => rfl
    sC := integersToComplex F
    sC_inj := integersToComplex_inj
    emb := Equiv.refl _
    emb_eq := fun _ _ => rfl }⟩

end MiddleDegreeVanishing.SetEx
end
end

section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SetEx

theorem gFull : SimilitudesLiftToAdelicGroup := by
  intro F _ _ _ χ ξ hχ hξ hξ0 α u hu
  obtain ⟨X, hXa⟩ := lift_mat hχ hξ0 α.toLinearMap
  obtain ⟨X', hXb⟩ := lift_mat hχ hξ0 α.symm.toLinearMap
  simp only [LinearEquiv.coe_coe] at hXa hXb
  have q1 : ∀ y, (integralDualSumLattice χ ξ).mkQ (X *ᵥ (X' *ᵥ y)) = (integralDualSumLattice χ ξ).mkQ y := fun y => by
    rw [← hXa, ← hXb, α.apply_symm_apply]
  have q2 : ∀ y, (integralDualSumLattice χ ξ).mkQ (X' *ᵥ (X *ᵥ y)) = (integralDualSumLattice χ ξ).mkQ y := fun y => by
    rw [← hXb, ← hXa, α.symm_apply_apply]
  have h1 : X * X' = 1 := sub_eq_zero.1 (mat_zero hχ hξ0 fun y => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← mulVec_mulVec]
    exact (Submodule.Quotient.eq _).1 (q1 y))
  have h2 : X' * X = 1 := sub_eq_zero.1 (mat_zero hχ hξ0 fun y => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← mulVec_mulVec]
    exact (Submodule.Quotient.eq _).1 (q2 y))
  have hL : ∀ y, X *ᵥ y ∈ integralDualSumLattice χ ξ ↔ y ∈ integralDualSumLattice χ ξ := fun y => by
    rw [← Submodule.Quotient.mk_eq_zero (integralDualSumLattice χ ξ), ← Submodule.Quotient.mk_eq_zero (integralDualSumLattice χ ξ) (x := y)]
    show (integralDualSumLattice χ ξ).mkQ _ = 0 ↔ (integralDualSumLattice χ ξ).mkQ _ = 0
    rw [← hXa, LinearEquiv.map_eq_zero_iff]
  have hL' : ∀ y, X' *ᵥ y ∈ integralDualSumLattice χ ξ ↔ y ∈ integralDualSumLattice χ ξ := fun y => by
    rw [← Submodule.Quotient.mk_eq_zero (integralDualSumLattice χ ξ), ← Submodule.Quotient.mk_eq_zero (integralDualSumLattice χ ξ) (x := y)]
    show (integralDualSumLattice χ ξ).mkQ _ = 0 ↔ (integralDualSumLattice χ ξ).mkQ _ = 0
    rw [← hXb, LinearEquiv.map_eq_zero_iff]
  obtain ⟨ν, hν, e⟩ := exists_similitudeFactor_of_pairing_compatible hχ hξ hξ0 X u.toAddMonoidHom fun m y y' hm hy hy' =>
    hu m y y' _ _ hm hy hy' (hXa y) (hXa y')
  obtain ⟨ν', hν', e'⟩ := exists_similitudeFactor_of_pairing_compatible hχ hξ hξ0 X' u.symm.toAddMonoidHom fun m y y' hm hy hy' => by
    have a1 : m • (X' *ᵥ y) ∈ integralDualSumLattice χ ξ := by rw [← mulVec_smul]; exact (hL' _).2 hy
    have a2 : m • (X' *ᵥ y') ∈ integralDualSumLattice χ ξ := by rw [← mulVec_smul]; exact (hL' _).2 hy'
    have b1 : α ((integralDualSumLattice χ ξ).mkQ (X' *ᵥ y)) = (integralDualSumLattice χ ξ).mkQ y := by rw [hXa, q1]
    have b2 : α ((integralDualSumLattice χ ξ).mkQ (X' *ᵥ y')) = (integralDualSumLattice χ ξ).mkQ y' := by rw [hXa, q1]
    have := hu m (X' *ᵥ y) (X' *ᵥ y') y y' hm a1 a2 b1 b2
    rw [this]; exact (u.symm_apply_apply _).symm
  have hS : (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = (ν * ν') • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    calc UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) = (X * X')ᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (X * X') := by rw [h1]; simp
      _ = X'ᴴ * (Xᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * X) * X' := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [e, Matrix.mul_smul, Matrix.smul_mul, e', smul_smul]
  have hone : ν * ν' = 1 := by
    have := congrFun (congrFun hS (.inl 0)) (.inr 0)
    simpa [UnitaryLift.EvenFormMatrix] using this.symm
  let νU : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ := ⟨⟨ν, hν⟩, ⟨ν', hν'⟩, Subtype.ext hone, Subtype.ext (by rw [mul_comm]; exact hone)⟩
  let XU : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := ⟨X, X', h1, h2⟩
  exact ⟨⟨XU, νU, e⟩, hL, fun y => (hXa y).symm⟩

end MiddleDegreeVanishing.SetEx

namespace MiddleDegreeVanishing

theorem settEx : MiddleDegreeVanishing.UnitarySettingExists := MiddleDegreeVanishing.SetEx.settEx_of MiddleDegreeVanishing.SetEx.gFull

end MiddleDegreeVanishing
end
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
open Complex Matrix
noncomputable section
namespace MiddleDegreeVanishing.UniformisationPointEquality
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Un _root_.UnitaryShimuraModels.Cl UniformisedCompactification MiddleDegreeVanishing.UnIff
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {p p' : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC}
  {Z Z' : UniformisedCompactification.Frame₃ F} {x x' : GUa F} {s : ℝ}
theorem cplx_of_I {g : ℕ} (T : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ)) (TI : ∀ z, T (I • z) = I • T z) :
    ∃ T₀ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ z, T₀ z = T z := by
  have sm : ∀ (a : ℂ) (z : Fin g → ℂ), a • z = a.re • z + a.im • I • z := fun a z => by
    ext i; simp [Complex.ext_iff]; ring
  exact ⟨⟨T.toAddHom, fun a z => by
    change T _ = a • T z
    rw [sm a z, sm a (T z), map_add, map_smul, map_smul, TI]⟩, fun z => rfl⟩
theorem frameComplexStructure_equivariant {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F} {t : ℚ} (t0 : 0 < t) (ht : γ.valᴴ * UnitaryLift.EvenFormMatrix 2 F * γ.val = (t : F) • UnitaryLift.EvenFormMatrix 2 F)
    {h : UniformisedCompactification.PlacewiseMatrixTwo F} (hd : UniformisedCompactification.detProd h ≠ 0) (hZ : IsNeg Z) (hZ' : Z' = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z) h) (v : HSp F) :
    UniformisationExists₃.gR γ (frameComplexStructure Z v) = frameComplexStructure Z' (UniformisationExists₃.gR γ v) := by
  funext w
  have hh : IsUnit (h w).det := isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.1 hd w (Finset.mem_univ _))
  have e := J_frame (z := Z w) (D := γ.val.map w.embedding) (h := h w) (c := (t : ℂ)) (by exact_mod_cast t0.ne')
    (sim_map ht w) (det_unit (hZ w)) hh
  subst hZ'
  change γ.val.map w.embedding *ᵥ (planeComplexStructure (Z w) *ᵥ v w) =
    planeComplexStructure (γ.val.map w.embedding * Z w * h w) *ᵥ (γ.val.map w.embedding *ᵥ v w)
  rw [mulVec_mulVec, mulVec_mulVec, e]
theorem theta_gamma {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F} {δ : c.D.G} (hx : x'.1 = rationalToAdelicGL₆ γ * x.1 * (c.eG δ).1) (y) :
    thetaX c x' (γ.val *ᵥ y) = δ⁻¹ • thetaX c x y := by
  apply c.eV.injective
  rw [c.groupEquiv_smul]
  simp only [thetaX, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply]
  rw [← UniformisationExists₃.rat_mulVec, mulVec_mulVec, mulVec_mulVec, map_inv]
  congr 1
  have : (x'⁻¹ : GUa F).1 * rationalToAdelicGL₆ γ = ((c.eG δ)⁻¹ : GUa F).1 * (x⁻¹ : GUa F).1 := by
    simp only [Subgroup.coe_inv, hx]; group
  exact congrArg Units.val this
theorem rel_of_rational_translate (u : PtData c p Z x s) (u' : PtData c p' Z' x' s) (hZ : IsNeg Z) {δ : c.D.G} {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F}
    (hγ : γ ∈ GUq F) {h : UniformisedCompactification.PlacewiseMatrixTwo F} (hd : UniformisedCompactification.detProd h ≠ 0) (hZ' : Z' = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z) h)
    (hx : x'.1 = rationalToAdelicGL₆ γ * x.1 * (c.eG δ).1) : MiddleDegreeVanishing.SG.Rel δ p p' := by
  obtain ⟨t, t0, ht⟩ := hγ
  have hJ := frameComplexStructure_equivariant t0 ht hd hZ hZ'
  let TR : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) :=
    u'.jR.toLinearMap ∘ₗ (UniformisationExists₃.gR γ).toLinearMap ∘ₗ u.jR.symm.toLinearMap
  have TRj : ∀ v, TR (u.jR v) = u'.jR (UniformisationExists₃.gR γ v) := fun v => by simp [TR]
  have ivj : ∀ v, I • u.jR v = u.jR (-(frameComplexStructure Z v)) := fun v => by rw [map_neg, u.hJ, neg_neg]
  obtain ⟨T₀, h₀⟩ := cplx_of_I TR fun z => by
    obtain ⟨v, rfl⟩ := u.jR.surjective z
    rw [ivj, TRj, TRj, map_neg, hJ, map_neg, u'.hJ, neg_neg]
  have hT : ∀ v, T₀ (u.jR v) = u'.jR (UniformisationExists₃.gR γ v) := fun v => by rw [h₀, TRj]
  obtain ⟨m, hm, hΛ⟩ := c.D.G_commensurable δ⁻¹
  have hth := theta_gamma (c := c) hx
  have hjT : ∀ y, (m • T₀) (u.jR (archimedeanEmbeddingVector₂ y)) = u'.jR (archimedeanEmbeddingVector₂ (m • (γ.val *ᵥ y))) := fun y => by
    rw [LinearMap.smul_apply, hT, UniformisationExists₃.realAction_archimedeanEmbeddingVector, ← PtData.toComplexCoordinates_apply, ← PtData.toComplexCoordinates_apply, map_nsmul]
  obtain ⟨φ, i⟩ := ex_hom u.h u'.h (m • T₀) fun z hz => by
    obtain ⟨y, rfl⟩ := u.all z hz
    rw [hjT, u'.mem, map_nsmul, hth]
    exact hΛ _ ((u.mem y).1 hz)
  have hφ : ∀ w, Hom.app φ _ (p.μ.η (δ • w)) = p'.μ.η (m • w) := fun w => by
    obtain ⟨y₀, hy₀⟩ := exists_sub_mem_lattice_of_isOpen c x c.Λ_open ((m : ℚ)⁻¹ • δ • w)
    set l := (m : ℚ)⁻¹ • δ • w - thetaX c x y₀ with hl
    have e : δ • w = thetaX c x (m • y₀) + m • l := by
      rw [map_nsmul, ← smul_add, hl, add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]
    have hml : m • l ∈ c.D.Λ := c.D.Λ.toAddSubgroup.nsmul_mem hy₀ m
    have e1 : p.μ.η (m • l) = 0 := (p.μ.ker _).2 hml
    have e2 : p'.μ.η (m • δ⁻¹ • m • l) = 0 := (p'.μ.ker _).2 (hΛ _ hml)
    have e3 : w = δ⁻¹ • (thetaX c x (m • y₀) + m • l) := by rw [← e, inv_smul_smul]
    rw [e, map_add, e1, _root_.add_zero, u.eta, i, hjT, ← u'.eta, map_nsmul, hth]
    conv_rhs => rw [e3, smul_add, smul_add, map_add, e2, _root_.add_zero]
  have ol : IsOrderLinearHom p.i p'.i φ := fun b => HeckeRelationCalculus.ptDet rigid_holds₂ _ _ fun y a ha hy => by
    obtain ⟨y, rfl⟩ := p.μ.surj y a ha hy
    rw [Hom.comp_app, Hom.comp_app, ← smul_inv_smul δ y]
    generalize δ⁻¹ • y = y
    have a1 := p.μ.lin b (δ • y)
    have a2 := p'.μ.lin b (m • y)
    rw [orderActionOnPoints] at a1 a2
    rw [← a1, hφ, ← a2, ← c.D.G_lin, hφ, smul_comm]
  set ρ : ℚ := u'.r * t / u.r with hρ
  have ρ0 : 0 < ρ := div_pos (mul_pos u'.r_pos t0) u.r_pos
  have r0 : (u.r : ℝ) ≠ 0 := by exact_mod_cast u.r_pos.ne'
  have hEE : ∀ v v', u'.E (u'.jR (UniformisationExists₃.gR γ v)) (u'.jR (UniformisationExists₃.gR γ v')) = ρ * u.E (u.jR v) (u.jR v') := fun v v' => by
    rw [u'.form, realForm_similitude_action c ht, u.form, hρ]; push_cast; field_simp
  have npos : 0 < m ^ 2 * ρ.num.toNat := mul_pos (pow_pos hm 2) (by have := Rat.num_pos.2 ρ0; omega)
  refine ⟨m, m ^ 2 * ρ.num.toNat, ρ.den, φ, hm, npos, ρ.den_pos, ol,
    cl_of_form u.h p.inv (invertible_pullback _ p'.inv) u.pe (pairing_pullback p'.inv u'.pe i) npos ρ.den_pos fun z w => ?_, hφ⟩
  obtain ⟨v, rfl⟩ := u.jR.surjective z
  obtain ⟨v', rfl⟩ := u.jR.surjective w
  change _ * u'.E ((m • T₀) (u.jR v)) ((m • T₀) (u.jR v')) = _
  have a : ((ρ.num.toNat : ℕ) : ℝ) = ρ * ρ.den := by
    have : ((ρ.num.toNat : ℕ) : ℤ) = ρ.num := Int.toNat_of_nonneg (Rat.num_pos.2 ρ0).le
    rw [← Int.cast_natCast, this]
    exact_mod_cast (Rat.mul_den_eq_num ρ).symm
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hT, hT, map_nsmul, map_nsmul, LinearMap.smul_apply, hEE, nsmul_eq_mul,
    nsmul_eq_mul]
  push_cast; rw [a]; ring
end MiddleDegreeVanishing.UniformisationPointEquality
theorem MiddleDegreeVanishing.unIff' (un0 : _root_.UnitaryShimuraModels.DifferentialInducesHom) (un : UnitarySimilitudeShimura.AbelianUniformisation) : MiddleDegreeVanishing.UnIff := by
  intro F _ _ _ c p p' Z Z' x x' δ hZ hZ' hU hU'
  obtain ⟨s, hs, un1, -⟩ := un
  obtain ⟨u⟩ := MiddleDegreeVanishing.UniformisationPointEquality.ex_data un0 hs un1 MiddleDegreeVanishing.SG.Done.entry hZ hU
  obtain ⟨u'⟩ := MiddleDegreeVanishing.UniformisationPointEquality.ex_data un0 hs un1 MiddleDegreeVanishing.SG.Done.entry hZ' hU'
  exact ⟨MiddleDegreeVanishing.UniformisationPointEquality.rel_fwd un0 hs u u' hZ', fun ⟨γ, hγ, ⟨h, hd, hZe⟩, hx⟩ => MiddleDegreeVanishing.UniformisationPointEquality.rel_of_rational_translate u u' hZ hγ hd hZe hx⟩
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
theorem orbDense : OrbDense := fun _ _ _ _ Z₀ hZ₀ _ hZ => RationalOrbitDensity.orb_core Z₀ _ hZ₀ hZ
end MiddleDegreeVanishing
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
namespace MiddleDegreeVanishing
namespace AnalyticChartTopology
variable {X : UnitaryShimuraModels.SmallScheme₄}
theorem val_iff (f : X ⟶ Sp ℂ) (x : UniformisedCohomology.Pts f) (U : X.Opens) (a : Γ(X, U)) (W : Set ℂ) :
    (∃ c ∈ W, x.Val U a c) ↔ In (f := f) x U ∧ ev (f := f) U a x ∈ W := by
  constructor
  · rintro ⟨c, hc, h, rfl⟩
    refine ⟨h, ?_⟩
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of _ h]
    exact hc
  · rintro ⟨h, hw⟩
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of _ h] at hw
    exact ⟨_, hw, h, rfl⟩
def topEq (f : X ⟶ Sp ℂ) : ComplexPointsOver f ≃ₜ UniformisedCohomology.Pts f where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨U, a, W, hW, rfl⟩
    have e : id ⁻¹' {x : UniformisedCohomology.Pts f | ∃ c ∈ W, x.Val U a c} = {y : ComplexPointsOver f | In y U ∧ ev U a y ∈ W} :=
      Set.ext fun y => val_iff f y U a W
    have h := UnitarySimilitudeShimura.AutomorphicAmpleness.isOpen_gen (f := f) U a hW
    rw [← e] at h
    exact h
  continuous_invFun := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨U, a, W, hW, rfl⟩
    have e : id ⁻¹' {y : ComplexPointsOver f | In y U ∧ ev U a y ∈ W} = {x : UniformisedCohomology.Pts f | ∃ c ∈ W, x.Val U a c} :=
      Set.ext fun y => (val_iff f y U a W).symm
    have h : IsOpen {x : UniformisedCohomology.Pts f | ∃ c ∈ W, x.Val U a c} :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, a, W, hW, rfl⟩
    rw [← e] at h
    exact h
variable {T : Type} [CommRing T]
theorem in_top {f : Sp T ⟶ Sp ℂ} (y : ComplexPointsOver f) : In y ⊤ := (UnitarySimilitudeShimura.AutomorphicAmpleness.in_iff y ⊤).2 trivial
theorem eval_eq_of_eq_specMap {f : Sp T ⟶ Sp ℂ} (y : ComplexPointsOver f) (φ : T →+* ℂ) (hy : y.1 = specMapOfRingHom₂ φ) (b : T) :
    ev ⊤ ((Scheme.ΓSpecIso (.of T)).inv b) y = φ b := by
  have hin := in_top y
  rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of _ hin]
  obtain ⟨y, h⟩ := y
  obtain rfl : y = specMapOfRingHom₂ φ := hy
  have h' : ⊤ ≤ specMapOfRingHom₂ φ ⁻¹ᵁ ⊤ := hin
  have e : (Sp ℂ).presheaf.map (homOfLE h').op = 𝟙 _ := (Sp ℂ).presheaf.map_id (Opposite.op ⊤)
  have e2 : (specMapOfRingHom₂ φ).appLE ⊤ ⊤ h' = (specMapOfRingHom₂ φ).appTop := (congrArg _ e).trans (Category.comp_id _)
  show (Scheme.ΓSpecIso (.of ℂ)).hom ((specMapOfRingHom₂ φ).appLE ⊤ ⊤ h' _) = _
  rw [e2]
  refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)) _).trans ?_
  show φ ((Scheme.ΓSpecIso (.of T)).hom ((Scheme.ΓSpecIso (.of T)).inv b)) = _
  rw [Iso.inv_hom_id_apply]
theorem eq_of_specMap_eq₅ {R R' : Type} [CommRing R] [CommRing R'] {g g' : R →+* R'} (h : specMapOfRingHom₂ g = specMapOfRingHom₂ g') : g = g' :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)
theorem specMap_comp₁₅ {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (g : R →+* R') (g' : R' →+* R'') :
    specMapOfRingHom₂ (g'.comp g) = specMapOfRingHom₂ g' ≫ specMapOfRingHom₂ g := by
  rw [specMapOfRingHom₂, specMapOfRingHom₂, specMapOfRingHom₂, ← Spec.map_comp]; rfl
variable [Algebra ℂ T]
theorem pt_eq {f : Sp T ⟶ Sp ℂ} (hf : f = specMapOfRingHom₂ (algebraMap ℂ T)) (y : ComplexPointsOver f) :
    ∃ σ : T →ₐ[ℂ] ℂ, y.1 = specMapOfRingHom₂ σ.toRingHom := by
  obtain ⟨y, h⟩ := y
  subst hf
  let φ : T →+* ℂ := (Spec.preimage y).hom
  have e2 : y = specMapOfRingHom₂ φ := (Spec.map_preimage y).symm
  have h3 : φ.comp (algebraMap ℂ T) = RingHom.id ℂ := by
    apply eq_of_specMap_eq₅
    rw [specMap_comp₁₅, ← e2, h]
    exact Spec.map_id _ |>.symm
  exact ⟨{ φ with commutes' := fun c => congrArg (fun g : ℂ →+* ℂ => g c) h3 }, e2⟩
theorem lift_pt (f : X ⟶ Sp ℂ) (a : Sp T ⟶ X) [IsOpenImmersion a] (ha : a ≫ f = specMapOfRingHom₂ (algebraMap ℂ T))
    (y : Sp ℂ ⟶ X) (hy : y ≫ f = 𝟙 _) (hr : y (IsLocalRing.closedPoint ℂ) ∈ Set.range a) :
    ∃ σ : T →ₐ[ℂ] ℂ, specMapOfRingHom₂ σ.toRingHom ≫ a = y := by
  have hsub : Set.range y ⊆ Set.range a := by
    rintro _ ⟨p, rfl⟩
    rwa [show p = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _]
  have hl := IsOpenImmersion.lift_fac a y hsub
  obtain ⟨σ, hσ⟩ := pt_eq (f := a ≫ f) ha ⟨IsOpenImmersion.lift a y hsub, by rw [← Category.assoc, hl, hy]⟩
  exact ⟨σ, by rw [← hσ]; exact hl⟩
theorem cont_Q {n : ℕ} {σ₀ : T →ₐ[ℂ] ℂ} (ch : UnitaryShimuraModels.Chart T n σ₀) {f : Sp T ⟶ Sp ℂ} (Q : (Fin n → ℂ) → ComplexPointsOver f)
    (hQ : ∀ z, (Q z).1 = specMapOfRingHom₂ (ch.σ z).toRingHom) : ContinuousOn Q (Metric.ball 0 ch.r) := by
  intro z hz
  refine UnitarySimilitudeShimura.AutomorphicAmpleness.tendsto_of_aff (W := ⊤) (isAffineOpen_top _) (in_top _) (Eventually.of_forall fun _ => in_top _)
    fun b => ?_
  obtain ⟨b', rfl⟩ : ∃ b', b = (Scheme.ΓSpecIso (.of T)).inv b' :=
    ⟨(Scheme.ΓSpecIso (.of T)).hom b, (Iso.hom_inv_id_apply _ _).symm⟩
  simp only [eval_eq_of_eq_specMap _ _ (hQ _)]
  exact (ch.hol b').continuousOn z hz
theorem chart_open {n : ℕ} {σ₀ : T →ₐ[ℂ] ℂ} (ch : UnitaryShimuraModels.Chart T n σ₀) (f : X ⟶ Sp ℂ) (a : Sp T ⟶ X)
    [IsOpenImmersion a] (ha : a ≫ f = specMapOfRingHom₂ (algebraMap ℂ T)) :
    ∃ (P : (Fin n → ℂ) → UniformisedCohomology.Pts f) (B : Set (Fin n → ℂ)) (N : Set (UniformisedCohomology.Pts f)) (ρ : UniformisedCohomology.Pts f → Fin n → ℂ),
      (∀ z, (P z).1 = specMapOfRingHom₂ (ch.σ z).toRingHom ≫ a) ∧ IsOpen B ∧ IsOpen N ∧ (0 : Fin n → ℂ) ∈ B ∧
      B ⊆ Metric.ball 0 ch.r ∧ ContinuousOn P B ∧ ContinuousOn ρ N ∧ (∀ z ∈ B, P z ∈ N) ∧
      (∀ y ∈ N, ∃ z ∈ B, P z = y) ∧ ∀ z ∈ B, ρ (P z) = z := by
  have ovr : ∀ σ : T →ₐ[ℂ] ℂ, specMapOfRingHom₂ σ.toRingHom ≫ a ≫ f = 𝟙 _ := fun σ => by
    rw [ha, ← specMap_comp₁₅, show σ.toRingHom.comp (algebraMap ℂ T) = RingHom.id ℂ from RingHom.ext σ.commutes]
    exact Spec.map_id _
  let Q : (Fin n → ℂ) → ComplexPointsOver (a ≫ f) := fun z => ⟨specMapOfRingHom₂ (ch.σ z).toRingHom, ovr _⟩
  let m : ComplexPointsOver (a ≫ f) → UniformisedCohomology.Pts f := UniformisedCohomology.Pts.map (f := a ≫ f) a rfl ∘ topEq (a ≫ f)
  have hm : IsOpenEmbedding m := (UniformisedCohomology.stPtsMap.2 _ _ f a).comp (topEq (a ≫ f)).isOpenEmbedding
  obtain ⟨t, ht⟩ := ch.crd
  obtain ⟨Sf, ε, hε, hS⟩ := ch.nhd ch.r ch.pos
  let vl : T → ComplexPointsOver (a ≫ f) → ℂ := fun b y => ev ⊤ ((Scheme.ΓSpecIso (.of T)).inv b) y
  have cv : ∀ b, Continuous (vl b) := fun b =>
    continuous_iff_continuousAt.2 fun y => UnitarySimilitudeShimura.AutomorphicAmpleness.ev_cont _ (in_top y)
  have vQ : ∀ b z, vl b (Q z) = ch.σ z b := fun b z => eval_eq_of_eq_specMap _ _ rfl b
  let ρ₀ : ComplexPointsOver (a ≫ f) → Fin n → ℂ := fun y i => vl (t i) y - σ₀ (t i)
  have cρ : Continuous ρ₀ := continuous_pi fun i => (cv _).sub continuous_const
  let N₀ : Set (ComplexPointsOver (a ≫ f)) := {y | ∀ s ∈ Sf, ‖vl s y - σ₀ s‖ < ε}
  have oN : IsOpen N₀ := by
    have e : N₀ = ⋂ s ∈ Sf, {y | ‖vl s y - σ₀ s‖ < ε} := by ext; simp [N₀]
    rw [e]
    exact isOpen_biInter_finset fun s _ => isOpen_lt ((cv s).sub continuous_const).norm continuous_const
  have cQ : ContinuousOn Q (Metric.ball 0 ch.r) := cont_Q ch Q fun _ => rfl
  have : Nonempty (ComplexPointsOver (a ≫ f)) := ⟨Q 0⟩
  let em := hm.toOpenPartialHomeomorph m
  have hinv : ∀ y, em.symm (m y) = y := fun y => hm.toOpenPartialHomeomorph_left_inv
  have htgt : ∀ y, m y ∈ em.target := fun y => by
    rw [hm.toOpenPartialHomeomorph_target]; exact ⟨y, rfl⟩
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) ch.r := Metric.mem_ball_self ch.pos
  refine ⟨fun z => m (Q z), Metric.ball 0 ch.r ∩ Q ⁻¹' N₀, m '' N₀, fun y => ρ₀ (em.symm y), fun z => rfl,
    cQ.isOpen_inter_preimage Metric.isOpen_ball oN, hm.isOpenMap _ oN, ⟨h0, fun s _ => ?_⟩,
    Set.inter_subset_left, ?_, ?_, fun z hz => ⟨_, hz.2, rfl⟩, ?_, ?_⟩
  · rw [vQ, ch.ctr]; simpa using hε
  · exact hm.continuous.comp_continuousOn (cQ.mono Set.inter_subset_left)
  · refine cρ.comp_continuousOn (em.continuousOn_symm.mono ?_)
    rintro _ ⟨y, -, rfl⟩
    exact htgt y
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨σ', hσ⟩ := pt_eq ha y
    have hv : ∀ b, vl b y = σ' b := fun b => eval_eq_of_eq_specMap _ _ hσ b
    obtain ⟨z, hz, e⟩ := hS σ' fun s hs => by
      have := hy s hs
      rwa [hv] at this
    rw [min_self] at hz
    have eQ : Q z = y := Subtype.ext (by rw [hσ]; show specMapOfRingHom₂ _ = _; rw [e])
    exact ⟨z, ⟨hz, by rw [Set.mem_preimage, eQ]; exact hy⟩, congrArg m eQ⟩
  · intro z hz
    funext i
    show ρ₀ (em.symm (m (Q z))) i = z i
    rw [hinv]
    show vl (t i) (Q z) - σ₀ (t i) = z i
    rw [vQ, ht z hz.1 i]
    ring
end AnalyticChartTopology
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Topology
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace ContinuousInjectiveLocalInverse
open InvarianceOfDomainLocalHomeo AnalyticChartTopology NormalizedFrameContinuity RationalStabilizerTriviality NegativeFrameRationalAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem loc_of {e : ℕ} (he : e = 4 * Fintype.card (InfinitePlace F)) {Y : Type} [TopologicalSpace Y]
    {r : ℝ} {g : (Fin e → ℂ) → UniformisedCompactification.PlacewiseMatrixTwo F} (hg : ∀ z ∈ Metric.ball 0 r, UniformisedCompactification.InDom (g z))
    (cg : ContinuousOn g (Metric.ball 0 r)) (ig : Set.InjOn g (Metric.ball 0 r)) (ζ₀ : HermitianSymmetricDomain F) (h0 : g 0 = ζ₀.1)
    {u : HermitianSymmetricDomain F → Y} {P : (Fin e → ℂ) → Y} {B : Set (Fin e → ℂ)} {N : Set Y} {ρ : Y → Fin e → ℂ}
    (hu : ∀ z (h : z ∈ Metric.ball 0 r), u ⟨g z, hg z h⟩ = P z) (oB : IsOpen B) (oN : IsOpen N)
    (hB0 : 0 ∈ B) (hB : B ⊆ Metric.ball 0 r) (cP : ContinuousOn P B) (cρ : ContinuousOn ρ N) (hm : ∀ z ∈ B, P z ∈ N)
    (hs : ∀ y ∈ N, ∃ z ∈ B, P z = y) (hl : ∀ z ∈ B, ρ (P z) = z) :
    ∃ E : OpenPartialHomeomorph (HermitianSymmetricDomain F) Y, ζ₀ ∈ E.source ∧ Set.EqOn u E E.source := by
  classical
  let s : (Fin e → ℂ) → HermitianSymmetricDomain F := fun z => if h : UniformisedCompactification.InDom (g z) then ⟨g z, h⟩ else ζ₀
  have hs1 : ∀ z ∈ B, (s z).1 = g z := fun z hz => by simp only [s, dif_pos (hg z (hB hz))]
  have hfin : Module.finrank ℝ (Fin e → ℂ) = Module.finrank ℝ (UniformisedCompactification.PlacewiseMatrixTwo F) := by
    rw [finrank_mat, he, Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
    ring
  have ho : ∀ B' ⊆ B, IsOpen B' → IsOpen (s '' B') := fun B' hB' oB' => by
    have h1 := open_image hfin oB' (cg.mono (hB'.trans hB)) (ig.mono (hB'.trans hB))
    have e1 : s '' B' = Subtype.val ⁻¹' (g '' B') := by
      ext ζ
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (hs1 z (hB' hz)).symm⟩
      · rintro ⟨z, hz, e⟩
        exact ⟨z, hz, Subtype.ext ((hs1 z (hB' hz)).trans e)⟩
    rw [e1]
    exact h1.preimage continuous_subtype_val
  have cs : ContinuousOn s B := IsInducing.subtypeVal.continuousOn_iff.2
    ((cg.mono hB).congr fun z hz => hs1 z hz)
  obtain ⟨E, h1, h2⟩ := loc_homeo oB oN cs ho (fun z hz => by
    rw [← hu z (hB hz)]
    exact congrArg u (Subtype.ext (hs1 z hz))) cP cρ hm hs hl
  exact ⟨E, by rw [h1]; exact ⟨0, hB0, Subtype.ext ((hs1 0 hB0).trans h0)⟩, h2⟩
end ContinuousInjectiveLocalInverse
open AnalyticChartTopology NormalizedFrameContinuity RationalStabilizerTriviality NegativeFrameRationalAction in
theorem localUniformisation_of_lifts_of_relation_of_smooth (uh : UniformisationHolomorphicLifts) (ui : UnIff) (sm : SmU) : UniformisationLocalHomeomorph₂ := by
  intro F _ _ _ c i S hF u hu x
  refine IsLocalHomeomorph.mk _ fun ζ₀ => ?_
  have hsm := sm F c i S hF
  obtain ⟨A, _, _, a, ho, hp, ha, hst⟩ :=
    UnitarySimilitudeShimura.UniformisationPurity.std_rel S.f (4 * Fintype.card (InfinitePlace F)) ((u ζ₀ x).1 (IsLocalRing.closedPoint ℂ))
  obtain ⟨σ₀, hσ₀⟩ := lift_pt S.f a ha (u ζ₀ x).1 (u ζ₀ x).2 hp
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := ℂ) (S := A) (4 * Fintype.card (InfinitePlace F))
  have : Algebra.FinitePresentation ℂ A := Algebra.IsStandardSmooth.finitePresentation
  have : Algebra.FiniteType ℂ A := inferInstance
  obtain ⟨ch, x', v, dv, hv⟩ := uh F c i S A (4 * Fintype.card (InfinitePlace F)) a σ₀ ha hF
  obtain ⟨P, B, N, ρ, hP, oB, oN, hB0, hB, cP, cρ, hm, hs, hl⟩ := chart_open ch S.f a ha
  have h0 := hB hB0
  have e0 : specMapOfRingHom₂ (ch.σ 0).toRingHom ≫ a = (u ζ₀ x).1 := by rw [ch.ctr]; exact hσ₀
  have lc := MiddleDegreeVanishing.SG.Done.levelStructureCalculus_holds₃
  obtain ⟨γ, hγ, ⟨hh, -, hf⟩, k, hk, hx⟩ := (pt_eq_iff ui lc c i S (hv 0 h0).1 (neg_std ζ₀) (hv 0 h0).2 (hu ζ₀ x)).1 e0
  let G : GUq F := ⟨γ, hγ⟩
  have nZ : ∀ z ∈ Metric.ball 0 ch.r, UniformisedCompactification.IsNeg (UniformisedCompactification.actF γ.val (v z)) := fun z hz => neg_act G (hv z hz).1
  have hg : ∀ z ∈ Metric.ball 0 ch.r, UniformisedCompactification.InDom (frameNorm (UniformisedCompactification.actF γ.val (v z))) := fun z hz => frameNorm_dom (nZ z hz)
  have key : ∀ z (h : z ∈ Metric.ball 0 ch.r), u ⟨_, hg z h⟩ x = P z := fun z h => Subtype.ext <| by
    rw [hP]
    obtain ⟨h2, d2, e2⟩ := std_frameNorm (nZ z h)
    exact ((pt_eq_iff ui lc c i S (hv z h).1 (neg_std ⟨_, hg z h⟩) (hv z h).2 (hu _ x)).2
      ⟨γ, hγ, ⟨h2, d2, e2⟩, k, hk, hx⟩).symm
  have cv : ContinuousOn v (Metric.ball 0 ch.r) := dv.continuousOn
  have ca : ContinuousOn (fun z => UniformisedCompactification.actF γ.val (v z)) (Metric.ball 0 ch.r) :=
    continuousOn_pi.2 fun w => (continuous_const.matrix_mul continuous_id).comp_continuousOn
      ((continuous_apply w).comp_continuousOn cv)
  have ig : Set.InjOn (fun z => frameNorm (UniformisedCompactification.actF γ.val (v z))) (Metric.ball 0 ch.r) := fun z hz z' hz' e => by
    have e1 : P z = P z' := by
      rw [← key z hz, ← key z' hz']
      exact congrArg (fun ζ => u ζ x) (Subtype.ext e)
    have e2 := congrArg Subtype.val e1
    rw [hP, hP] at e2
    have e4 := eq_of_specMap_eq₅ ((cancel_mono a).1 e2)
    exact ch.inj hz hz' (DFunLike.ext _ _ fun b => congrArg (fun g : A →+* ℂ => g b) e4)
  exact ContinuousInjectiveLocalInverse.loc_of rfl hg (cont_frameNorm ca nZ) ig ζ₀ (frameNorm_eq hf) key oB oN hB0 hB cP cρ hm hs hl
end MiddleDegreeVanishing
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
theorem heckeMapEtale_of (hf : MiddleDegreeVanishing.SG.HeckeMapsOverField) : HeckeMapsEtale.HeckeMapEtale := by
  intro k _ _ D i i' δ s₀ S S' hs hK hM
  obtain ⟨a, h1, -, h3, h4, -⟩ := hf k D i i' δ ℂ s₀ S S' hs hK hM fun x hx => isUnit_iff_ne_zero.2 hx
  exact ⟨a, h1, h3, fun p p' u u' x hr hL hL' hx => h4 ℂ (RingHom.id ℂ) p p' u u' x hr hL hL' hx⟩
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Complex Module
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
open UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem archimedeanEmbedding_injective : Function.Injective (archimedeanEmbeddingVector₂ : (UnitaryLift.EvenUnitaryIndex 2 → F) → HSp F) := fun y y' h => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  funext i
  exact w.embedding.injective (congrFun (congrFun h w) i)
theorem mul_archimedeanEmbedding (a : F) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : mulH a (archimedeanEmbeddingVector₂ y) = archimedeanEmbeddingVector₂ (a • y) := by
  funext w i; simp [archimedeanScalarMul_apply, archimedeanEmbeddingVector₂]
theorem exists_iota (c : UnitarySimilitudeSetting F) {Z : Frame₃ F} (hZ : IsNeg Z) :
    ∃ ι : HSp F ≃ₗ[ℝ] (Fin c.D.g → ℂ), ∀ v, ι (frameComplexStructure Z v) = -(I • ι v) := by
  obtain ⟨ι, hι⟩ := _root_.UnitaryShimuraModels.UniformisationSurjectivity.exists_linearEquiv_complexStructure (-(frameComplexStructure Z)) (by
    refine LinearMap.ext fun Y => ?_
    have := LinearMap.congr_fun (frameComplexStructure_sq hZ) Y
    simp only [Module.End.mul_apply, LinearMap.neg_apply, map_neg, neg_neg] at this ⊢
    exact this) c.D.g (finrank_H_g c)
  refine ⟨ι, fun v => ?_⟩
  have := hι v
  rw [LinearMap.neg_apply, map_neg] at this
  rw [← this, neg_neg]
theorem isLat_of {g : ℕ} (ι : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (hg : finrank ℝ (HSp F) = 2 * g) (L : Submodule ℤ (UnitaryLift.EvenUnitaryIndex 2 → F))
    (hfg : L.FG) (ht : ∀ y : UnitaryLift.EvenUnitaryIndex 2 → F, ∃ n : ℕ, 0 < n ∧ n • y ∈ L) :
    UnitarySimilitudeShimura.IsLat (L.map (ι.toLinearMap.toAddMonoidHom.comp archimedeanEmbeddingAddHom).toIntLinearMap) := by
  obtain ⟨-, u₀, hu₀⟩ := _root_.UnitaryShimuraModels.UniformisationSurjectivity.lat_basis L hfg ht
  have hd : finrank ℚ (UnitaryLift.EvenUnitaryIndex 2 → F) = 2 * g := by rw [finrank_rat_eq_finrank_real, hg]
  have hLI : LinearIndependent ℝ (fun l => ι (archimedeanEmbeddingVector₂ (u₀ l))) := (linearIndependent_archimedeanEmbeddingVector u₀).map' ι.toLinearMap (LinearEquiv.ker ι)
  have hcard : Fintype.card (Fin (finrank ℚ (UnitaryLift.EvenUnitaryIndex 2 → F))) = finrank ℝ (Fin g → ℂ) := by
    rw [Fintype.card_fin, hd, ← hg, ι.finrank_eq]
  have hnz : Nonempty (Fin (finrank ℚ (UnitaryLift.EvenUnitaryIndex 2 → F))) := ⟨⟨0, Module.finrank_pos⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hLI hcard
  refine ⟨b.reindex (finCongr hd), ?_⟩
  rw [Module.Basis.range_reindex, coe_basisOfLinearIndependentOfCardEqFinrank, ← hu₀, Submodule.map_span,
    ← Set.range_comp]
  rfl
end MiddleDegreeVanishing.UnIff
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem point_of_torus (un0 : DifferentialInducesHom) (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) (un1 : UnitarySimilitudeShimura.WeilPairingFromForm sg) (un2 : UnitarySimilitudeShimura.RiemannFormAlgebraisation sg)
    {c : UnitarySimilitudeSetting F} {Z : UniformisedCompactification.Frame₃ F} {x : GUa F} (C : Torus c Z x) : ∃ p, IsUniformisedBy₄ c p Z x := by
  obtain ⟨A, f, Lg, e, m, 𝓛, hU, hm, hI, hV, hP⟩ := un2 c.D.g C.Γ C.E C.lat C.rf
  let X : AbS ℂ c.D.g := ⟨A, f, Lg, hU.comm, hU.ab, hU.dim⟩
  have h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g C.Γ e := hU
  obtain ⟨i, hi⟩ := exists_i C h
  have RT := root_holds₃ ℂ c.D.g X
  have CC := clCalc_of_bcEx bcEx_holds ℂ c.D.g c.D.g X X
  have hK𝓛 : ∀ x : X.P ℂ, m • x = 0 → MemPolarisationKernel X 𝓛 x := fun x hx => by
    rw [Lvc.mem_polarisationKernel_iff_weilPairing hI hm hx]
    intro x' hx'
    obtain ⟨a, ha, rfl⟩ := Un.tors_pt h hm hx
    obtain ⟨b, hb, rfl⟩ := Un.tors_pt h hm hx'
    have W := Un.pair_W h hP hm ha hb
    obtain ⟨n, hn⟩ := C.rf.1.int a ha b hb
    have e1 : sg * ((m : ℝ) • C.E) a b / (m : ℝ) = ((sg * n : ℝ)) := by
      have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      rw [LinearMap.smul_apply, LinearMap.smul_apply, hn, smul_eq_mul]
      field_simp
    rw [e1] at W
    have e2 : exp (2 * Real.pi * I * ((sg * n : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      rcases hsg with e0 | e0
      · exact ⟨n, by rw [e0]; push_cast; ring⟩
      · exact ⟨-n, by rw [e0]; push_cast; ring⟩
    rwa [e2] at W
  obtain ⟨M₀, hM₀, hS⟩ := RT.1 𝓛 m hI hm hK𝓛
  obtain ⟨E₀, -, hP₀, -⟩ := un1 f Lg c.D.g C.Γ e hU M₀ hM₀
  have hE₀ : E₀ = C.E := by
    have cl : SameCl X (tp M₀ m) (tp 𝓛 1) :=
      UniformisationSurjectivity.sc_symm (RosatiCalculusLemmas.inv_tensorPower hI 1) (RosatiCalculusLemmas.inv_tensorPower hM₀ m)
        (UniformisationSurjectivity.sc_trans (RosatiCalculusLemmas.inv_tensorPower hI 1) hI (RosatiCalculusLemmas.inv_tensorPower hM₀ m) (UniformisationSurjectivity.sameCl_tensorPower_one hI) hS)
    have key := Un.form_of_cl h hsg hI hM₀ hP hP₀ one_pos hm cl
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    refine LinearMap.ext₂ fun z w => ?_
    have e1 := key z w
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at e1
    simp only [Nat.cast_one, one_mul] at e1
    exact mul_left_cancel₀ this e1
  subst hE₀
  have hRos₀ : Ros X i M₀ := rosatiOfAdjointForm_holds c.D.g X C.Γ e h sg M₀ _ c.D.O i (fun b => C.T b) hsg hM₀ hP₀ hi C.FormAdjoint
  obtain ⟨μ₀, -⟩ := exists_mark C h sg hsg i hi hP₀
  have hKeq₀ : KEq X M₀ 1 := by
    obtain ⟨ζ, ζi, hw⟩ := μ₀.weil
    exact RT.2.1 M₀ 1 hM₀ one_pos (MiddleDegreeVanishing.SG.LevelGroupActionPolarization.weilPairingPolarisationKernel_holds _ c.D ℂ X M₀ μ₀.η 1 ζ one_pos hM₀ μ₀.ker μ₀.surj ζi hw)
  have RC := rosatiCalculus_of_clCalc (clCalc_of_bcEx bcEx_holds) ℂ c.D.g X c.D.O i
  obtain ⟨M, hM, hSM, hN⟩ := (RC.2.2.2.2 (c.D.a : c.D.O) c.D.t₀ c.D.a.2 c.D.odd c.D.a_tr).2.2 M₀ hM₀ hRos₀
  have hRos : Ros X i M := RC.1 M₀ M hM₀ hM hSM hRos₀
  have hKeq : KEq X M 1 := fun T _ _ x => by
    rw [← hKeq₀ T x]
    exact (CC.2.2.2.2.2.2.1 M₀ M hM₀ hM hSM T x).symm
  have hPM : UnitarySimilitudeShimura.HasWeilPairingOfForm sg X.f X.L C.Γ e M C.E := fun n hn a ha b hb => by
    have W := Un.pair_W h hP₀ hn ha hb
    have W' := LevelGroupActionPolarization.pairCl_holds ℂ c.D.g X M₀ M n _ _ _ hM₀ hM hSM hn (Un.pt_tors h hn ha) (Un.pt_tors h hn hb) W
    rw [Un.pt_eq, Un.pt_eq] at W'
    exact W'
  have hS' : SameCl X 𝓛 (tp M m) :=
    UniformisationSurjectivity.sc_trans hI (RosatiCalculusLemmas.inv_tensorPower hM₀ m) (RosatiCalculusLemmas.inv_tensorPower hM m) hS ((CC.2.2.2.1 M₀ M m hM₀ hM hm).2 hSM)
  have hK𝓛e : KEq X 𝓛 m := fun T _ _ x => by
    rw [CC.2.2.2.2.2.2.1 𝓛 (tp M₀ m) hI (RosatiCalculusLemmas.inv_tensorPower hM₀ m) hS T x,
      CC.2.2.2.2.2.2.2.1 M₀ m hM₀ T x, hKeq₀ T, one_smul]
  have hPos : Pos X M := (RT.2.2 𝓛 M m m hI hM hm hm hK𝓛e hS').1 fun k _ _ sk =>
    GoodReductionJacobian.AbelianSchemePropertyBundle.geomFibreH0Finrank_pos_of_closedImmersionBySections X.f X.bundle 𝓛 hI hV k sk
  obtain ⟨μ, hμ⟩ := exists_mark C h sg hsg i hi hPM
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds ℂ c.D.g X
  obtain ⟨ℓ, hl⟩ := un0.1 c.D.g X d C.Γ e h
  have hK := kottwitz_condition C h un0 hi d ℓ hl
  refine ⟨{ X := X, i := i, L := M, inv := hM, ker := hKeq, nrm := hN, ros := hRos, pos := hPos, kott := hK, μ := μ },
    C.Γ, e, C.jR, h, C.hJ, C.mem, C.all, fun y => ?_⟩
  have := hμ y
  change (μ.η (thetaX c x y)).1 = _
  rw [this, Un.pt_val]
  rfl
end MiddleDegreeVanishing.UnIff
end
end
section
open NumberField Matrix Complex Module
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
open UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem torus_of (c : UnitarySimilitudeSetting F) {Z : Frame₃ F} (x : GUa F) (hZ : IsNeg Z) : Nonempty (Torus c Z x) := by
  obtain ⟨ι, hι⟩ := exists_iota c hZ
  obtain ⟨q, u, hq, hf⟩ := form_split c x
  let jm : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (Fin c.D.g → ℂ) := ι.toLinearMap.toAddMonoidHom.comp archimedeanEmbeddingAddHom
  have hinj : Function.Injective jm := fun a b h => archimedeanEmbedding_injective (ι.injective h)
  let Γ : Submodule ℤ (Fin c.D.g → ℂ) := (adelicPointLattice c x).map jm.toIntLinearMap
  have hmem : ∀ y, ι (archimedeanEmbeddingVector₂ y) ∈ Γ ↔ thetaX c x y ∈ c.D.Λ := fun y => by
    constructor
    · rintro ⟨l, hl, e1⟩
      have : l = y := hinj e1
      exact this ▸ hl
    · exact fun h => ⟨y, h, rfl⟩
  have lat : UnitarySimilitudeShimura.IsLat Γ := isLat_of ι (finrank_H_g c) _ (adelicPointLattice_fg c x c.Λ_cpt) (torsion_exists_nsmul_mem_adelicPointLattice c x)
  let E : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) →ₗ[ℝ] ℝ :=
    (q : ℝ) • (archimedeanRiemannForm c).compl₁₂ ι.symm.toLinearMap ι.symm.toLinearMap
  have hE : ∀ z w, E z w = (q : ℝ) * archimedeanRiemannForm c (ι.symm z) (ι.symm w) := fun _ _ => rfl
  have hEj : ∀ y y', E (ι (archimedeanEmbeddingVector₂ y)) (ι (archimedeanEmbeddingVector₂ y')) = ((q * Algebra.trace ℚ F (skewHermitianForm c y y') : ℚ) : ℝ) := fun y y' => by
    rw [hE, ι.symm_apply_apply, ι.symm_apply_apply, archimedeanRiemannForm_embedding_eq_trace]; push_cast; rfl
  have hJ : ∀ z, ι.symm (I • z) = -(frameComplexStructure Z (ι.symm z)) := fun z => by
    rw [LinearEquiv.symm_apply_eq, map_neg, hι, neg_neg, ι.apply_symm_apply]
  have rf : UnitarySimilitudeShimura.RForm Γ E := by
    refine ⟨⟨fun v => ?_, fun v w => ?_, fun a ha b hb => ?_⟩, fun v hv => ?_⟩
    · rw [hE, archimedeanRiemannForm_self, mul_zero]
    · rw [hE, hE, hJ, hJ]
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
      rw [archimedeanRiemannForm_complexStructure hZ]
    · obtain ⟨y, hy, rfl⟩ := ha
      obtain ⟨y', hy', rfl⟩ := hb
      have h0 := (c.D.perf _).1 hy _ hy'
      have h1 := hf y y'
      rw [h0] at h1
      have h2 : (((q * Algebra.trace ℚ F (skewHermitianForm c y y') : ℚ) : ℚ) : _root_.UnitaryShimuraModels.RatModInt) = 0 :=
        u.injective (by rw [← h1, map_zero])
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h2
      refine ⟨n, ?_⟩
      change E (ι (archimedeanEmbeddingVector₂ y)) (ι (archimedeanEmbeddingVector₂ y')) = _
      rw [hEj, ← hn]; simp
    · have h1 := archimedeanRiemannForm_pos hZ c (Y := ι.symm v) (fun c' => hv (by simpa using congrArg ι c'))
      rw [hE, hJ]
      exact mul_pos (by exact_mod_cast hq) h1
  refine ⟨⟨ι, fun v => hι v, orderAction ι hι c, Γ, E, q, u, lat, rf, hmem, ?_, hEj, ?_, ?_, hf, exists_sub_mem_lattice_of_isOpen c x c.Λ_open,
    finrank_ker_orderAction_kottwitz ι hι c hZ⟩⟩
  · rintro _ ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  · intro b y
    rw [orderAction_apply, mul_archimedeanEmbedding]
  · intro b z w
    obtain ⟨Y, rfl⟩ := ι.surjective z
    obtain ⟨Y', rfl⟩ := ι.surjective w
    rw [orderAction_apply, orderAction_apply, hE, hE, ι.symm_apply_apply, ι.symm_apply_apply, ι.symm_apply_apply,
      ι.symm_apply_apply, archimedeanRiemannForm_scalarMul, c.orderEquiv_star]
end MiddleDegreeVanishing.UnIff
namespace MiddleDegreeVanishing
theorem unSurj (hUN : UnitarySimilitudeShimura.AbelianUniformisation) : UniformisationSurjective₄ := by
  intro F _ _ _ c Z x hZ
  obtain ⟨s, hs, un1, un2⟩ := hUN
  obtain ⟨C⟩ := UnIff.torus_of c x hZ
  exact UnIff.point_of_torus UnitarySimilitudeShimura.un0 s hs un1 un2 C
end MiddleDegreeVanishing
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
open MiddleDegreeVanishing.SG.Done in
theorem uniformisation_of_presentations (po : PresOf) (pc : PresCmp) : UniEnd :=
  have ui : UnIff := unIff' UnitarySimilitudeShimura.un0 UnitarySimilitudeShimura.un
  have us : UniformisationSurjective₄ := unSurj UnitarySimilitudeShimura.un
  have ue : UniformisationExists₃ := uniformisationExists_of_landherr landherr_rank_four UnitarySimilitudeShimura.un0 UnitarySimilitudeShimura.un entry
  have uh : UniformisationHolomorphicLifts := unHol _root_.UnitaryShimuraModels.Done.per object_baseChange_holds₂ ue us ui entry levelStructureCalculus_holds₃ po pc
  have sm : SmU := shimura_smooth_of_orbitDense_of_invarianceOfDomain ⟨shEx, heckeMapEtale_of MiddleDegreeVanishing.SG.main_heckeMapsOverField, levelStructureCalculus_holds₃, entry, relCalc, ue, us, ui, uh⟩ orbDense UniformisedCohomology.invDom
  uniEnd grpEx (vbU ui us ue entry levelStructureCalculus_holds₃ relCalc (localUniformisation_of_lifts_of_relation_of_smooth uh ui sm)) sm MiddleDegreeVanishing.settEx UniformisedCompactification.quasiProjective_open_immersion_finite_holds
end MiddleDegreeVanishing
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
theorem complex_uniformisation : UniEnd := uniformisation_of_presentations presOf presCmp
end MiddleDegreeVanishing
end
end
