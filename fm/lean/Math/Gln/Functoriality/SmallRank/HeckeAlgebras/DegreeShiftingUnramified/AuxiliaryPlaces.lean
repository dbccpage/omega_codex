import Gln.Functoriality.SmallRank.LinearAlgebra.CommutingMatrices.CommonEigenvectors
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.Statements
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DivisionPolynomialFamily
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.ChebotarevElement
import Gln.Functoriality.SmallRank.NumberFields.Towers.CyclotomicTotallyRamified
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.BlockStructures
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.PermutationModuleSplitting
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.AuxiliaryPlace
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.FiniteComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.AuxiliaryLevel
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.SubquotientExistence
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.FinitenessAnyLevel
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace UnramifiedAuxiliaryPlaces
open _root_.DerivedPatching
export _root_.DerivedPatching (A1b)
namespace B
open _root_.DerivedPatching.B
def AuxiliaryPlaceExists₃ : Prop := ∀ (l : ℕ) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F)), l.Prime → LargeUnramifiedPrimes.Lrg 5 l F →
  ∃ (w : TameTaylorWilesSystems.Pl F) (p : ℕ), w ∉ D ∧ p.Prime ∧ p ≠ 2 ∧ (p : 𝓞 F) ∈ w.asIdeal ∧ (p : 𝓞 F) ∉ w.asIdeal ^ 2 ∧
    ¬ l ∣ Ideal.absNorm w.asIdeal * (Ideal.absNorm w.asIdeal ^ 2 - 1)
end B
end UnramifiedAuxiliaryPlaces

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section

open scoped Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open _root_.ArithmeticGroupCohomology (prodGL prodSubgroupPGL localComponentGL)

noncomputable section
namespace UnramifiedAuxiliaryPlaces
open _root_.DerivedPatching
export _root_.DerivedPatching (A1h GeometricHomologyFinitelyGenerated top_cohomology_of_neat_auxiliary)
namespace PermutationModuleMap
open _root_.DerivedPatching.PermutationModuleMap
variable {F : Fld} [NumberField F]

end PermutationModuleMap

theorem B.auxiliary_places : B.AuxiliaryPlaceExists₃ := by
  intro l F _ D hl hL
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨h5, hdec⟩ := hL
  obtain ⟨Q, hQ, lQ⟩ := AutomorphyLiftingStatement.exists_over hl
  have h2 : IsUnit (2 : ZMod l) := by
    have : ((2 : ℕ) : ZMod l) ≠ 0 := fun c => by
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 l).1 c)
      omega
    exact (isUnit_iff_ne_zero.2 (by simpa using this))
  obtain ⟨g0, hg0⟩ := PolarisedDeformation.ha2.ex_g hl h2.unit
  obtain ⟨h, hI, hc⟩ := PolarisedDeformation.ha.cycTot l hl Q hQ lQ g0
  have hh : (modCyclotomicCharacter l h : ZMod l) = 2 := by
    have := modCyclotomicCharacter_one hc
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    rw [this, hg0]; simp
  have hG : h ∈ Gal F := hdec.unr Q hQ lQ hI
  have fF : FiniteDimensional ℚ F := inferInstance
  obtain ⟨L, fL, hLe, nL⟩ := @CharactersWithLocalConditions.exists_normal (F ⊔ cyc l) (fd_sup fF (fd_cyc hl.pos))
  have hFL : F ≤ L := le_sup_left.trans hLe
  have hCL : cyc l ≤ L := le_sup_right.trans hLe
  set M : ℕ := 2 * l * (discr F).natAbs * ∏ w ∈ D, Ideal.absNorm w.asIdeal with hMdef
  have hM : M ≠ 0 := by
    have d0 : (discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero F)
    have n0 : ∏ w ∈ D, Ideal.absNorm w.asIdeal ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ e =>
      w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hl.ne_zero) d0) n0
  obtain ⟨P, hP, off, -, φ, hφ, hg⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ F L fL
    ⟨hFL, fun x hx y hy => nL x y hy⟩ h hG M.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have := hP
  have MP : (M : Zb) ∉ P := PermutationModuleMap.nat_notin hM hP off
  obtain ⟨p, hp, pP⟩ := exists_prime_under P
  have pM : ¬ p ∣ M := fun c => off p (Nat.mem_primeFactors.2 ⟨hp, c, hM⟩) pP
  have sub : ∀ {a b : ℕ}, M = a * b → (a : Zb) ∉ P := fun {a b} e c => MP (by
    rw [e, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ c)
  obtain ⟨w, hO⟩ : ∃ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Ov w P := ⟨_, TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hP⟩
  have lP : (l : Zb) ∉ P := sub (a := l) (b := 2 * (discr F).natAbs * ∏ w ∈ D, Ideal.absNorm w.asIdeal) (by
    rw [hMdef]; ring)
  have pw : (p : 𝓞 F) ∈ w.asIdeal := (TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver hO p).1 pP
  have hq : (Ideal.absNorm w.asIdeal : ZMod l) = 2 := by
    have e2 := modCyclotomicCharacter_one (Gal_anti hCL hg)
    rw [map_mul, map_inv, inv_mul_eq_one] at e2
    have e1 := modCyclotomicCharacter_frob hP lP hφ
    rw [e2, hh] at e1
    rw [← TameTaylorWilesSystems.HeckeEigensystems.residueCard_eq_absNorm₆ hO, e1]; rfl
  refine ⟨w, p, fun c => ?_, hp, fun c => pM ?_, pw, ?_, PermutationModuleMap.q_mod hl h5 hq⟩
  · have hd : Ideal.absNorm w.asIdeal ∣ M := (Finset.dvd_prod_of_mem _ c).mul_left _
    obtain ⟨b, hb⟩ := hd
    exact sub hb ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver hO _).2 (Ideal.absNorm_mem _))
  · rw [hMdef, c]; exact ((dvd_mul_right _ _).mul_right _).mul_right _
  · have hz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    have hd : ¬ (p : ℤ) ∣ discr F := fun c => pM (by
      rw [hMdef]; exact (Dvd.dvd.mul_left (Int.natCast_dvd.1 c) _).mul_right _)
    have hu : Algebra.IsUnramifiedAt ℤ w.asIdeal :=
      (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F) hz).1 hd w.asIdeal w.isPrime (by simpa using pw)
    exact TotallyRealModularity.P.U.not_sq F w.asIdeal hp pw

end UnramifiedAuxiliaryPlaces

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open _root_.ArithmeticGroupCohomology (prodGL prodSubgroupPGL localComponentGL)

noncomputable section
namespace UnramifiedAuxiliaryPlaces
open _root_.DerivedPatching
export _root_.DerivedPatching (A1f cohomology_finite_of_neat_auxiliary)
open _root_.DerivedPatching.FiniteDetectionOfClasses hiding fin_any in
open PermutationModuleMap in
theorem FiniteDetectionOfClasses.fin_any (h1 : ArithmeticGroupCohomology.TopFin) (h2 : ArithmeticGroupCohomology.GeometryPGL) (h3 : ArithmeticGroupCohomology.NeatLevelPGL) (h5 : ArithmeticGroupCohomology.CompTest) (h6 : B.AuxiliaryPlaceExists₃) (l : ℕ) (F : Fld)
    [NumberField F] [IsCMField F] (S T : Type) [CommRing S] [CommRing T] [Algebra S T] (L : ArithmeticGroupCohomology.Level S (ArithmeticGroupCohomology.PGa F))
    (a : L.Act T) (N : Type) [AddCommGroup N] [Module S N] (j : ℕ) (hl : l.Prime) (hL : LargeUnramifiedPrimes.Lrg 5 l F) (hK : ArithmeticGroupCohomology.IsLevelPGL L.K)
    (hf : Finite N) (hr' : ∃ r, ∀ x : N, l ^ r • x = 0) : Finite (ArithmeticGroupCohomology.coh a N (ArithmeticGroupCohomology.rationalToAdelicPGL F) j) ∧
      (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) < j → Subsingleton (ArithmeticGroupCohomology.coh a N (ArithmeticGroupCohomology.rationalToAdelicPGL F) j)) := by
  obtain ⟨r, hr⟩ := hr'
  obtain ⟨hKle, J, hJ, hJK⟩ := hK
  obtain ⟨w, p, -, hp, hp2, pw, pw2, hq⟩ := h6 l F ∅ hl hL
  have hlev := lev (∅ : Finset (TameTaylorWilesSystems.Pl F)) (Finset.notMem_empty w)
  have hneatEmpty : ArithmeticGroupCohomology.IsTorsionFreeLevel (ArithmeticGroupCohomology.rationalToAdelicPGL F) (prodSubgroupPGL (IwahoriCongruenceLevel₂ (∅ : Finset (TameTaylorWilesSystems.Pl F)) w)) := h3 F (IwahoriCongruenceLevel₂ ∅ w) w p hp hp2 pw pw2
    (fun k hk i j => by
      rw [Jc_self_eq_Cw] at hk
      exact ((mem_principalCongruenceSubgroupAt w).1 hk).2 i j) (hlev.1 w).2
  have neat : ArithmeticGroupCohomology.IsTorsionFreeLevel (ArithmeticGroupCohomology.rationalToAdelicPGL F) (prodSubgroupPGL (IwahoriCongruenceLevel₂ (∅ : Finset (TameTaylorWilesSystems.Pl F)) w) ⊓ L.K) := fun g γ h => hneatEmpty g γ h.1
  obtain ⟨X, -⟩ := h2 F _ (lev_aux hKle hJ hJK w) neat
  exact cov_fin (ArithmeticGroupCohomology.rationalToAdelicPGL F) (ArithmeticGroupCohomology.finLoc_of ArithmeticGroupCohomology.geomRestr ArithmeticGroupCohomology.resInj ArithmeticGroupCohomology.scalInd) (ArithmeticGroupCohomology.finLocI ArithmeticGroupCohomology.resInj ArithmeticGroupCohomology.scalInd) h1 ArithmeticGroupCohomology.scalInd
    h5 L a inf_le_right (normal_aux hKle w) (idx_aux hl hKle hq) X hl N hf hr j


end UnramifiedAuxiliaryPlaces

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section


namespace UnramifiedAuxiliaryPlaces
open _root_.DerivedPatching
theorem finP_of_topFin_geo_neat (h1 : ArithmeticGroupCohomology.TopFin) (h2 : ArithmeticGroupCohomology.GeometryPGL) (h3 : ArithmeticGroupCohomology.NeatLevelPGL) (h5 : ArithmeticGroupCohomology.CompTest) : VH.FiniteAndVanishingAboveDim :=
  fun l F _ _ S T _ _ _ L a N _ _ j => FiniteDetectionOfClasses.fin_any h1 h2 h3 h5 B.auxiliary_places l F S T L a N j
end UnramifiedAuxiliaryPlaces

end
end MiddleDegreeVanishing
end
end
