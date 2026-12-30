import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.PermutationModuleSplitting
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.ChebotarevElement
import Gln.Functoriality.SmallRank.NumberFields.Towers.CyclotomicTotallyRamified
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DivisionPolynomialFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.BlockStructures

open scoped Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open ArithmeticGroupCohomology (prodGL prodSubgroupPGL localComponentGL)

noncomputable section
namespace DerivedPatching
namespace PermutationModuleMap
variable {F : Fld} [NumberField F]

theorem mem_prodGL_iff₂ {J : ∀ u : TameTaylorWilesSystems.Pl F, Subgroup (TameTaylorWilesSystems.Gv u 2)} {g : ArithmeticGroupCohomology.GLa F 2} : g ∈ prodGL J ↔ ∀ u, localComponentGL u g ∈ J u := by
  simp [prodGL, Subgroup.mem_iInf]

def IwahoriCongruenceLevel₂ (D : Finset (TameTaylorWilesSystems.Pl F)) (w : TameTaylorWilesSystems.Pl F) (u : TameTaylorWilesSystems.Pl F) : Subgroup (TameTaylorWilesSystems.Gv u 2) :=
  if h : u = w then h ▸ PrincipalCongruenceSubgroupAt w else IwahoriLevelOn D u

theorem Jc_self_eq_Cw (D : Finset (TameTaylorWilesSystems.Pl F)) (w : TameTaylorWilesSystems.Pl F) : IwahoriCongruenceLevel₂ D w w = PrincipalCongruenceSubgroupAt w := by simp [IwahoriCongruenceLevel₂]
theorem Jc_eq_Jw_of_ne {D : Finset (TameTaylorWilesSystems.Pl F)} {w u : TameTaylorWilesSystems.Pl F} (h : u ≠ w) : IwahoriCongruenceLevel₂ D w u = IwahoriLevelOn D u := by simp [IwahoriCongruenceLevel₂, h]

theorem Jw_le_integralGL2 (D : Finset (TameTaylorWilesSystems.Pl F)) (u : TameTaylorWilesSystems.Pl F) : IwahoriLevelOn D u ≤ SymplecticTransfer.IntegralGLSubgroup u (Fin 2) := by
  rw [← TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]
  unfold IwahoriLevelOn
  split_ifs
  exacts [TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral _, le_rfl]

theorem Cw_le_Kx (w : TameTaylorWilesSystems.Pl F) : PrincipalCongruenceSubgroupAt w ≤ TameTaylorWilesSystems.Kx w 2 := fun _ h => ((mem_principalCongruenceSubgroupAt w).1 h).1

theorem Jc_le_Jw_of_not_mem {D : Finset (TameTaylorWilesSystems.Pl F)} {w : TameTaylorWilesSystems.Pl F} (hw : w ∉ D) (u : TameTaylorWilesSystems.Pl F) : IwahoriCongruenceLevel₂ D w u ≤ IwahoriLevelOn D u := by
  by_cases e : u = w
  · subst e
    rw [Jc_self_eq_Cw, IwahoriLevelOn, if_neg hw]
    exact Cw_le_Kx u
  · rw [Jc_eq_Jw_of_ne e]

theorem isOpen_iwahoriLevelOn (D : Finset (TameTaylorWilesSystems.Pl F)) (u : TameTaylorWilesSystems.Pl F) : IsOpen (IwahoriLevelOn D u : Set (TameTaylorWilesSystems.Gv u 2)) := by
  unfold IwahoriLevelOn
  split_ifs
  exacts [TameTaylorWilesSystems.A2.par_open _, TameTaylorWilesSystems.A2.par_open _]

theorem lev (D : Finset (TameTaylorWilesSystems.Pl F)) {w : TameTaylorWilesSystems.Pl F} (hw : w ∉ D) : ArithmeticGroupCohomology.IsLev (IwahoriCongruenceLevel₂ D w) := by
  refine ⟨fun u => ⟨?_, (Jc_le_Jw_of_not_mem hw u).trans (Jw_le_integralGL2 D u)⟩, (D.finite_toSet.union (Set.finite_singleton w)).subset fun u hu => ?_⟩
  · by_cases e : u = w
    · subst e; rw [Jc_self_eq_Cw]; exact isOpen_Cw u
    · rw [Jc_eq_Jw_of_ne e]; exact isOpen_iwahoriLevelOn D u
  · by_contra c
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff, not_or] at c
    apply hu
    rw [Jc_eq_Jw_of_ne c.2, IwahoriLevelOn, if_neg c.1, TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]

def redL (D : Finset (TameTaylorWilesSystems.Pl F)) {w : TameTaylorWilesSystems.Pl F} (hw : w ∉ D) :
    prodGL (IwahoriLevelOn D) →* GL (Fin 2) (IsLocalRing.ResidueField (w.adicCompletionIntegers F)) :=
  (residueGLHom w).comp
    ((localComponentGL w).comp (prodGL (IwahoriLevelOn D)).subtype |>.codRestrict (TameTaylorWilesSystems.Kx w 2) fun g => by
      have := mem_prodGL_iff₂.1 g.2 w
      rwa [IwahoriLevelOn, if_neg hw] at this)

theorem redL_ker (D : Finset (TameTaylorWilesSystems.Pl F)) {w : TameTaylorWilesSystems.Pl F} (hw : w ∉ D) (g : prodGL (IwahoriLevelOn D)) (h : redL D hw g = 1) :
    g.1 ∈ prodGL (IwahoriCongruenceLevel₂ D w) := mem_prodGL_iff₂.2 fun u => by
  by_cases e : u = w
  · subst e
    rw [Jc_self_eq_Cw]
    exact ⟨_, h, rfl⟩
  · rw [Jc_eq_Jw_of_ne e]
    exact mem_prodGL_iff₂.1 g.2 u

theorem idx_dvd (D : Finset (TameTaylorWilesSystems.Pl F)) {w : TameTaylorWilesSystems.Pl F} (hw : w ∉ D) :
    (prodSubgroupPGL (IwahoriCongruenceLevel₂ D w)).relIndex (prodSubgroupPGL (IwahoriLevelOn D)) ∣
      (Ideal.absNorm w.asIdeal ^ 2 - 1) * (Ideal.absNorm w.asIdeal ^ 2 - Ideal.absNorm w.asIdeal) := by
  have hf : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers F)) :=
    Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res, Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)
  letI := Fintype.ofFinite (IsLocalRing.ResidueField (w.adicCompletionIntegers F))
  have h := rel_dvd (prodGL (IwahoriLevelOn D)) (prodGL (IwahoriCongruenceLevel₂ D w)) Matrix.ProjGenLinGroup.mk (redL D hw) (redL_ker D hw)
  rw [Matrix.card_GL_field, ← Nat.card_eq_fintype_card, AutomorphyLiftingStatement.card_res, Fin.prod_univ_two] at h
  unfold ArithmeticGroupCohomology.prodSubgroupPGL
  simpa using h

theorem idx_cop {l q n : ℕ} (hl : l.Prime) (h : ¬ l ∣ q * (q ^ 2 - 1)) (hn : n ∣ (q ^ 2 - 1) * (q ^ 2 - q)) : ¬ l ∣ n := by
  intro c
  have h1 : ¬ l ∣ q := fun e => h (e.mul_right _)
  have h2 : ¬ l ∣ q ^ 2 - 1 := fun e => h (e.mul_left _)
  have h3 : q ^ 2 - q = q * (q - 1) := by
    rw [Nat.mul_sub, mul_one, sq]
  have h4 : q - 1 ∣ q ^ 2 - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow q 1 2
  rcases (hl.dvd_mul).1 (c.trans hn) with e | e
  · exact h2 e
  · rw [h3] at e
    rcases (hl.dvd_mul).1 e with e | e
    · exact h1 e
    · exact h2 (e.trans h4)
end PermutationModuleMap

theorem B.auxiliary_places : B.AuxiliaryPlaceExists₄ := by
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
  have hG : h ∈ Gal F := hdec Q hQ lQ (Ine_le_Dec Q hI)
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
open PermutationModuleMap in
theorem top_cohomology_of_neat_auxiliary (hT : GeometricHomologyFinitelyGenerated) (hG : ArithmeticGroupCohomology.GeometryPGL) (hN : ArithmeticGroupCohomology.NeatLevelPGL) (hA : B.AuxiliaryPlaceExists₄) : A1h := by
  intro l _ E F _ D j fd hb hL
  obtain ⟨cmI, -⟩ := PolarisedDeformation.fd_cm F hb.1
  obtain ⟨w, p, hwD, hp, hp2, pw, pw2, hq⟩ := hA l F D Fact.out hL
  have hle : prodGL (IwahoriCongruenceLevel₂ D w) ≤ prodGL (IwahoriLevelOn D) := fun g hg => mem_prodGL_iff₂.2 fun u => Jc_le_Jw_of_not_mem hwD u (mem_prodGL_iff₂.1 hg u)
  have hle' : prodSubgroupPGL (IwahoriCongruenceLevel₂ D w) ≤ prodSubgroupPGL (IwahoriLevelOn D) := Subgroup.map_mono hle
  have hlev := lev D hwD
  have levP : ArithmeticGroupCohomology.IsLevelPGL (prodSubgroupPGL (IwahoriCongruenceLevel₂ D w)) := ⟨Subgroup.map_mono fun g hg => mem_prodGL_iff₂.2 fun u => hlev.1 u |>.2 (mem_prodGL_iff₂.1 hg u),
    IwahoriCongruenceLevel₂ D w, hlev, le_rfl⟩
  have neat : ArithmeticGroupCohomology.IsTorsionFreeLevel (ArithmeticGroupCohomology.rationalToAdelicPGL F) (prodSubgroupPGL (IwahoriCongruenceLevel₂ D w)) := hN F (IwahoriCongruenceLevel₂ D w) w p hp hp2 pw pw2
    (fun k hk i j => by
      rw [Jc_self_eq_Cw] at hk
      exact ((mem_principalCongruenceSubgroupAt w).1 hk).2 i j) (hlev.1 w).2
  obtain ⟨X, -⟩ := hG F _ levP neat
  have l2 : l ≠ 2 := by have := hL.1; omega
  have fin := hT l E _ _ (ArithmeticGroupCohomology.rationalToAdelicPGL F) (prodSubgroupPGL (IwahoriCongruenceLevel₂ D w)) _ X j fd l2
  have hdv := idx_dvd D hwD
  have hc := idx_cop Fact.out hq hdv
  have h0 : (prodSubgroupPGL (IwahoriCongruenceLevel₂ D w)).relIndex (prodSubgroupPGL (IwahoriLevelOn D)) ≠ 0 := fun e => hc (by rw [e]; exact dvd_zero _)
  exact fin_quot (ArithmeticGroupCohomology.rationalToAdelicPGL F) hle' (unit_nat E hc).unit (by simp) h0 j fin

end DerivedPatching
