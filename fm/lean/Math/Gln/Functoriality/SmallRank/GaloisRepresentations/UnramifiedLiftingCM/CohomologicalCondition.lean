import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.AuxiliaryPlace
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.FiniteComponents
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.PowerSeriesFramings
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.IwahoriInclusionTrace
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.TopDegreeFiniteness
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Main
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.HermitianMatrixCells
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.NeatCongruenceSubgroups
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CocyclesAsFunctions

noncomputable section
namespace DerivedPatching.U
section
open scoped Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open ArithmeticGroupCohomology (prodGL prodSubgroupPGL localComponentGL)

theorem B.auxiliary_places : B.AuxiliaryPlaceExists₅ := by
  intro l F _ D hl hL
  have : Fact l.Prime := ⟨hl⟩
  have h5 := hL.lt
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
  have hG : h ∈ Gal F := hL.unr Q hQ lQ hI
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
theorem top_cohomology_of_neat_auxiliary (hT : GeometricHomologyFinitelyGenerated) (hG : ArithmeticGroupCohomology.GeometryPGL) (hN : ArithmeticGroupCohomology.NeatLevelPGL) (hA : B.AuxiliaryPlaceExists₅) : A1h := by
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

open PermutationModuleMap FiniteDetectionOfClasses in
theorem CohomologyFinitenessAnyLevel.fin_any (h1 : ArithmeticGroupCohomology.TopFin) (h2 : ArithmeticGroupCohomology.GeometryPGL) (h3 : ArithmeticGroupCohomology.NeatLevelPGL) (h5 : ArithmeticGroupCohomology.CompTest) (h6 : B.AuxiliaryPlaceExists₅) (l : ℕ) (F : Fld)
    [NumberField F] [IsCMField F] (S T : Type) [CommRing S] [CommRing T] [Algebra S T] (L : ArithmeticGroupCohomology.Level S (ArithmeticGroupCohomology.PGa F))
    (a : L.Act T) (N : Type) [AddCommGroup N] [Module S N] (j : ℕ) (hl : l.Prime) (hL : ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F) (hK : ArithmeticGroupCohomology.IsLevelPGL L.K)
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

theorem cohomology_finite_of_neat_auxiliary (h1 : ArithmeticGroupCohomology.TopFin) (h2 : ArithmeticGroupCohomology.GeometryPGL) (h3 : ArithmeticGroupCohomology.NeatLevelPGL) (_h4 : ArithmeticGroupCohomology.DoubleCosetFinitePGL) (h5 : ArithmeticGroupCohomology.CompTest) (h6 : B.AuxiliaryPlaceExists₅) : A1f := by
  intro l F _ S _ D c I ϖ Y N _ _ j hl hb hL hf hr
  obtain ⟨cmI, -⟩ := PolarisedDeformation.fd_cm F hb.1
  have hlev : ArithmeticGroupCohomology.IsLev (IwahoriLevelOn D) := ⟨fun u => ⟨PermutationModuleMap.isOpen_iwahoriLevelOn D u, PermutationModuleMap.Jw_le_integralGL2 D u⟩,
    D.finite_toSet.subset fun u hu => by
      by_contra cc
      exact hu (by rw [IwahoriLevelOn, if_neg (by simpa using cc), TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃])⟩
  have := CohomologyFinitenessAnyLevel.fin_any h1 h2 h3 h5 h6 l F S _ Y.L Y.a N j hl hL (Y.hK ▸
    ⟨Subgroup.map_mono fun g hg => PermutationModuleMap.mem_prodGL_iff₂.2 fun u => hlev.1 u |>.2 (PermutationModuleMap.mem_prodGL_iff₂.1 hg u), IwahoriLevelOn D, hlev, le_rfl⟩) hf hr
  rwa [FiniteDetectionOfClasses.card_complexPlaces_eq_finrank_realSubfield] at this

end
section
open ArithmeticGroupCohomology DerivedPatching.PrimaryPartComplex MvPolynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation.ca1 PolarisedDeformation.ca2 DerivedPatching.UniversalCoefficients
theorem unramified_cohomologicalCondition_implication (h : A1h) : A1b := by
  intro l _ E F _ D I ϖ Y Y' φ j hfd hBs hLrg hinj
  have := noethO hfd
  have := valuationRing_integers₂ (E := E)
  have : IsPrincipalIdealRing (OE E) := inferInstance
  letI : Algebra (OE E) ℂ := φ.toAlgebra
  have H : Cmp Y.a Y'.a (map φ) φ.toAddMonoidHom := compatible_of_pgl2_systems Y Y' φ (map φ) id (fun _ => rfl) (fun s => map_C _ _)
    (fun w => map_X _ _) φ.toAddMonoidHom (fun s x => map_mul φ s x) (fun w _ y _ x => by simp)
  exact core (ι := ArithmeticGroupCohomology.rationalToAdelicPGL F) Y.a Y'.a (level_character_eq_one Y) (level_character_eq_one Y') (Y.hK.trans Y'.hK.symm) hinj H
    (fun i => by rw [Y.hK]; exact h l E F D i hfd hBs hLrg) j

end
section
open scoped Classical
open ArithmeticGroupCohomology MvPolynomial LocalLiftingRing DerivedPatching.IwahoriInclusionTrace
theorem unramified_iwahori_to_spherical_level (hf : A1f) : A1l := by
  intro l _ E F _ D I ϖ v Y₀ Y₁ a₀ a₁ β 𝔟 j _ hB hL hϖ hv hfin hq hoff hne hab hsum
  have hfH := (hf l F (OE E) _ _ _ _ Y₁ (OE E ⧸ 𝔟) j Fact.out hB hL hfin (l_nil hfin)).1
  have habN : (Ideal.absNorm v.1.asIdeal : OE E ⧸ 𝔟) = 1 := by
    have := Ideal.Quotient.eq.2 hq
    simpa using this
  obtain ⟨e₀⟩ := DerivedPatching.PrimaryPartComplex.hEq Y₀.a (OE E ⧸ 𝔟) (rationalToAdelicPGL F) j
  obtain ⟨e₁⟩ := DerivedPatching.PrimaryPartComplex.hEq Y₁.a (OE E ⧸ 𝔟) (rationalToAdelicPGL F) j
  let G : Set (MvPolynomial I (OE E)) := {f | f ∈ supported (OE E) ({v}ᶜ : Set I) ∧ f ∈ DerivedPatching.residualSystemMaximalIdeal (RingHom.id _) a₁}
  have h1 : DerivedPatching.residualSystemMaximalIdeal (RingHom.id _) a₁ = Ideal.span G ⊔ Ideal.span {X v - C (a₁ v)} := maximal_ideal_eq_away_sup_span_X_sub_C (rs E) a₁ v
  have h0 : DerivedPatching.residualSystemMaximalIdeal (RingHom.id _) a₀ = Ideal.span G ⊔ Ideal.span {X v - C (a₀ v)} := by
    refine (maximal_ideal_eq_away_sup_span_X_sub_C (rs E) a₀ v).trans ?_
    congr 2
    ext f
    refine and_congr_right fun hs => ?_
    show rs E (eval₂Hom (RingHom.id _) a₀ f) = 0 ↔ rs E (eval₂Hom (RingHom.id _) a₁ f) = 0
    rw [eval_off a₀ a₁ v hoff hs]
  have hCm : ∀ x : OE E, rs E x = 0 → (C x : MvPolynomial I (OE E)) ∈ Ideal.span G := fun x hx =>
    Ideal.subset_span ⟨Subalgebra.algebraMap_mem _ x, by
      show rs E (eval₂Hom (RingHom.id _) a₁ (C x)) = 0
      simpa using hx⟩
  obtain ⟨d, hd⟩ := (isUnit_of_residue_ne_zero₅ (x := a₁ v - β) (by
    rw [map_sub]; exact sub_ne_zero.2 hne)).exists_left_inv
  obtain ⟨c, hc⟩ := (two_unit (E := E) hL.1).exists_left_inv
  have : Finite ((InhomogeneousCochainComplex₂ (coef Y₁.a (OE E ⧸ 𝔟) (rationalToAdelicPGL F))).H ⊥ j) := Finite.of_equiv _ e₁.toEquiv
  obtain ⟨E', hE'⟩ := core hv Y₀ Y₁ j habN (hϖ _) (G := G) (fun _ hf => hf.1) (α := a₁ v) (β := β) (τ := a₀ v)
    (d := d) (c := c)
    (by
      rw [show (C (a₁ v) * C β - 1 : MvPolynomial I (OE E)) = C (a₁ v * β - 1) by simp]
      exact hCm _ (by rw [map_sub, hab, map_one, sub_self]))
    (by
      rw [show (C (a₁ v) + C β - C (a₀ v) : MvPolynomial I (OE E)) = C (a₁ v + β - a₀ v) by simp]
      exact hCm _ (by rw [map_sub, hsum, sub_self]))
    (by rw [← C_sub, ← C_mul, hd, C_1])
    (by rw [show (2 : MvPolynomial I (OE E)) = C 2 from (map_ofNat C 2).symm, ← C_mul, hc, C_1])
  rw [h1, h0]
  exact exists_primary_addEquiv_trans e₁ e₀.symm E' hE'
end
theorem a1f : A1f := cohomology_finite_of_neat_auxiliary ArithmeticGroupCohomology.topFin ArithmeticGroupCohomology.geoP ArithmeticGroupCohomology.neatLevelPGL₂ ArithmeticGroupCohomology.dCfinP ArithmeticGroupCohomology.compTest B.auxiliary_places
theorem a1b : A1b := unramified_cohomologicalCondition_implication (top_cohomology_of_neat_auxiliary (topH_of ArithmeticGroupCohomology.Top.topFinH) ArithmeticGroupCohomology.geoP ArithmeticGroupCohomology.neatLevelPGL₂ B.auxiliary_places)
theorem a1l : A1l := unramified_iwahori_to_spherical_level a1f
end DerivedPatching.U
