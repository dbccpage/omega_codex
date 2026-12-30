import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.SplitPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.LubinTate.IntegerRing
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.WeilGroupTrace
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.ProductFunctionOperator
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.CuspidalBaseChange
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.QuadraticCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.SphericalBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.CuspFormStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.ExactnessDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.PrincipalSeriesQuadraticStep
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.LFunctions.Asai.PoleTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.QuadraticFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.InfinityType
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace RankInductionImplications
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction

theorem dvd_card {F : Type} [Field F] [NumberField F] (w : AutomorphicTensorProduct.Pl F) {d : ℕ} (hd : d.Prime) (z : 𝓞 F) (h1 : z ^ d = 1)
    (h2 : z ≠ 1) (h3 : (d : 𝓞 F) ∉ w.asIdeal) (h4 : Nat.card (𝓞 F ⧸ w.asIdeal) ≠ 0) :
    d ∣ Nat.card (𝓞 F ⧸ w.asIdeal) - 1 := by
  have mx : w.asIdeal.IsMaximal := w.isMaximal
  let _ := Ideal.Quotient.field w.asIdeal
  have fin : Finite (𝓞 F ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero h4
  let f := Ideal.Quotient.mk w.asIdeal
  have s0 : ∑ i ∈ Finset.range d, z ^ i = 0 := by
    have e := mul_geom_sum z d
    rw [h1, sub_self] at e
    exact (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 h2)
  have zb : f z ≠ 1 := fun e => h3 (by
    have e2 := congrArg f s0
    rw [map_sum, map_zero] at e2
    simp only [map_pow, e, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at e2
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [f] using e2))
  have z0 : f z ≠ 0 := fun e => by
    have := congrArg f h1
    rw [map_pow, e, zero_pow hd.ne_zero, map_one] at this
    exact zero_ne_one this
  let u : (𝓞 F ⧸ w.asIdeal)ˣ := Units.mk0 (f z) z0
  have := Fact.mk hd
  have o : orderOf u = d := orderOf_eq_prime (Units.ext (by simpa [u, ← map_pow] using congrArg f h1))
    fun e => zb (by simpa [u] using congrArg Units.val e)
  have := Fintype.ofFinite (𝓞 F ⧸ w.asIdeal)
  have c : Nat.card (𝓞 F ⧸ w.asIdeal)ˣ = Nat.card (𝓞 F ⧸ w.asIdeal) - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  rw [← c, ← o]
  exact orderOf_dvd_natCard u

theorem aux_place {k : Fld} [NumberField k] [IsCMField k] (R : Finset (AutomorphicTensorProduct.Pl k)) {d : ℕ} (hd : d.Prime) :
    ∃ s : AutomorphicTensorProduct.Pl k, s ∉ R ∧ AutomorphicTensorProduct.Split s ∧ d ∣ Nat.card (𝓞 k ⧸ s.asIdeal) - 1 := by
  have ne : NeZero (d : Qb) := ⟨by exact_mod_cast hd.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb d
  let F : Fld := IntermediateField.adjoin ℚ {ζ}
  have iz : IsIntegral ℤ ζ := IsIntegral.of_pow hd.pos (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  have fF : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional iz.tower_top
  have nF : NumberField F := CharactersWithLocalConditions.nf F
  have fk : FiniteDimensional ℚ k := inferInstance
  have fK := EllipticTateModule.NonDihedralAuxiliaryChoice.fd_sup fk fF
  obtain ⟨B, hB1, hB2, hB3⟩ := UnitarySimilitudeShimura.E.primes_of R {d}
  obtain ⟨P, hP, hB, hD⟩ := TameTaylorWilesSystems.UnitaryFormTowers.split_place (k ⊔ F) B hB1
  have := hP
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have hDk : Dec P ≤ Gal k := hD.trans (Gal_anti le_sup_left)
  have hDF : Dec P ≤ Gal F := hD.trans (Gal_anti le_sup_right)
  obtain ⟨a1, -⟩ := UnitaryShimuraModels.GenericFibreUniqueness.deg_one k P hDk hp hpP
  obtain ⟨a2, -⟩ := UnitaryShimuraModels.GenericFibreUniqueness.deg_one F P hDF hp hpP
  have dP : (d : Zb) ∉ P := hB d (hB2 d (by simp) hd)
  refine ⟨placeUnderMaximalIdeal₃ k P, hB3 P hB, (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.split_iff k P).2 fun g hg => hDk hg.1, ?_⟩
  have e1 : Nat.card (𝓞 k ⧸ (placeUnderMaximalIdeal₃ k P).asIdeal) = p := a1
  rw [e1, ← (show Nat.card (𝓞 F ⧸ (placeUnderMaximalIdeal₃ F P).asIdeal) = p from a2)]
  let ζF : F := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have iF : IsIntegral ℤ ζF := (CompatibilityTheory.isIntegral_algebraMap_iff (B := Qb) (x := ζF) Subtype.val_injective).1 iz
  let z : 𝓞 F := ⟨ζF, iF⟩
  refine dvd_card (placeUnderMaximalIdeal₃ F P) hd z ?_ ?_ (fun h => dP ((CharactersWithLocalConditions.nat_mem_under F P d).1 h)) ?_
  · apply RingOfIntegers.ext
    apply Subtype.ext
    show ζ ^ d = 1
    exact hζ.pow_eq_one
  · intro e
    have : ζ = 1 := congrArg (fun y : 𝓞 F => ((y : F) : Qb)) e
    exact hζ.ne_one hd.one_lt this
  · rw [show Nat.card (𝓞 F ⧸ (placeUnderMaximalIdeal₃ F P).asIdeal) = p from a2]; exact hp.ne_zero

theorem ex_psi {A : Type} [CommGroup A] [Finite A] [IsCyclic A] {d : ℕ} (hd : d.Prime) (h : d ∣ Nat.card A) :
    ∃ ψ : A →* ℂˣ, ψ ^ d = 1 ∧ ψ ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A)
  have pr := Complex.isPrimitiveRoot_exp d hd.ne_zero
  let c : ℂˣ := pr.isUnit hd.ne_zero |>.unit
  have oc : orderOf c = d := by
    have : IsPrimitiveRoot c d := IsPrimitiveRoot.coe_units_iff.1 (by simpa [c] using pr)
    exact this.eq_orderOf.symm
  have og : orderOf g = Nat.card A := orderOf_eq_card_of_forall_mem_zpowers hg
  let ψ : A →* ℂˣ := monoidHomOfForallMemZpowers hg (g' := c) (by rw [oc, og]; exact h)
  have eg : ψ g = c := monoidHomOfForallMemZpowers_apply_gen hg _
  refine ⟨ψ, MonoidHom.ext fun a => ?_, fun e => ?_⟩
  · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg a)
    rw [MonoidHom.pow_apply, map_zpow, eg, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← oc,
      pow_orderOf_eq_one, one_zpow]
    rfl
  · have : c = 1 := by rw [← eg, e]; rfl
    rw [this, orderOf_one] at oc
    exact hd.one_lt.ne oc

theorem ram_char (x : Pt) {d : ℕ} (hd : d.Prime) (hq : d ∣ x.q - 1) :
    ∃ μ : Chr x, Continuous μ ∧ μ ^ d = 1 ∧ ∃ u : x.Kˣ, WeilDeligneTheory.F.od u = 0 ∧ μ u ≠ 1 := by
  let A : ValuationSubring x.K := x.v.adicCompletionIntegers x.k
  have fin : Finite (IsLocalRing.ResidueField A) :=
    Nat.finite_of_card_ne_zero (by rw [show Nat.card (IsLocalRing.ResidueField A) = x.q from ClassFieldsTheory.LT.card_q x]; have := ClassFieldsTheory.LT.two_le x; omega)
  have := Fintype.ofFinite (IsLocalRing.ResidueField A)
  have cU : Nat.card (IsLocalRing.ResidueField A)ˣ = x.q - 1 := by
    rw [← show Nat.card (IsLocalRing.ResidueField A) = x.q from ClassFieldsTheory.LT.card_q x, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_units]
  obtain ⟨ψ, p1, p2⟩ := ex_psi (A := (IsLocalRing.ResidueField A)ˣ) hd (by rw [cU]; exact hq)
  obtain ⟨ϖ, hϖ⟩ := WeilDeligneTheory.F.ex_pi x.v
  have mem : ∀ a : x.Kˣ, WeilDeligneTheory.F.od a = 0 → a ∈ A.unitGroup := fun a h => (Valuation.mem_unitGroup_iff x.K Valued.v a).2 (WeilDeligneTheory.F.mem_completionUnits_iff_valued.1 (WeilDeligneTheory.F.mem_completionUnits_iff_ord.2 h))
  have mem' : ∀ a : x.Kˣ, a ∈ A.unitGroup → WeilDeligneTheory.F.od a = 0 := fun a h => WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 ((Valuation.mem_unitGroup_iff x.K Valued.v a).1 h))
  have ob : ∀ a : x.Kˣ, WeilDeligneTheory.F.od (a * ϖ ^ (-WeilDeligneTheory.F.od a)) = 0 := fun a => by
    rw [WeilDeligneTheory.F.completion_ord_mul, WeilDeligneTheory.F.completion_ord_zpow, hϖ]; ring
  let t : x.Kˣ → A.unitGroup := fun a => ⟨a * ϖ ^ (-WeilDeligneTheory.F.od a), mem _ (ob a)⟩
  have tm : ∀ a b, t (a * b) = t a * t b := fun a b => Subtype.ext (by
    show a * b * ϖ ^ (-WeilDeligneTheory.F.od (a * b)) = a * ϖ ^ (-WeilDeligneTheory.F.od a) * (b * ϖ ^ (-WeilDeligneTheory.F.od b))
    rw [WeilDeligneTheory.F.completion_ord_mul, neg_add, zpow_add, mul_mul_mul_comm])
  let μ : Chr x := MonoidHom.mk' (fun a => ψ (A.unitGroupToResidueFieldUnits (t a))) fun a b => by
    rw [tm, map_mul, map_mul]
  have t0 : ∀ a (h : WeilDeligneTheory.F.od a = 0), t a = ⟨a, mem a h⟩ := fun a h => Subtype.ext (by
    show a * ϖ ^ (-WeilDeligneTheory.F.od a) = a
    rw [h]; simp)
  refine ⟨μ, ?_, ?_, ?_⟩
  · refine continuous_of_continuousAt_one μ (continuousAt_const (y := (1 : ℂˣ)) |>.congr ?_)
    filter_upwards [(WeilDeligneTheory.F.isOpen_principalUnits₃ x.v (-1)).mem_nhds (one_mem _)] with a ha
    have oa : WeilDeligneTheory.F.od a = 0 := WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 ha.1)
    show 1 = ψ (A.unitGroupToResidueFieldUnits (t a))
    rw [t0 a oa]
    have k1 : (⟨a, mem a oa⟩ : A.unitGroup) ∈ A.unitGroupToResidueFieldUnits.ker := by
      rw [A.ker_unitGroupToResidueFieldUnits]
      show a ∈ A.principalUnitGroup
      rw [A.mem_principalUnitGroup_iff]
      exact ((Valuation.isEquiv_valuation_valuationSubring Valued.v).lt_one_iff_lt_one).1
        (lt_of_le_of_lt ha.2 (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num))
    rw [MonoidHom.mem_ker.1 k1, map_one]
  · refine MonoidHom.ext fun a => ?_
    show (ψ _) ^ d = 1
    rw [← MonoidHom.pow_apply, p1]; rfl
  · obtain ⟨y, hy⟩ : ∃ y, ψ y ≠ 1 := by
      by_contra c
      push Not at c
      exact p2 (MonoidHom.ext c)
    obtain ⟨⟨u, hu⟩, rfl⟩ := A.surjective_unitGroupToResidueFieldUnits y
    refine ⟨u, mem' u hu, ?_⟩
    show ψ (A.unitGroupToResidueFieldUnits (t u)) ≠ 1
    rw [t0 u (mem' u hu)]
    exact hy
end RankInductionImplications
end UnitaryTraceFormula
end
end
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace RankInductionImplications
open UnitarySimilitudeShimura UnitarySimilitudeShimura.FromSplitPrimes CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalCoefficients.Loc (WeilGroupRankOne.weil WeilGroupRankOne.rc)
variable {N l : ℕ} [Fact l.Prime]

lemma zp' {q : ℂ} (q0 : q ≠ 0) (c z : ℂ) (j : ℤ) :
    (q ^ c * q ^ (-z)) ^ (-j) = q ^ ((j : ℂ) * z) * q ^ ((j : ℂ) * (-c)) := by
  rw [← Complex.cpow_add _ _ q0, ← Complex.cpow_int_mul, ← Complex.cpow_add _ _ q0]
  congr 1; push_cast; ring

variable {k : Fld} [NumberField k] [IsCMField k] {ι : Ql l ≃+* ℂ}

theorem tr_sph' (I : AutomorphicTensorProduct.In) (hN : 0 < N) {π : Cusp k (Fin N)} {P : Ideal Zb} (hP : P.IsMaximal)
    {r : Rep N (Ol l)} (ir : IsRep (Gal k) r)
    (fr : HasFrobeniusCharpoly ι k P r (NormalizedHeckePolynomial N (pk k P hP).v (AutomorphicTensorProduct.sat (π.loc (pk k P hP).v))))
    (sph : (π.loc (pk k P hP).v).Sph) (ξ : Fin N → BaseChangeAndInduction.Chr (pk k P hP))
    (hs : supp (cl (x := pk k P hP) (π.loc (pk k P hP).v)) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (ξ i))
    (g : (pk k P hP).W) :
    ι (gen r g).val.trace = ∑ i, chQ (pk k P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g := by
  obtain ⟨-, Z, e1, e2⟩ := (I.glob k N π (pk k P hP).v hN).2.2.2.2.2.2.2.2.2.1 sph
  have e2' : Finset.univ.val.map ξ = Z.map (BaseChangeAndInduction.nu (pk k P hP)) := by
    apply Multiset.map_injective (BaseChangeAndInduction.charClass_injective (x := pk k P hP))
    rw [Multiset.map_map, Multiset.map_map]
    refine (hs.symm.trans e2).trans (Multiset.map_congr rfl fun z _ => ?_)
    rw [normPowCharacter_placeBelow_eq]; rfl
  obtain ⟨p1, p2, -, -⟩ := WeilGroupRankOne.weil.phi (pk k P hP)
  have hF : IsFrob k P (Phi k P)⁻¹ := by
    have d1 := (WeilGroupRankOne.weil.ker (pk k P hP) 1 (one_mem _)).1.2 (one_mem _)
    have d2 := WeilGroupRankOne.weil.mul (pk k P hP) _ p1 _ (inv_mem p1)
    rw [mul_inv_cancel, d1, p2] at d2
    exact (WeilGroupRankOne.weil.ker (pk k P hP) _ (inv_mem p1)).2.1 (by linarith)
  have hu : ∀ g : (pk k P hP).W, (g : G) ∈ LocalInertiaGroup (pk k P hP).k (pk k P hP).P → weilGroupComplexRep hP ι ir g = 1 := fun g hg => by
    show (gen r g).val.map ι = 1
    have : r g = 1 := fr.1 g hg
    simp [gen, this]
  have R := GaloisRepresentationBasics.rho_eq (weilGroupComplexRep hP ι ir) hu g
  have hc : ((weilGroupComplexRep hP ι ir).toHomUnits ⟨_, p1⟩).val.charpoly = GaloisRepresentationBasics.pol ((AutomorphicTensorProduct.sat (π.loc (pk k P hP).v)).map
      fun a => (SymplecticTransfer.qv (pk k P hP).v : ℂ) ^ (((N : ℂ) - 1) / 2) * a) := by
    have e : ((weilGroupComplexRep hP ι ir).toHomUnits ⟨_, p1⟩).val = (gen r (Phi k P)).val.map ι.toRingHom := rfl
    have f := fr.2 _ hF
    rw [inv_inv] at f
    rw [e, Matrix.charpoly_map, f, NormalizedHeckePolynomial, GaloisRepresentationBasics.pol, Multiset.map_map]
    rfl
  rw [← trace_rho hP ι ir, R, GaloisRepresentationBasics.tr_zpow hc, e1, Multiset.map_map, Multiset.map_map]
  show _ = (Finset.univ.val.map fun i => chQ (pk k P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g).sum
  have e3 : (Finset.univ.val.map fun i => chQ (pk k P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g) =
      (Finset.univ.val.map ξ).map fun χ => chQ (pk k P hP) (χ * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g := by
    rw [Multiset.map_map]; rfl
  rw [e3, e2', Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  have hq : (SymplecticTransfer.qv (pk k P hP).v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ (pk k P hP).v).ne'
  have c1 : (1 - (N : ℂ)) / 2 = -(((N : ℂ) - 1) / 2) := by ring
  simp only [Function.comp_apply]
  rw [c1]
  refine (zp' hq _ z _).trans ?_
  rw [chQ, subgroupExtendByZero_coe, MonoidHom.mul_apply, Units.val_mul]
  have o := fun s => ClassFieldsTheory.X.om_recL_eq_nrm ClassFieldsTheory.classFieldTheory_of_reciprocity (y := pk k P hP) s g
  have e4 := o z
  have e5 := o (-(((N : ℂ) - 1) / 2))
  rw [nrm] at e4 e5
  have qc := BaseChangeAndInduction.SupportCharacterSeparation.qc (pk k P hP)
  rw [show (GaloisComparison.qq (pk k P hP).k (pk k P hP).P : ℂ) = (SymplecticTransfer.qv (pk k P hP).v : ℂ) from qc] at e4 e5
  exact (congrArg₂ (· * ·) e4 e5).symm

def Fr (ι : Ql l ≃+* ℂ) (k : Fld) [NumberField k] [IsCMField k] (π : Cusp k (Fin N)) (r : Rep N (Ol l)) : Prop :=
  ∀ (w : AutomorphicTensorProduct.Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k l → (π.loc w).Sph → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (π.loc w)))

lemma fr_at {π : Cusp k (Fin N)} {r : Rep N (Ol l)} (h : Fr ι k π r) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (sph : (π.loc (pk k P hP).v).Sph) : HasFrobeniusCharpoly ι k P r (NormalizedHeckePolynomial N (pk k P hP).v (AutomorphicTensorProduct.sat (π.loc (pk k P hP).v))) :=
  h _ ⟨P, hP, rfl⟩ (fun m => hl ((natCast_mem_placeBelow_iff hP).1 m)) sph

variable {k' : Fld} [NumberField k'] [IsCMField k'] {d : ℕ} {t : G} {σ : k' ≃+* k'} {η : Hecke k} {P : Ideal Zb}

theorem hp_eq (I : AutomorphicTensorProduct.In) (c : CycExt k k' d t σ η) (hd : d.Prime) (uk : AutomorphicTensorProduct.IsUnramifiedCMField k) (uk' : AutomorphicTensorProduct.IsUnramifiedCMField k')
    {π : Cusp k (Fin N)} {π' : Cusp k' (Fin N)} (hN : 0 < N) (u : π.Unitary) (u' : π'.Unitary)
    (wbc : AutomorphicTensorProduct.WBC c.le {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN}) (hP : P.IsMaximal) (hl : loc k P ≤ Gal k')
    (sph : (π.loc (pk k P hP).v).Sph) : (π'.loc (pk k' P hP).v).Sph ∧
      NormalizedHeckePolynomial N (pk k' P hP).v (AutomorphicTensorProduct.sat (π'.loc (pk k' P hP).v)) = NormalizedHeckePolynomial N (pk k P hP).v (AutomorphicTensorProduct.sat (π.loc (pk k P hP).v)) := by
  have L := ((I.locS k k' d t σ η c hd uk uk' {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN} (by simpa [AutomorphicTensorProduct.Unit] using u)
    (by simpa [AutomorphicTensorProduct.Unit] using u')).2 wbc).2 (pk k' P hP).v
  rw [und_pk_eq c.le hP] at L
  obtain ⟨a, b⟩ := L.1 (by simpa [AutomorphicTensorProduct.SphI] using sph)
  refine ⟨by simpa [AutomorphicTensorProduct.SphI] using a, ?_⟩
  have e : AutomorphicTensorProduct.sat (π'.loc (pk k' P hP).v) = AutomorphicTensorProduct.sat (π.loc (pk k P hP).v) := by
    simpa [AutomorphicTensorProduct.satI, fd_one c.le hP hl] using b
  rw [NormalizedHeckePolynomial, NormalizedHeckePolynomial, e, residueCard_eq_of_decomposition_le c.le hP hl]

theorem down (W : WeakGaloisRepresentationsOfCuspForms) (I : AutomorphicTensorProduct.In) (ι : Ql l ≃+* ℂ) (c : CycExt k k' d t σ η) (hd : d.Prime) (uk : AutomorphicTensorProduct.IsUnramifiedCMField k)
    (uk' : AutomorphicTensorProduct.IsUnramifiedCMField k') {π : Cusp k (Fin N)} {π' : Cusp k' (Fin N)} (hN : 0 < N) (rc' : π'.IsRegularAlgebraicConjSelfDual) (u : π.Unitary)
    (u' : π'.Unitary) (wbc : AutomorphicTensorProduct.WBC c.le {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN}) (s : AutomorphicTensorProduct.Pl k) {r : Rep N (Ol l)}
    (ir : IsRep (Gal k) r) (ss : IsSemisimpleOn₂ (Gal k) (gen r)) (hF : Fr ι k π r) :
    IsRep (Gal k') r ∧ IsSemisimpleOn₂ (Gal k') (gen r) ∧ Fr ι k' π' r := by
  obtain ⟨r', ir', ss', -, fr⟩ := W k' l ι N π' hN rc'
  have fr' : Fr ι k' π' r' := fr
  have irk : IsRep (Gal k') r := ⟨fun a ha b hb => ir.1 a (Gal_anti c.le ha) b (Gal_anti c.le hb),
    ir.2.mono (Gal_anti c.le)⟩
  have ssk := GaloisRepresentationBasics.cliff N l k k' (gen r) inferInstance c.le (hom_gen ir.1) ss
  obtain ⟨s', -⟩ := AutomorphicTensorProduct.exists_placeUnder_eq c.le s
  obtain ⟨B, hB⟩ := off_of_finite (k := k) (S := {v | ¬ (π.loc v).Sph})
    ((I.glob k N π s hN).2.2.2.2.2.2.2.2.2.2.2.2 : ∀ᶠ u in Filter.cofinite, (π.loc u).Sph)
  obtain ⟨B', hB'⟩ := off_of_finite (k := k') (S := {v | ¬ (π'.loc v).Sph})
    ((I.glob k' N π' s' hN).2.2.2.2.2.2.2.2.2.2.2.2 : ∀ᶠ u in Filter.cofinite, (π'.loc u).Sph)
  have T : ∀ g ∈ Gal k', (gen r g).val.trace = (gen r' g).val.trace := fun g hg =>
    tr_deg1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) irk ir' (B ∪ B' ∪ {l}) (fun P hP o hD φ hφ => by
      have oB := off_mono (B := B) (fun _ h => by simp [h]) o
      have oB' := off_mono (B := B') (fun _ h => by simp [h]) o
      have ol : (l : Zb) ∉ P := o l (by simp) Fact.out
      have hl : loc k P ≤ Gal k' := fun g hg => hD hg.1
      have sph : (π.loc (pk k P hP).v).Sph := by
        by_contra n; exact hB P hP oB n
      have sph' : (π'.loc (pk k' P hP).v).Sph := by
        by_contra n; exact hB' P hP oB' n
      have f1 := fr_at hF hP ol sph
      have f2 := fr_at fr' hP ol sph'
      rw [(hp_eq I c hd uk uk' hN u u' wbc hP hl sph).2] at f2
      exact Polynomial.map_injective _ ι.injective ((f2.2 φ hφ).symm ▸ f1.2 φ (((frob_iff c.le hP hl).2 φ).1 hφ))) hg
  have X : Iso (Gal k') (gen r') (gen r) := iso_tr ir'.1 irk.1 ss' ssk fun g hg => (T g hg).symm
  refine ⟨irk, ssk, fun w v hw sph => ?_⟩
  have hl : loc k' v.P ≤ Gal k' := inf_le_right
  exact frobeniusPolynomial_of_iso_of_decomposition_le le_rfl v.max hl X (fr' w v hw sph)
end RankInductionImplications
end UnitaryTraceFormula
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.ConjugateSelfDualSatake
variable {k : Fld} [NumberField k] [IsCMField k]

lemma sat_c (I : AutomorphicTensorProduct.In) {N : ℕ} (hN : 0 < N) (P : AutomorphicRepresentationsGL.Cusp k (Fin N)) (hP : P.IsRegularAlgebraicConjSelfDual) :
    ∀ᶠ w in cofinite, AutomorphicTensorProduct.sat (P.loc (cP w)) = (AutomorphicTensorProduct.sat (P.loc w)).map (·⁻¹) := by
  let σ := (IsCMField.complexConj k).toRingEquiv
  have inj : Function.Injective (cP : Pl k → Pl k) := Function.Involutive.injective AutomorphyLiftingStatement.cPl_cPl
  have A := NonSolubleDescent.SatakeConjugation.sat_cj' I σ (AutomorphicTensorProduct.cf P hN)
  have B := inj.tendsto_cofinite.eventually (NonSolubleDescent.SatakeConjugation.sat_dual' I P hN)
  filter_upwards [A, B] with v a b
  have e : AutomorphicRepresentationsGL.plE σ v = cP v := (NonSolubleDescent.SatakeConjugation.below_eq_placeEquiv σ v).symm.trans (UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply v)
  have a' : AutomorphicTensorProduct.sat (P.dual.loc (cP v)) = AutomorphicTensorProduct.sat (P.loc v) := by
    rw [← e, ← hP.2]; exact a
  rw [← a', b, Multiset.map_map]
  simp
end UnitaryTraceFormula.ConjugateSelfDualSatake
namespace UnitaryTraceFormula
open ConjugateSelfDualSatake
theorem conjugateSelfDualPolarisation_holds₃ : ConjugateSelfDualPolarisation := fun k _ _ p _ ι N P r hN hP => by
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have sph : ∀ᶠ w in cofinite, (P.loc w).Sph := BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf P hN)
  refine ⟨sph, fun hR hss hF => ?_⟩
  have hS : (ovP k p ∪ ({w | ¬ (P.loc w).Sph} ∪
      {w | ¬ AutomorphicTensorProduct.sat (P.loc (cP w)) = (AutomorphicTensorProduct.sat (P.loc w)).map (·⁻¹)})).Finite :=
    (UnitarySimilitudeShimura.E.finite_over _ Fact.out).union ((Filter.eventually_cofinite.1 sph).union
      (Filter.eventually_cofinite.1 (sat_c I hN P hP)))
  refine conjSelfDual_of_satake_conjPlace_eq_inv ι hN hR hss (fun w => AutomorphicTensorProduct.sat (P.loc w)) hS (fun w hw => ?_) fun w v hw => ?_
  · by_contra h
    exact hw (.inr (.inr h))
  · refine hF w v (fun h => hw (.inl h)) ?_
    by_contra h
    exact hw (.inr (.inl h))
end UnitaryTraceFormula
end
end
section
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace RamifiedTwistIsobaric
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] {N : ℕ}

theorem localCharacter_ne_unramified {η : Hecke k} {v : AutomorphicTensorProduct.Pl k} {x : (Fv k v)ˣ} (hx : ‖x.val‖ = 1) (hn : η.loc v x ≠ 1) (z : ℂ) :
    lch η v ≠ nu (ptV k v) z := fun e => hn (by
  have := BaseChangeAndInduction.TwistActionPoleCount.absValuePow_unramified v z x hx
  exact (congrArg (fun f => f x) e).trans this)

theorem tw_ne (G : BaseChangeAndInduction.Glob) {π : Cusp k (Fin N)} (hN : 0 < N) {η : Hecke k} {v : AutomorphicTensorProduct.Pl k}
    (hs : (π.loc v).Sph) (hη : ∀ z, lch η v ≠ nu (ptV k v) z) : AutomorphicTensorProduct.cf (π.tw η) hN ≠ AutomorphicTensorProduct.cf π hN := by
  intro h
  have h' : π.tw η = π := eq_of_heq (Sigma.mk.inj_iff.1 (Subtype.ext_iff.1 h)).2
  have g := G k N π v hN
  obtain ⟨Z, -, hZ⟩ := (g.2.2.2.2.2.2.2.2.2.1 hs).2
  have e1 : tw (lch η v) (localComponentClass π v) = localComponentClass π v := by rw [← ((g.2.2.2.2.2.2.2.1 η).1), h']
  have hdm' : 0 < dm (localComponentClass π v) := UnitarySimilitudeShimura.SupercuspidalBaseChange.dim_localComponentClass_pos₂ G π v hN
  have e2 := supp_tw (continuous_heckeChar_localChar η v) hdm'
  rw [e1, hZ, Multiset.map_map] at e2
  have hne : Z ≠ 0 := fun h0 => UnitarySimilitudeShimura.SupercuspidalBaseChange.supp_ne G π v hN (by rw [hZ, h0]; rfl)
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
  have hm : (tw (lch η v) ∘ fun z => ch (nu (ptV k v) z)) z ∈ Z.map (fun z => ch (nu (ptV k v) z)) := by
    rw [e2]; exact Multiset.mem_map_of_mem _ hz
  obtain ⟨z', -, hz'⟩ := Multiset.mem_map.1 hm
  simp only [Function.comp, twist_charClass] at hz'
  have e3 := charClass_injective hz'
  apply hη (z' - z)
  rw [sub_eq_add_neg, nu_add, nu_neg, e3]; exact (mul_inv_cancel_right (lch η v) (nu (ptV k v) z)).symm

theorem multiplicityPairing_orb {a b : CF k} (h : b ≠ a) (η : Hecke k) (e : twI η {a} = {b}) : ipI {a} (twistOrbitSum η 2 {a}) = 1 := by
  rw [CyclicBaseChange.RamanujanGL6.TensorSquareSelfDual.twistOrbit_two, e]
  simp [ipI, h.symm]

theorem exists_eq_singleton_of_innerProduct_eq_one {A : Isob k} (h : ipI A A = 1) : ∃ a, A = {a} := by
  have c : A.card ≤ 1 := h ▸ AutomorphicTensorProduct.TowerSupportLifts.card_le_innerProduct_self A
  have c0 : A.card ≠ 0 := fun e => by
    rw [Multiset.card_eq_zero.1 e] at h
    simp [ipI] at h
  exact Multiset.card_eq_one.1 (by omega)
theorem rank_sing (a : CF k) : AutomorphicTensorProduct.rank ({a} : Isob k) = a.rk := by
  rw [AutomorphicTensorProduct.rank, Multiset.map_singleton, Multiset.sum_singleton]
end RamifiedTwistIsobaric
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct RamifiedTwistIsobaric
theorem bCQ : RamifiedCuspidalBaseChange := by
  intro k k' _ _ _ _ s σ η C N P hN rc ⟨v, hs, x, hx, hne⟩
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have O : TotallyRealFunctoriality.Open := CyclicBaseChange.T.op
  have un : P.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} uA
  have hip := (((I.p1 k k' 2 s σ η C Nat.prime_two {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  rw [multiplicityPairing_orb (tw_ne I.glob hN hs (localCharacter_ne_unramified hx hne)) η (Multiset.map_singleton _ _)] at hip
  obtain ⟨a, rfl⟩ := exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : a.rk = N := (rank_sing a).symm.trans
    ((((I.wops k k' C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one P hN))
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} := W
  obtain ⟨a, ha⟩ := rc.1
  refine ⟨τ, ⟨⟨_, UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I Nat.prime_two hN un un' W' ha⟩, UnitarySimilitudeShimura.SupercuspidalBaseChange.conjugateSelfDual_of_weakBaseChange C I hN un' W' rc.2⟩, fun w sw => ?_⟩
  have X := ((O.op4.op3.X2' k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} uA
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un')).1 W')
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have B := CMBaseChange.baseChange_spherical_satake_pow hy uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
    (TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) (fun π m => by
      rw [Multiset.mem_singleton.1 m]; exact sw)
  refine ⟨B.1 _ (Multiset.mem_singleton_self _), ?_⟩
  simpa [AutomorphicTensorProduct.satI] using B.2
end UnitaryTraceFormula
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace RankInductionImplications
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k'] {N d : ℕ}

theorem multiplicityPairing_orb {a : CF k} {η : Hecke k} (h0 : twI (η.pow ((0 : ℕ) : ℤ)) {a} = {a})
    (h : ∀ j ∈ Finset.range d, j ≠ 0 → a ∉ twI (η.pow (j : ℤ)) {a}) (hd : 0 < d) :
    ipI {a} (twistOrbitSum η d {a}) = 1 := by
  have c : ∀ j ∈ Finset.range d, Multiset.count a (twI (η.pow (j : ℤ)) {a}) = if j = 0 then 1 else 0 := fun j hj => by
    by_cases e : j = 0
    · subst e
      rw [h0]; simp
    · rw [if_neg e]; exact Multiset.count_eq_zero.2 (h j hj e)
  have : Multiset.count a (twistOrbitSum η d {a}) = 1 := by
    rw [twistOrbitSum, Multiset.count_sum', Finset.sum_congr rfl c]
    simp [Finset.sum_ite_eq', hd]
  simp [ipI, this]

theorem pow_ne {G : Type} [Group G] {a : G} (hd : d.Prime) (h : a ^ d = 1) (ne : a ≠ 1) {j : ℕ} (h0 : j ≠ 0)
    (hj : j < d) : a ^ j ≠ 1 := fun e => by
  have := Fact.mk hd
  have o : orderOf a = d := orderOf_eq_prime h ne
  exact absurd (orderOf_dvd_of_pow_eq_one e) (fun dv => by
    rw [o] at dv
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) dv) (by omega))

variable [IsCMField k] [IsCMField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem bcd (C : CycExt k k' d s σ η) (hd : d.Prime) {P : Cusp k (Fin N)} (hN : 0 < N) (rc : P.IsRegularAlgebraicConjSelfDual) (v : AutomorphicTensorProduct.Pl k)
    (hs : (P.loc v).Sph) (x : (ptV k v).Kˣ) (ho : WeilDeligneTheory.F.od x = 0) (hne : lch η v x ≠ 1) :
    ∃ P' : Cusp k' (Fin N), P'.IsRegularAlgebraicConjSelfDual ∧ P'.Unitary ∧ AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P' hN} := by
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have O : TotallyRealFunctoriality.Open := CyclicBaseChange.T.op
  have un : P.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} uA
  have hip := (((I.p1 k k' d s σ η C hd {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  have pw : lch η v ^ d = 1 := (AutomorphicTensorProduct.fl.places k k' d s σ η C hd v).2.2.2.2.1
  have hj : ∀ j ∈ Finset.range d, j ≠ 0 → AutomorphicTensorProduct.cf P hN ∉ twI (η.pow (j : ℤ)) {AutomorphicTensorProduct.cf P hN} := fun j hj j0 m => by
    have e : AutomorphicTensorProduct.cf (P.tw (η.pow (j : ℤ))) hN = AutomorphicTensorProduct.cf P hN := by
      simpa [twI] using (Multiset.mem_singleton.1 (by simpa [twI] using m)).symm
    have a1 : (lch η v x) ^ d = 1 := by rw [← MonoidHom.pow_apply, pw]; rfl
    have L : (lch η v ^ j) x ≠ 1 := by
      rw [MonoidHom.pow_apply]; exact pow_ne hd a1 hne j0 (Finset.mem_range.1 hj)
    have nx : ‖(x : (ptV k v).K)‖ = 1 := by
      have := SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ x)
      rw [ho] at this
      simpa using this
    refine RamifiedTwistIsobaric.tw_ne I.glob hN hs (η := η.pow (j : ℤ)) (fun z e2 => L ?_) e
    rw [← localCharacter_npow, e2]
    exact BaseChangeAndInduction.TwistActionPoleCount.absValuePow_unramified v z x nx
  have h0 : twI (η.pow ((0 : ℕ) : ℤ)) {AutomorphicTensorProduct.cf P hN} = {AutomorphicTensorProduct.cf P hN} := by
    refine (Multiset.map_congr rfl fun π _ => ?_).trans (Multiset.map_id' _)
    rw [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one _ fun _ => by simp [Hecke.pow]]
    rfl
  rw [multiplicityPairing_orb h0 hj hd.pos] at hip
  obtain ⟨a, rfl⟩ := RamifiedTwistIsobaric.exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : AutomorphicTensorProduct.rank ({a} : Isob k') = N :=
    (((I.wops k k' C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one P hN)
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := by
    simp only [AutomorphicTensorProduct.rank] at hr
    exact hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} := W
  obtain ⟨a, ha⟩ := rc.1
  exact ⟨τ, ⟨⟨_, UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I hd hN un un' W' ha⟩, UnitarySimilitudeShimura.SupercuspidalBaseChange.conjugateSelfDual_of_weakBaseChange C I hN un' W' rc.2⟩, un', W'⟩
end RankInductionImplications
end UnitaryTraceFormula
end
end
section
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace ConjugateSelfDualLift
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {N : ℕ}

theorem conj_fix [IsTotallyReal k] [IsCMField k'] (h : k ≤ k') (x : k) :
    IsCMField.complexConj k' (incl h x) = incl h x := by
  let ψ : k' →+* ℂ := Classical.choice inferInstance
  apply ψ.injective
  rw [IsCMField.complexEmbedding_complexConj]
  have r := IsTotallyReal.isReal (K := k) (InfinitePlace.mk (ψ.comp (incl h)))
  have c := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 r)
  exact congrArg (fun f : k →+* ℂ => f x) c

theorem wt_lift [IsTotallyReal k] [IsCMField k'] (r : TotallyRealFunctoriality.ReRes) (h : k ≤ k') (hN : 0 < N)
    {π : Cusp k (Fin N)} {π' : Cusp k' (Fin N)} (un : π.Unitary) (un' : π'.Unitary)
    (wb : AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN}) {a : (k →+* ℂ) → Fin N → ℤ} (ha : π.Wt a) :
    π'.Wt fun φ => a (φ.comp (incl h)) := by
  intro φ
  refine ⟨(ha _).1, ?_⟩
  have rv := IsTotallyReal.isReal (K := k) (InfinitePlace.mk (φ.comp (incl h)))
  have cw : (InfinitePlace.mk φ).IsComplex := IsTotallyComplex.isComplex _
  have nr : ¬ (InfinitePlace.mk φ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 cw
  have e := (r k k' h {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN} (.inr inferInstance) (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un)
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un') wb).2 ⟨_, rv⟩ ⟨_, cw⟩ (InfinitePlace.comap_mk _ _)
  simp only [TotallyRealFunctoriality.coI, TotallyRealFunctoriality.realParameterOfSum, Multiset.singleton_bind] at e
  have e' : π'.parC ⟨_, cw⟩ = restrictRealParameterToComplex (π.parR ⟨_, rv⟩) := e
  rw [← (ha _).2, Cusp.inf, dif_neg nr, Cusp.inf, dif_pos rv]
  split_ifs
  · rw [e']
  · rw [e', AutomorphicRepresentationsGL.ArchimedeanBaseChange.antiholomorphicExponents_restrict]

theorem conjSelfDual_lift_of_selfDual [IsTotallyReal k] [IsCMField k'] (I : AutomorphicTensorProduct.In) (h : k ≤ k') (hN : 0 < N)
    {π : Cusp k (Fin N)} {π' : Cusp k' (Fin N)} (un' : π'.Unitary)
    (wb : AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hN} {AutomorphicTensorProduct.cf π' hN}) (hd : π.dual = π) :
    π'.cj (IsCMField.complexConj k').toRingEquiv = π'.dual := by
  have W := (I.wops k k' h {AutomorphicTensorProduct.cf π hN} 0 {AutomorphicTensorProduct.cf π' hN} 0).2 wb
  have h1 := W.2.2.2.2.1 1 (IsCMField.complexConj k').toRingEquiv (fun a => by simpa using conj_fix h a)
  have h2 := W.2.2.1
  rw [AutomorphicTensorProduct.galoisConj_one] at h1
  have ec : AutomorphicTensorProduct.dualI {AutomorphicTensorProduct.cf π hN} = {AutomorphicTensorProduct.cf π hN} := by simp [AutomorphicTensorProduct.dualI, hd]
  rw [ec] at h2
  have E := I.smo k' _ _ (fun p hp => by
      simp only [BaseChangeAndInduction.cjI, Multiset.map_singleton, Multiset.mem_singleton] at hp
      rw [hp]; exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary un' _)
    (fun p hp => by
      simp only [AutomorphicTensorProduct.dualI, Multiset.map_singleton, Multiset.mem_singleton] at hp
      rw [hp]; exact un'.dual)
    ((h1.and h2).mono fun w e => e.1.trans e.2.symm)
  simp only [BaseChangeAndInduction.cjI, AutomorphicTensorProduct.dualI, Multiset.map_singleton, Multiset.singleton_inj] at E
  have E2 := congrArg Subtype.val E
  simp only [AutomorphicTensorProduct.cf] at E2
  exact eq_of_heq (Sigma.mk.inj_iff.1 E2).2
end ConjugateSelfDualLift
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct RamifiedTwistIsobaric ConjugateSelfDualLift
theorem bCT : TotallyRealBaseChange₂ := by
  intro k k' _ _ tk ck s σ η C N P hN ra hd ⟨v, hs, x, hx, hne⟩
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have O : TotallyRealFunctoriality.Open := CyclicBaseChange.T.op
  have un : P.Unitary := AutomorphicRepresentationsGL.sd_unit P hd
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inl tk) (Or.inr ck) {AutomorphicTensorProduct.cf P hN} uA
  have hip := (((I.p1 k k' 2 s σ η C Nat.prime_two {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  rw [multiplicityPairing_orb (tw_ne I.glob hN hs (localCharacter_ne_unramified hx hne)) η (Multiset.map_singleton _ _)] at hip
  obtain ⟨a, rfl⟩ := exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : a.rk = N := (rank_sing a).symm.trans
    ((((I.wops k k' C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one P hN))
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} := W
  obtain ⟨a, ha⟩ := ra
  refine ⟨(I.glob k _ P v hN).2.2.2.2.2.2.2.2.2.2.2.2, τ,
    ⟨⟨_, wt_lift CyclicBaseChange.T.reRes C.le hN un un' W' ha⟩, conjSelfDual_lift_of_selfDual I C.le hN un' W' hd⟩, fun w sw => ?_⟩
  have X := ((O.op4.op3.X2' k k' C.le (Or.inl tk) (Or.inr ck) {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} uA
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un')).1 W')
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have B := CMBaseChange.baseChange_spherical_satake_pow hy uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
    (TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) (fun π m => by
      rw [Multiset.mem_singleton.1 m]; exact sw)
  refine ⟨B.1 _ (Multiset.mem_singleton_self _), ?_⟩
  simpa [AutomorphicTensorProduct.satI] using B.2
end UnitaryTraceFormula
end
end
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace RankInductionImplications
open UnitarySimilitudeShimura UnitarySimilitudeShimura.FromSplitPrimes CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalCoefficients.Loc (WeilGroupRankOne.weil WeilGroupRankOne.rc)
variable {N l : ℕ} [Fact l.Prime]

def PS (ι : Ql l ≃+* ℂ) (N n : ℕ) : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (π : Cusp k (Fin N))
  (r : Rep N (Ol l)), AutomorphicTensorProduct.IsUnramifiedCMField k → π.IsRegularAlgebraicConjSelfDual → IsRep (Gal k) r → IsSemisimpleOn₂ (Gal k) (gen r) → Fr ι k π r →
  ∀ (P : Ideal Zb) (hP : P.IsMaximal), (l : Zb) ∉ P → AutomorphicTensorProduct.Split (k := k) (pk k P hP).v → ∀ ξ : Fin N → BaseChangeAndInduction.Chr (pk k P hP),
  (∀ i, Continuous (ξ i)) →
  supp (cl (x := pk k P hP) (π.loc (pk k P hP).v)) = (Finset.univ.val.map fun i => BaseChangeAndInduction.ch (ξ i)) →
  (∀ i, Small _ (ξ i)) → ∀ H : Subgroup (pk k P hP).Kˣ, IsOpen (H : Set (pk k P hP).Kˣ) → H.index = n → n ≠ 0 →
  (∀ u ∈ H, u ∈ WeilDeligneTheory.F.CompletionUnits (pk k P hP).v → ∀ i, ξ i u = 1) →
  (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal k, r g ^ e = 1) ∧ ∀ g : (pk k P hP).W, weilReciprocityMap (pk k P hP) g ∈ H →
    ι (gen r g).val.trace = ∑ i, chQ (pk k P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g

lemma q_card {k : Fld} [NumberField k] (s : AutomorphicTensorProduct.Pl k) : (ptV k s).q = Nat.card (𝓞 k ⧸ s.asIdeal) := by
  rw [Pt.q, GaloisComparison.qq, (ptV k s).ov]
  rfl

theorem ps_step (W : WeakGaloisRepresentationsOfCuspForms) (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) (ι : Ql l ≃+* ℂ) (hN : 0 < N) (n : ℕ)
    (IH : ∀ m < n, PS ι N m) : PS ι N n := by
  intro k _ _ π r uk rc ir ss hF P hP hl sp ξ hc hs sm H oH iH hn hH
  by_cases sph : (π.loc (pk k P hP).v).Sph
  · have fr := fr_at hF hP hl sph
    exact ⟨⟨1, one_pos, fun g hg => by simp [fr.1 g hg]⟩, fun g _ => tr_sph' I hN hP ir fr sph ξ hs g⟩
  have ht : H ≠ ⊤ := fun e => sph (sph_of_unr I hN hP hs sm fun u hu i => hH u (e ▸ Subgroup.mem_top u) hu i)
  obtain ⟨d, η₁, hd, cη, ne, pw, hle⟩ := exists_eta H oH (iH ▸ hn) ht
  let v : AutomorphicTensorProduct.Pl k := (pk k P hP).v
  have he : {u : AutomorphicTensorProduct.Pl k | ¬ (π.loc u).Sph}.Finite := (I.glob k N π v hN).2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨s, hsR, ssp, hsq⟩ := aux_place (insert v (insert (AutomorphicTensorProduct.cv v) he.toFinset)) hd
  have s1 : s ≠ v := fun e => hsR (by simp [e])
  have s2 : s ≠ AutomorphicTensorProduct.cv v := fun e => hsR (by simp [e])
  have s3 : (π.loc s).Sph := by
    by_contra c
    exact hsR (by simp [c])
  obtain ⟨μ, cμ, pμ, u, ou, hu⟩ := ram_char (ptV k s) hd (by rw [q_card]; exact hsq)
  let η₀ : ∀ v' : AutomorphicTensorProduct.Pl k, BaseChangeAndInduction.Chr (ptV k v') := Function.update (Function.update (fun _ => 1) v η₁) s μ
  have e0 : η₀ s = μ := Function.update_self _ _ _
  have e1 : η₀ v = η₁ := (Function.update_of_ne s1.symm _ _).trans (Function.update_self _ _ _)
  have cc : ∀ a : AutomorphicTensorProduct.Pl k, AutomorphicTensorProduct.cv (AutomorphicTensorProduct.cv a) = a := fun a => ((AutomorphicTensorProduct.splitF k k k le_rfl le_rfl).2.2.2.2.1 a).1
  have a1 : Continuous (η₀ v) ∧ η₀ v ^ d = 1 ∧ (η₀ v ≠ 1 → AutomorphicTensorProduct.Split v ∧ AutomorphicTensorProduct.cv v ∉ ({v, s} : Finset (AutomorphicTensorProduct.Pl k))) :=
    ⟨e1 ▸ cη, e1 ▸ pw, fun _ => ⟨sp, by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨sp, s2.symm⟩⟩⟩
  have a2 : Continuous (η₀ s) ∧ η₀ s ^ d = 1 ∧ (η₀ s ≠ 1 → AutomorphicTensorProduct.Split s ∧ AutomorphicTensorProduct.cv s ∉ ({v, s} : Finset (AutomorphicTensorProduct.Pl k))) :=
    ⟨e0 ▸ cμ, e0 ▸ pμ, fun _ => ⟨ssp, by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => s2 (by rw [← e, cc]), ssp⟩⟩⟩
  obtain ⟨k', nk, ck, t, σ, ξ₁, C, ok, -, loc⟩ := F.a21 k d k {v, s} η₀ uk hd inferInstance
    ⟨le_rfl, fun g hg h' hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ (fun v' hv' => by
      rcases Finset.mem_insert.1 hv' with e | e
      · rw [e]; exact a1
      · rw [Finset.mem_singleton.1 e]; exact a2)
  have PL := F.places k k' d t σ ξ₁ C hd
  have el : ξ₁.loc v = η₁ := (loc v (by simp)).trans e1
  have es : ξ₁.loc s = μ := (loc s (by simp)).trans e0
  have hNv : ¬ AutomorphicTensorProduct.SplitIn C.le v := fun e => ne (el.symm.trans ((PL v).2.1.1 e))
  obtain ⟨w₀, hw₀⟩ := (PL v).2.2.1.1 hNv
  let w : AutomorphicTensorProduct.Pl k' := (pk k' P hP).v
  have ew : AutomorphicTensorProduct.und C.le w = v := und_pk_eq C.le hP
  have hov : BaseChangeAndInduction.ov C.le v = {w} := by
    have hm : w ∈ BaseChangeAndInduction.ov C.le v := AutomorphicTensorProduct.mem_placesOver₅.2 ew
    rw [hw₀] at hm ⊢
    rw [Finset.mem_singleton.1 hm]
  have un : π.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  obtain ⟨π', rc', un', wbc⟩ := bcd C hd hN rc s s3 u ou (by
    show ξ₁.loc s u ≠ 1
    rw [es]; exact hu)
  obtain ⟨ir', ss', F'⟩ := down W I ι C hd uk ok.1 hN rc' un un' wbc s ir ss hF
  have sp' : AutomorphicTensorProduct.Split (k := k') (pk k' P hP).v := fun e => by
    have h1 : AutomorphicTensorProduct.und C.le (AutomorphicTensorProduct.cv w) = AutomorphicTensorProduct.cv (AutomorphicTensorProduct.und C.le w) := (PL v).2.2.2.2.2.2 w
    have e' : AutomorphicTensorProduct.cv w = w := e
    rw [e', ew] at h1
    exact sp h1.symm
  have L := placeBelow_le_placeBelow C.le hP
  have sup' := supp_up I C hd hN un un' wbc hP hov hc hs
  have rng : (completionNorm C.le hP).range = η₁.ker := by
    ext a
    have key := AutomorphicTensorProduct.mem_ker_iff C hd v w ew a
    rw [el] at key
    exact ⟨fun ⟨b, hb⟩ => key.2 ⟨b, hb.symm⟩, fun hh => by obtain ⟨b, hb⟩ := key.1 hh; exact ⟨b, hb.symm⟩⟩
  obtain ⟨lt, ne0⟩ := index_comap_lt_and_ne_zero H η₁.ker (completionNorm C.le hP) rng hle (fun e => ne (MonoidHom.ext fun a => by
    have : a ∈ η₁.ker := e ▸ Subgroup.mem_top a
    exact this)) (iH ▸ hn)
  have R := IH _ (iH ▸ lt) k' π' r ok.1 rc' ir' ss' F' P hP hl sp' (fun i => (ξ i).comp (completionNorm C.le hP))
    (fun i => (hc i).comp (LocalCoefficients.BaseChangeRankOne.continuous_nmP L)) sup' (fun i => small_up C.le hP (sm i)) (H.comap (completionNorm C.le hP))
    (oH.preimage (LocalCoefficients.BaseChangeRankOne.continuous_nmP L)) rfl ne0 (fun u hu hO i => hH _ hu (WeilDeligneTheory.F.mem_completionUnits_iff_ord.2
      ((AutomorphicTensorProduct.order_localNorm_eq_inertiaDegree_mul C.le v w ew u).trans (mul_eq_zero_of_right _ (WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 hO)))) i)
  exact transfer C hd hP ir ξ H (fun a ha => (congrArg (fun f : BaseChangeAndInduction.Chr (ptV k v) => f a) el).trans (hle ha)) R.1 R.2

theorem ps_all (W : WeakGaloisRepresentationsOfCuspForms) (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) (ι : Ql l ≃+* ℂ) (hN : 0 < N) (n : ℕ) : PS ι N n :=
  Nat.strong_induction_on n fun n IH => ps_step W I F ι hN n IH

theorem ps_final (W : WeakGaloisRepresentationsOfCuspForms) (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) (ι : Ql l ≃+* ℂ) (hN : 0 < N)
    {k : Fld} [NumberField k] [IsCMField k] {π : Cusp k (Fin N)} {r : Rep N (Ol l)} (uk : AutomorphicTensorProduct.IsUnramifiedCMField k) (rc : π.IsRegularAlgebraicConjSelfDual)
    (ir : IsRep (Gal k) r) (ss : IsSemisimpleOn₂ (Gal k) (gen r)) (hF : Fr ι k π r) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (sp : AutomorphicTensorProduct.Split (k := k) (pk k P hP).v) {ξ : Fin N → BaseChangeAndInduction.Chr (pk k P hP)} (hc : ∀ i, Continuous (ξ i))
    (hs : supp (cl (x := pk k P hP) (π.loc (pk k P hP).v)) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (ξ i))
    (hun : ∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu _ 1) :
    (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal k, r g ^ e = 1) ∧ ∀ g : (pk k P hP).W,
      ι (gen r g).val.trace = ∑ i, chQ (pk k P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g := by
  have un : π.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  have sm := small_of_cuspidal_support I hN un hP hc hs hun
  have key : ∀ g : (pk k P hP).W, WeilDeligneTheory.F.od (weilReciprocityMap (pk k P hP) g) ≠ 0 →
      (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal k, r g ^ e = 1) ∧
      ι (gen r g).val.trace = ∑ i, chQ (pk k P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g := fun g hg => by
    obtain ⟨H, oH, iH, aH, uH⟩ := exists_H (weilReciprocityMap (pk k P hP) g) hg ξ hc
    have R := ps_all W I F ι hN H.index k π r uk rc ir ss hF P hP hl sp ξ hc hs sm H oH rfl iH uH
    exact ⟨R.1, R.2 g aH⟩
  let Φ : (pk k P hP).W := ⟨_, ClassFieldsTheory.D.phi_W _⟩
  have o1 : WeilDeligneTheory.F.od (weilReciprocityMap (pk k P hP) Φ) = 1 := ClassFieldsTheory.D.order_localReciprocity_frobenius ClassFieldsTheory.classFieldTheory_of_reciprocity _
  refine ⟨(key Φ (by rw [o1]; exact one_ne_zero)).1, fun g => ?_⟩
  by_cases h0 : WeilDeligneTheory.F.od (weilReciprocityMap (pk k P hP) g) = 0
  · let θ : Fin N → BaseChangeAndInduction.Chr (pk k P hP) := fun i => ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)
    have ch : ∀ i (w : (pk k P hP).W), chQ (pk k P hP) (θ i) w = (θ i (weilReciprocityMap (pk k P hP) w) : ℂ) :=
      fun i w => by rw [chQ, subgroupExtendByZero_coe]
    have R := rec0 (weilGroupComplexRep hP ι ir g) (weilGroupComplexRep hP ι ir Φ) ((weilGroupComplexRep hP ι ir).toHomUnits Φ).isUnit
      (fun i => (θ i (weilReciprocityMap (pk k P hP) Φ) : ℂ)) (fun i => (θ i (weilReciprocityMap (pk k P hP) g) : ℂ))
      (fun i => Units.ne_zero _) (fun m hm => by
        rw [← map_pow, ← map_mul, trace_rho hP ι ir]
        have od : WeilDeligneTheory.F.od (weilReciprocityMap (pk k P hP) (g * Φ ^ m)) ≠ 0 := by
          rw [map_mul, map_pow, WeilDeligneTheory.F.completion_ord_mul, h0, ← zpow_natCast, WeilDeligneTheory.F.completion_ord_zpow, o1]
          simpa using hm.ne'
        rw [(key _ od).2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ch i, map_mul, map_pow, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val])
    rw [← trace_rho hP ι ir, R]
    exact Finset.sum_congr rfl fun i _ => (ch i g).symm
  · exact (key g h0).2
end RankInductionImplications
end UnitaryTraceFormula
end
end
section
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula

theorem galoisPrincipalSeriesSplit_reduction : WeakGaloisRepresentationsOfCuspForms → GaloisPrincipalSeriesSplit :=
  fun W k _ _ p _ ι uk N π r hN rc ir ss fr P hP hl sp ξ hc hs hun =>
    RankInductionImplications.ps_final W CyclicBaseChange.Top.inn AutomorphicTensorProduct.fl ι hN uk rc ir ss fr hP hl sp hc hs hun
end UnitaryTraceFormula
end
end
section
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisRepBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct RamifiedTwistIsobaric
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] {N : ℕ}

theorem unr_of_tw (G : BaseChangeAndInduction.Glob) {π : Cusp k (Fin N)} (hN : 0 < N) {η : Hecke k} {v : AutomorphicTensorProduct.Pl k}
    (hs : (π.loc v).Sph) (hs' : ((π.tw η).loc v).Sph) : η.Unr v := by
  have g := G k N π v hN
  have g' := G k N (π.tw η) v hN
  obtain ⟨Z, -, hZ⟩ := (g.2.2.2.2.2.2.2.2.2.1 hs).2
  obtain ⟨Z', -, hZ'⟩ := (g'.2.2.2.2.2.2.2.2.2.1 hs').2
  have e1 : localComponentClass (π.tw η) v = tw (lch η v) (localComponentClass π v) := (g.2.2.2.2.2.2.2.1 η).1
  have hdm' : 0 < dm (localComponentClass π v) := UnitarySimilitudeShimura.SupercuspidalBaseChange.dim_localComponentClass_pos₂ G π v hN
  have e2 := supp_tw (continuous_heckeChar_localChar η v) hdm'
  rw [← e1, hZ', hZ, Multiset.map_map] at e2
  have hne : Z ≠ 0 := fun h0 => UnitarySimilitudeShimura.SupercuspidalBaseChange.supp_ne G π v hN (by rw [hZ, h0]; rfl)
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
  have hm : (tw (lch η v) ∘ fun z => ch (nu (ptV k v) z)) z ∈ Z'.map (fun z => ch (nu (ptV k v) z)) := by
    rw [e2]; exact Multiset.mem_map_of_mem _ hz
  obtain ⟨z', -, hz'⟩ := Multiset.mem_map.1 hm
  simp only [Function.comp, twist_charClass] at hz'
  have e3 := charClass_injective hz'
  intro u hu
  have e4 : lch η v = nu (ptV k v) (z' - z) := by
    rw [sub_eq_add_neg, nu_add, nu_neg, e3]; exact (mul_inv_cancel_right (lch η v) (nu (ptV k v) z)).symm
  have := BaseChangeAndInduction.TwistActionPoleCount.absValuePow_unramified v (z' - z) u hu
  exact (congrArg (fun f => f u) e4).trans this
end GaloisRepBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct RamifiedTwistIsobaric
theorem GaloisRepBaseChangeInduction.bcU {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] {s σ η} (C : CycExt k k' 2 s σ η)
    {N : ℕ} (P : Cusp k (Fin N)) (hN : 0 < N) (un : P.Unitary) (hv : ∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) :
    ∃ P' : Cusp k' (Fin N), P'.Unitary ∧ ∀ w, (P.loc (AutomorphicTensorProduct.und C.le w)).Sph →
      (P'.loc w).Sph ∧ AutomorphicTensorProduct.sat (P'.loc w) = (AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und C.le w))).map (· ^ AutomorphicTensorProduct.fd C.le w) := by
  obtain ⟨v, hs, x, hx, hne⟩ := hv
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have O : TotallyRealFunctoriality.Open := CyclicBaseChange.T.op
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} uA
  have hip := (((I.p1 k k' 2 s σ η C Nat.prime_two {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  rw [multiplicityPairing_orb (tw_ne I.glob hN hs (localCharacter_ne_unramified hx hne)) η (Multiset.map_singleton _ _)] at hip
  obtain ⟨a, rfl⟩ := exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : a.rk = N := (rank_sing a).symm.trans
    ((((I.wops k k' C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one P hN))
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} := W
  refine ⟨τ, un', fun w sw => ?_⟩
  have X := ((O.op4.op3.X2' k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} uA
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un')).1 W')
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have B := CMBaseChange.baseChange_spherical_satake_pow hy uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
    (TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) (fun π m => by
      rw [Multiset.mem_singleton.1 m]; exact sw)
  refine ⟨B.1 _ (Multiset.mem_singleton_self _), ?_⟩
  simpa [AutomorphicTensorProduct.satI] using B.2
end UnitaryTraceFormula
end
end
section
namespace UnitaryTraceFormula
theorem galoisRepExistenceOverGoodFields_reduction (h : GaloisRepresentationsOfCuspForms) : GaloisRepExistenceOverGoodFields := (aSM patching_holds qF bCQ pLC conjugateSelfDualPolarisation_holds₃ h).1
theorem galW_of (h : GaloisRepresentationsOfCuspForms) : WeakGaloisRepresentationsOfCuspForms := (aSM patching_holds qF bCQ pLC conjugateSelfDualPolarisation_holds₃ h).2
theorem galoisTotallyRealSelfDual_reduction (h : GaloisRepresentationsOfCuspForms) : GaloisTotallyRealSelfDual := totallyRealReduction_holds patching_holds qFT bCT pLC CyclicBaseChange.Top.inn.glob (galW_of h)
end UnitaryTraceFormula
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt Hecke iC CP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisRepBaseChangeInduction
variable {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime]
theorem norm_div_zpow_mul_norm_zpow (z : ℂ) (hz : z ≠ 0) (a b : ℤ) : ((‖z‖ : ℂ) / z) ^ (-(a - b)) * (‖z‖ : ℂ) ^ (a + b) = z ^ a * star z ^ b := by
  have n0 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have e : star z = (‖z‖ : ℂ) ^ 2 / z := by
    rw [eq_div_iff hz, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have h2 : ((‖z‖ : ℂ) ^ 2) ^ b = (‖z‖ : ℂ) ^ b * (‖z‖ : ℂ) ^ b := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ n0]; congr 1; push_cast; ring
  have za : z ^ a ≠ 0 := zpow_ne_zero _ hz
  have zb : z ^ b ≠ 0 := zpow_ne_zero _ hz
  have na : (‖z‖ : ℂ) ^ a ≠ 0 := zpow_ne_zero _ n0
  have nb : (‖z‖ : ℂ) ^ b ≠ 0 := zpow_ne_zero _ n0
  rw [e, neg_sub, div_zpow, div_zpow, zpow_sub₀ n0, zpow_sub₀ hz, zpow_add₀ n0, h2]
  field_simp
theorem ideleNorm_complexIdele_eq_norm_sq (i : CP k) (z : ℂˣ) : AutomorphicRepresentationsGL.abI (iC i z) = ‖(z : ℂ)‖ ^ 2 := by
  rw [AutomorphicRepresentationsGL.ideleNorm_eq_prod]
  simp only [iC, Pi.mulSingle_apply, Prod.snd_one, Prod.fst_one]
  rw [Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp [AutomorphicRepresentationsGL.abF]
theorem sq_cpow_half (t : ℝ) (ht : 0 < t) (e : ℤ) : (((t ^ 2 : ℝ)) : ℂ) ^ ((e : ℂ) / 2) = (t : ℂ) ^ e := by
  have h : ((e : ℂ) / 2) = (((e : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, ← Complex.ofReal_cpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have : (((2 : ℕ) : ℝ) * ((e : ℝ) / 2)) = e := by push_cast; ring
  rw [this, Real.rpow_intCast]
  push_cast; rfl
theorem exists_padic_avatar (ι : Ql p ≃+* ℂ) (θ : Hecke k) (e : ℤ) [IsCMField k]
    (hθ : ∀ i : CP k, ∃ m : ℤ, Even (m + e) ∧ ∀ z : ℂˣ, θ.χ (iC i z) = UnramifiedReciprocity.sI z ^ m) :
    ∃ a : Rep 1 (Ol p), IsRep (Gal k) a ∧ ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → θ.Unr w →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P a (X - C (((θ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ)⁻¹ * (SymplecticTransfer.qv w : ℂ) ^ (-(e : ℂ) / 2))) := by
  choose m he hm using hθ
  choose r hr using he
  let μ : Hecke k := (θ.pow (-1)).hmul (Hecke.abs k ((e : ℂ) / 2))
  have hv : ∀ x, ((μ.χ x : ℂˣ) : ℂ) = ((θ.χ x : ℂˣ) : ℂ)⁻¹ * (AutomorphicRepresentationsGL.abI x : ℂ) ^ ((e : ℂ) / 2) := fun x => by
    show (((θ.χ x ^ (-1 : ℤ)) * _ : ℂˣ) : ℂ) = _
    simp [Hecke.abs, AutomorphicRepresentationsGL.Hecke.mk']
  obtain ⟨R, h1, h2⟩ := galoisAlgebraicCharacter_holds k p ι μ (fun i => r i) (fun i => r i - m i) (fun i z => by
    show ((μ.χ (iC i z) : ℂˣ) : ℂ) = _
    rw [hv, hm i z, ideleNorm_complexIdele_eq_norm_sq, sq_cpow_half _ (norm_pos_iff.2 z.ne_zero)]
    have e1 : e = r i + (r i - m i) := by have := hr i; omega
    have e2 : m i = r i - (r i - m i) := by omega
    have := norm_div_zpow_mul_norm_zpow (z : ℂ) z.ne_zero (r i) (r i - m i)
    rw [← e1, ← e2] at this
    rw [← this]
    simp [UnramifiedReciprocity.sI, zpow_neg])
  refine ⟨R, h1, fun w v hw hu => ?_⟩
  have hloc : ∀ x, ((μ.loc w x : ℂˣ) : ℂ) = ((θ.loc w x : ℂˣ) : ℂ)⁻¹ * ((‖x.val‖ : ℝ) : ℂ) ^ ((e : ℂ) / 2) := fun x => by
    rw [Hecke.loc_eq, Hecke.loc_eq]
    show ((μ.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w x) : ℂˣ) : ℂ) = ((θ.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w x) : ℂˣ) : ℂ)⁻¹ * _
    rw [hv, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion]
  have := h2 w v hw (fun x hx => Units.ext (by
    rw [hloc, hu x hx, hx]; simp))
  rw [hloc, SymplecticTransfer.norm_unif] at this
  convert this using 4
  have hq : 0 ≤ (SymplecticTransfer.qv w : ℝ) := (SymplecticTransfer.one_lt_residueCard₇ w).le.trans' zero_le_one
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hq]; exact Real.pi_pos.ne), neg_div, Complex.cpow_neg]
end GaloisRepBaseChangeInduction
end UnitaryTraceFormula
end
end
