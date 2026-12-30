import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.GeometricSideVanishing
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.CentralCharacter
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Pointwise

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.memShape
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (Rp GLv)

theorem loc_prod {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) {ω : Hecke K}
    (hω : π.IsCC ω) (v) (hs : (π.loc v).Sph) :
    LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (ω.loc v) ∧ (ω.loc v (SymplecticTransfer.unif v) : ℂ) = (RamanujanSelberg.satR π v).prod := by
  obtain ⟨-, -, hS, hM⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨α, hα⟩ := hS.1 hs
  have hc : IsLocalCentralCharacter (π.loc v) (ω.loc v) := (LocalHarmonicAnalysis.locAll.1 K n π v).2.2.2.2.2.1 ω hω
  have hpr : (Finset.univ.val.map α).prod = (RamanujanSelberg.satR π v).prod := (congrArg Multiset.prod (hM α hα)).symm
  obtain ⟨y, y0, hy⟩ := hs
  refine ⟨fun u h => Units.ext (smul_left_injective ℂ y0 (by
    have := hy _ (TotallyRealModularity.CentralCharacterSatake.sc_k v u h)
    rw [hc u] at this
    simpa using this)), ?_⟩
  obtain ⟨hK, -, -, hH⟩ := RamanujanSelberg.hkL K n v
  have hy' : ∀ k ∈ RamanujanSelberg.KO v n, (π.loc v).π k y = y := fun k hk => hy k (hK ▸ hk)
  have key := (hH (SymplecticTransfer.unif v) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif n le_rfl).2 (π.loc v) α y hα hy'
  rw [TotallyRealModularity.CentralCharacterSatake.dia_eq_scalar] at key
  set T : GLv (Fin n) v := GeneralLinearGroup.scalar (Fin n) (SymplecticTransfer.unif v) with hT
  have orb : MulAction.orbit (RamanujanSelberg.KO v n) ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = {((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)} := by
    ext h
    simp only [Set.mem_singleton_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = _
      rw [show k.1 * T = T * k.1 from TotallyRealModularity.CentralCharacterSatake.sc_comm _ _]
      exact QuotientGroup.eq.2 (by rw [show (T * k.1)⁻¹ * T = k.1⁻¹ by group]; exact (RamanujanSelberg.KO v n).inv_mem k.2)
    · rintro rfl; exact ⟨1, one_smul _ _⟩
  rw [orb, finsum_mem_singleton] at key
  have hm := (RamanujanSelberg.KO v n).inv_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)))
  generalize hO : Quotient.out ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = O at key hm
  have e1 : O = T * (O⁻¹ * T)⁻¹ := by group
  rw [e1, map_mul, Module.End.mul_apply, hy' _ hm, hc (SymplecticTransfer.unif v)] at key
  rw [TotallyRealModularity.CentralCharacterSatake.esymm_card_eq_prod₂] at key
  refine Eq.trans ?_ hpr
  exact smul_left_injective ℂ y0 (by simpa using key)

variable (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k]

open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory.F AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces BaseChangeAndInduction.QuadraticCharacterInduction

theorem galover : GalOver (kp k) k :=
  ⟨maximalRealSubfield_le₃ k, fun g hg h hh => by
    have : ((Gal k).subgroupOf (Gal (kp k))).Normal := Subgroup.normal_of_index_eq_two (relIndex_gal_realSubfield_eq_two k)
    exact this.conj_mem ⟨h, Gal_anti (maximalRealSubfield_le₃ k) hh⟩ hh ⟨g, hg⟩⟩

theorem res_triv (ω : Hecke k)
    (hc : ∀ x, ω.χ (AutomorphicRepresentationsGL.cjI (IsCMField.complexConj k).toRingEquiv x) = (ω.χ x)⁻¹)
    (hi : ∀ w : CP k, ω.co w (-1) = 1) :
    letI := (AutomorphicRepresentationsGL.incl (maximalRealSubfield_le₃ k)).toAlgebra
    (BaseChangeAndInduction.QuadraticCharacterInduction.res (K := kp k) ω).χ = 1 := by
  let _ := (AutomorphicRepresentationsGL.incl (maximalRealSubfield_le₃ k)).toAlgebra
  obtain ⟨s, hs, hs'⟩ := exists_s k
  have hG := galover k
  obtain ⟨ga, r, rs, rv, rk⟩ := ClassFieldsTheory.I.gal_res hG
  have : IsGalois (kp k) k := ga
  have : FiniteDimensional (kp k) k := Module.Finite.of_restrictScalars_finite ℚ (kp k) k
  have er : IsCMField.complexConj k = (IsCMField.complexConj k) := rfl
  have es : (r ⟨s, hs⟩).toRingEquiv = (IsCMField.complexConj k).toRingEquiv :=
    RingEquiv.ext fun a => Subtype.ext ((rv ⟨s, hs⟩ a).trans (conj_eq k hs hs' a))
  have cd : Nat.card (k ≃ₐ[kp k] k) = 2 :=
    (IsGalois.card_aut_eq_finrank _ _).trans ((WeilDeligneTheory.F.index_Gal hG.1).symm.trans (relIndex_gal_realSubfield_eq_two k))
  have := Fact.mk Nat.prime_two
  have hg : ∀ x, x ∈ Subgroup.zpowers (r ⟨s, hs⟩) := fun x =>
    mem_zpowers_of_prime_card cd (mt (rk _).1 hs')
  have o : orderOf (r ⟨s, hs⟩) = 2 := (orderOf_eq_card_of_forall_mem_zpowers hg).trans cd
  have cy : IsCyclic (k ≃ₐ[kp k] k) := ⟨_, hg⟩
  have ab : WeilDeligneTheory.AbG (kp k) k := ⟨hG.1, inferInstance, fun a ha b hb => by
    have := (rk (⟨a, ha⟩ * ⟨b, hb⟩ * (⟨a, ha⟩ : Gal (kp k))⁻¹ * (⟨b, hb⟩ : Gal (kp k))⁻¹)).1 (by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]; obtain ⟨i, hi⟩ := hg (r ⟨a, ha⟩)
      obtain ⟨j, hj⟩ := hg (r ⟨b, hb⟩)
      rw [← hi, ← hj]; group)
    rwa [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv] at this⟩
  let μ : Hecke (kp k) := res ω
  have le : ClassFieldsTheory.IdeleNormGroup (kp k) k ≤ μ.χ.ker := fun a ha => by
    obtain ⟨c, _, hb, rfl⟩ := ((ClassFieldsTheory.S.ng (kp k) k inferInstance hG).2 a).1 ha
    obtain ⟨x, rfl⟩ := (LocalCoefficients.Lift.nN_range hG _).1 hb
    rw [MonoidHom.mem_ker, map_mul, show μ.χ (WeilDeligneTheory.principalIdele₄ (kp k) c) = 1 from μ.triv c, one_mul]
    refine (congrArg ω.χ (NonSolubleDescent.CoboundaryLemmas.ideleIncl_norm_eq_prod_conj hg x)).trans ?_
    rw [map_prod, o, Finset.prod_range_succ, Finset.prod_range_one, es]
    simp [hc]
  obtain ⟨v⟩ : Nonempty (InfinitePlace (kp k)) := inferInstance
  have hv : v.IsReal := IsTotallyReal.isReal v
  have ha : atR ⟨v, hv⟩ (-1) ∈ μ.χ.ker := by
    let x : IdeleGroup₃ k := iI (kp k) k (atR ⟨v, hv⟩ (-1))
    have x2 : x.2 = 1 := (iI_snd_eq_map_incF _).trans (map_one _)
    have x11 : x.1.1 = 1 := funext fun w =>
      absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1))
    have z : ∀ w : CP k, x.1.2 w = 1 ∨ x.1.2 w = -1 := fun w => by
      rw [← embeddingComponent_complex x w, ecp_iI_eq_ecp_comp]
      rw [show atR ⟨v, hv⟩ (-1) = iR ⟨v, hv⟩ (-1) from rfl, embeddingComponent_iR]
      split_ifs with h
      · exact Or.inr (Units.ext (by simp [coe_uR]))
      · exact Or.inl rfl
    show ω.χ x = 1
    let i : (CP k → ℂˣ) →* IdeleGroup₃ k := (MonoidHom.inl _ _).comp (MonoidHom.inr _ _)
    rw [show x = i x.1.2 from Prod.ext (Prod.ext x11 rfl) x2, ← Finset.univ_prod_mulSingle x.1.2,
      map_prod, map_prod]
    refine Finset.prod_eq_one fun w _ => ?_
    show ω.co w (x.1.2 w) = 1
    rcases z w with h | h <;> rw [h]
    · exact map_one _
    · exact hi w
  have nG : atR ⟨v, hv⟩ (-1) ∉ ClassFieldsTheory.IdeleNormGroup (kp k) k := fun h => by
    obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_ext (kp k) v.embedding
    obtain ⟨c, e⟩ := CharactersWithLocalConditions.exists_conj φ
    have e1 : InfinitePlace.mk (φ.comp (algebraMap (kp k) Qb)) = v := by
      rw [show φ.comp (algebraMap (kp k) Qb) = v.embedding from RingHom.ext hφ, InfinitePlace.mk_embedding]
    have hc' := (ClassFieldsTheory.split ClassFieldsTheory.recip' ClassFieldsTheory.wa ClassFieldsTheory.openSub ClassFieldsTheory.existsIdeleNorm_holds ClassFieldsTheory.S.ng ClassFieldsTheory.locGal (ClassFieldsTheory.locPow ClassFieldsTheory.herbrandQuotientProperties_holds) (ClassFieldsTheory.sUnit ClassFieldsTheory.herbrandQuotientProperties_holds)
      (kp k) k ab).2 ⟨v, hv⟩ c ⟨φ, e1, e⟩ h
    have : ComplexEmbedding.IsReal (φ.comp (algebraMap k Qb)) := RingHom.ext fun z =>
      (e z).symm.trans (congrArg φ (mem_Gal.1 hc' z z.2))
    exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) ⟨_, this, rfl⟩
  have hfin : (ClassFieldsTheory.IdeleNormGroup (kp k) k).index ≠ 0 :=
    ((ClassFieldsTheory.openSub (kp k) _ (ClassFieldsTheory.S.ng (kp k) k inferInstance hG).1).2.2.1 le_sup_right).index_ne_zero
  have h2 : (ClassFieldsTheory.IdeleNormGroup (kp k) k).index ≤ 2 := (ClassFieldsTheory.secondInequality_holds (kp k) k inferInstance hG).trans (relIndex_gal_realSubfield_eq_two k).le
  have e := Subgroup.relIndex_mul_index le
  have r1 : (ClassFieldsTheory.IdeleNormGroup (kp k) k).relIndex μ.χ.ker ≠ 1 := fun h => nG (Subgroup.relIndex_eq_one.1 h ha)
  have : μ.χ.ker.index = 1 := by
    rcases Nat.lt_or_ge μ.χ.ker.index 2 with h | h
    · rcases Nat.eq_zero_or_pos μ.χ.ker.index with h0 | h0
      · rw [h0, mul_zero] at e; exact absurd e.symm hfin
      · omega
    · rcases Nat.lt_or_ge ((ClassFieldsTheory.IdeleNormGroup (kp k) k).relIndex μ.χ.ker) 2 with h' | h'
      · rcases Nat.eq_zero_or_pos ((ClassFieldsTheory.IdeleNormGroup (kp k) k).relIndex μ.χ.ker) with h0 | h0
        · rw [h0, zero_mul] at e; exact absurd e.symm hfin
        · omega
      · nlinarith
  exact MonoidHom.ext fun x => (Subgroup.index_eq_one.1 this ▸ Subgroup.mem_top x : x ∈ μ.χ.ker)

end ArtinGaloisProofs.memShape
