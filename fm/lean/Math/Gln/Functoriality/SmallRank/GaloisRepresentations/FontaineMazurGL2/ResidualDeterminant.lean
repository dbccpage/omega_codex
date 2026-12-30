import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CyclicDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.SubgroupsNormalizedBySL2
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.PrimeFieldRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.FiniteOrderTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.IsobaricSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.BaseChangeSupport
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.HeckeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.DataBelowTower
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
section
open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke IsGaloisCharacterOfHecke)
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄)
noncomputable section
namespace TotallyRealModularity.ResidualDeterminantField
open G
variable {l : ℕ} [Fact l.Prime]
def ku (g : G) : (kl l)ˣ := Units.map (PrimeFieldRepresentation.io l).toMonoidHom (modCyclotomicCharacter l g)
theorem residualCyclotomicUnit_val (g : G) : (ku (l := l) g : kl l) = ek l g := PrimeFieldRepresentation.io_eb_eq_ek g
theorem residualCyclotomicUnit_mul₂ (a b : G) : ku (l := l) (a * b) = ku a * ku b := by simp [ku]
theorem exN {F : Fld} {ρ : Rep 2 (kl l)} (tF : TR F) (fz : IsOpenKernelHom (Gal F) ρ)
    (hc : ∀ c, IsComplexConjugation₄ c → ek l c * (ρ c).val.det = 1) :
    ∃ N : Fld, TR N ∧ SolStep F N ∧ ∀ g ∈ Gal F, g ∈ Gal N ↔ ek l g * (ρ g).val.det = 1 := by
  obtain ⟨hm, M, fM, hM⟩ := fz
  have fF := tF.1
  let ξ : Gal F →* (kl l)ˣ := MonoidHom.mk' (fun g => ku (g : G) * Matrix.GeneralLinearGroup.det (ρ g)) fun a b => by
    show ku ((a : G) * b) * Matrix.GeneralLinearGroup.det (ρ ((a : G) * b)) = _
    rw [residualCyclotomicUnit_mul₂, hm a a.2 b b.2, map_mul]
    exact mul_mul_mul_comm _ _ _ _
  have vξ : ∀ g : Gal F, ξ g = 1 ↔ ek l (g : G) * (ρ g).val.det = 1 := fun g => by
    rw [Units.ext_iff]
    show ((ku (g : G) * Matrix.GeneralLinearGroup.det (ρ g) : (kl l)ˣ) : kl l) = 1 ↔ _
    rw [Units.val_mul, residualCyclotomicUnit_val]
    rfl
  let H : Subgroup G := ξ.ker.map (Gal F).subtype
  have mH : ∀ g, g ∈ H ↔ g ∈ Gal F ∧ ek l g * (ρ g).val.det = 1 := fun g => by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, (vξ x).1 hx⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨g, h1⟩, (vξ ⟨g, h1⟩).2 h2, rfl⟩
  have fL : FiniteDimensional ℚ (F ⊔ M ⊔ cyc l : Fld) := inferInstance
  obtain ⟨N, fN, e⟩ := SLTwoPerfect.fix (L := F ⊔ M ⊔ cyc l) H fun g hg => by
    obtain ⟨a, b⟩ := mem_Gal_sup.1 hg
    obtain ⟨c, d⟩ := mem_Gal_sup.1 a
    refine (mH g).2 ⟨c, ?_⟩
    rw [hM g ⟨c, d⟩, SubgroupsNormalizedBySLTwo.ek_eq_one_iff.2 b]
    simp
  have m0 : ∀ g, g ∈ Gal N ↔ g ∈ Gal F ∧ ek l g * (ρ g).val.det = 1 := fun g => by rw [e, mH]
  have HF : Gal N ≤ Gal F := fun g hg => ((m0 g).1 hg).1
  have ek' : (Gal N).subgroupOf (Gal F) = ξ.ker := by
    ext x
    rw [Subgroup.mem_subgroupOf, m0, MonoidHom.mem_ker, vξ]
    exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  have com : ∀ x y : Gal F, ⁅x, y⁆ ∈ ξ.ker := fun x y => by
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
  have nm : ((Gal N).subgroupOf (Gal F)).Normal := ek' ▸ ξ.normal_ker
  have key : derivedSeries (Gal F) 1 ≤ (Gal N).subgroupOf (Gal F) := by
    rw [ek', derivedSeries_succ]
    exact Subgroup.commutator_le.2 fun a _ b _ => com a b
  exact ⟨N, SLTwoPerfect.tr_of fN fun c cc => (m0 c).2 ⟨SLTwoPerfect.cc_mem tF cc, hc c cc⟩, ⟨SLTwoPerfect.gal_le HF, fN, nm, SLTwoPerfect.sol_of _ key⟩,
    fun g hg => ⟨fun h => ((m0 g).1 h).2, fun h => (m0 g).2 ⟨hg, h⟩⟩⟩
theorem idx {N : Fld} {g : G} (hg : g ∈ Gal N) (h : ∀ m : ℕ, 0 < m → m ≤ 4 → ek l g ^ m ≠ 1) :
    4 < (Gal (cyc l)).relIndex (Gal N) := by
  have e : Gal (cyc l) = (modCyclotomicCharacter l).ker := Subgroup.ext fun g => by rw [EllipticTateModule.BigImagePersistence.mem_cyc, MonoidHom.mem_ker]
  have hk : ∀ x : G, modCyclotomicCharacter l x = 1 → ek l x = 1 := fun x hx => SubgroupsNormalizedBySLTwo.ek_eq_one_iff.2 (e ▸ hx)
  rw [e, Subgroup.relIndex_ker]
  have o : 4 < orderOf (modCyclotomicCharacter l g) := by
    by_contra c
    have p0 : 0 < orderOf (modCyclotomicCharacter l g) := orderOf_pos _
    refine h _ p0 (by omega) ?_
    rw [← residualCyclotomicUnit_val, ← Units.val_pow_eq_pow_val]
    have : (ku (l := l) g) ^ orderOf (modCyclotomicCharacter l g) = 1 := by
      simp only [ku, ← map_pow, pow_orderOf_eq_one, map_one]
    rw [this, Units.val_one]
  have d : orderOf (modCyclotomicCharacter l g) ∣ Nat.card ((Gal N).map (modCyclotomicCharacter l)) := by
    have m : modCyclotomicCharacter l g ∈ (Gal N).map (modCyclotomicCharacter l) := ⟨g, hg, rfl⟩
    have := orderOf_dvd_natCard (⟨_, m⟩ : (Gal N).map (modCyclotomicCharacter l))
    rwa [Subgroup.orderOf_mk] at this
  exact lt_of_lt_of_le o (Nat.le_of_dvd Nat.card_pos d)
section
variable {K : Fld} [NumberField K]
theorem conjSelfDual_cusp_of_mul_conj_eq_one [IsCMField K] {ι : Ql l ≃+* ℂ} {χ : Hecke K} {μ : G → Ql l} (hc : IsGaloisCharacterOfHecke ι χ μ)
    (hp : ∀ c, AutomorphicRepresentationsGL.IsCx c → ∀ g ∈ Gal K, μ g * μ (c * g * c⁻¹) = 1) : IsUnitaryConjSelfDual χ.cusp := by
  obtain ⟨c, hc'⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have e : AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj χ (IsCMField.complexConj K).toRingEquiv = χ.pow (-1) :=
    LocalCoefficients.Lift.rc_inj (LocalCoefficients.Lift.isRC_conj hc (AutomorphicRepresentationsGL.La.cc_eq hc') fun g hg => quotientKrullDim.conj_mem_gal_of_isCx hc' hg) (LocalCoefficients.Lift.rc_inv hc)
      fun g hg => eq_inv_of_mul_eq_one_right (hp c hc' g hg)
  refine ⟨AutomorphicRepresentationsGL.Hecke.unitary_of _ ?_, inferInstance, by rw [LocalCoefficients.Lift.cusp_conj_eq_hcj_cusp, LocalCoefficients.Lift.cusp_dual, e]⟩
  have := congr(($e).χ (AutomorphicRepresentationsGL.aI 1))
  simp only [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj, AutomorphicRepresentationsGL.Hecke.pow, MonoidHom.comp_apply, AutomorphicRepresentationsGL.ideleConjHom, MonoidHom.mk'_apply, AutomorphicRepresentationsGL.ideleTransport_archIdele] at this
  have h2 : ∀ x, (χ.χ ^ (-1 : ℤ)) x = (χ.χ x)⁻¹ := fun x => by simp
  rw [h2] at this
  have h3 : χ.χ (AutomorphicRepresentationsGL.aI 1) * χ.χ (AutomorphicRepresentationsGL.aI 1) = 1 := mul_eq_one_iff_eq_inv.2 this
  have h4 : ‖((χ.χ (AutomorphicRepresentationsGL.aI 1) : ℂˣ) : ℂ)‖ ^ 2 = 1 := by
    rw [sq, ← norm_mul, ← Units.val_mul, h3]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4
theorem ch0 (hAt : AutomorphyLifting.E.At) [IsCMField K] (ι : Ql l ≃+* ℂ) {θ : G → (Ol l)ˣ} (hr : IsRep (Gal K) (c1 θ))
    (sm : Sm (Gal K) θ) (hp : ∀ c, GreenbergWilesCohomology.Conj c → ∀ g ∈ Gal K, θ g * θ (c * g * c⁻¹) = 1) :
    ∃ κ : Hecke K, IsUnitaryConjSelfDual κ.cusp ∧ IsAttachedHalfExponent κ.cusp ι 0 (c1 θ) ∧ ∀ τ, κ.cusp.inf τ = {0} := by
  have hdR := fun (P : Ideal Zb) (hP : P.IsMaximal) hl => DworkFamily.FiniteOrderTwist.deRham_weight_zero_of_smooth (PadicHodge.local_admissibility_laws l) (PadicHodge.trans l) hP hl hr sm
  obtain ⟨η, a, ν, hc, hw, hν, he⟩ := quotientKrullDim.setup ι θ hr fun P hP hl => ⟨_, hdR P hP hl⟩
  have hm : IsGaloisCharacterOfHecke ι (η.mul (AutomorphicRepresentationsGL.Hecke.abs K ((0 : ℤ) : ℂ))) (fun g => ((θ g : Ol l) : Ql l) * eps l g ^ (0 : ℤ)) :=
    LocalCoefficients.Lift.rc_mul hc (LocalCoefficients.Gal.rc_abs 0)
  refine ⟨_, conjSelfDual_cusp_of_mul_conj_eq_one hm fun c hc' g hg => ?_,
    ((hAt l 1 K ι _ 0 (c1 θ)).1 0 (by simp)).2 (quotientKrullDim.attached_of_heckeCharacter ι 0 θ hr hm fun g _ => rfl), fun τ => ?_⟩
  · have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (hp c hc' g hg)
    simpa using this
  · obtain ⟨j, rfl⟩ := DworkFamily.FiniteOrderTwist.emb_of ι τ
    rw [quotientKrullDim.inf_chi hw 0]
    have := quotientKrullDim.ht_eq (w := fun _ => 0) hν he hdR j
    show ({(((0 : ℤ) - a (ι.toRingHom.comp (j.comp (algebraMap K Qb))) : ℤ) : ℂ)} : Multiset ℂ) = _
    rw [this]
    simp
theorem res_tw (hAt : AutomorphyLifting.E.At) [IsCMField K] (ι : Ql l ≃+* ℂ) {π : Cusp K (Fin 2)} {r : Rep 2 (Ol l)} {θ : G → (Ol l)ˣ}
    (cs : IsUnitaryConjSelfDual π) (ra : π.IsRegularAlgebraic) (a : IsAttachedHalfExponent π ι (hf 2) r) (hr : IsRep (Gal K) (c1 θ)) (sm : Sm (Gal K) θ)
    (hp : ∀ c, GreenbergWilesCohomology.Conj c → ∀ g ∈ Gal K, θ g * θ (c * g * c⁻¹) = 1) :
    ∃ π' : Cusp K (Fin 2), IsUnitaryConjSelfDual π' ∧ π'.IsRegularAlgebraic ∧ IsAttachedHalfExponent π' ι (hf 2) (TensorProductLifting.tw r θ) := by
  obtain ⟨κ, cκ, aκ, iκ⟩ := ch0 hAt ι hr sm hp
  obtain ⟨wt, ww⟩ := ra
  have a' := ((hAt l 2 K ι π (hf 2) r).2 two_pos cs.1 a).2.1 κ 0 θ aκ
  rw [add_zero] at a'
  refine ⟨π.tw κ, DworkFamily.FiniteOrderTwist.conjSelfDual_twist_heckeChar cs cκ, ⟨wt, fun τ => ⟨(ww τ).1, ?_⟩⟩, a'⟩
  rw [da.inf_tw, iκ, ← (ww τ).2]
  simp only [multisetSumset, Multiset.map_singleton, add_zero]
  exact (Multiset.bind_singleton _ fun a => a).trans (Multiset.map_id' _)
theorem sq_neg (P : Ideal Zb) (e : ℤ) : AutomorphyLifting.E.HalfExponentBaseChange.sq K P (-e) = (AutomorphyLifting.E.HalfExponentBaseChange.sq K P e)⁻¹ := by
  simp only [AutomorphyLifting.E.HalfExponentBaseChange.sq]
  rw [Int.cast_neg, neg_div, Complex.cpow_neg]
theorem loc_inv (η : Hecke K) (v : AutomorphicTensorProduct.Pl K) (x) : (((η.pow (-1)).loc v x : ℂˣ) : ℂ) = ((η.loc v x : ℂˣ) : ℂ)⁻¹ := by
  rw [LocalCoefficients.Lift.pow_loc]
  simp
theorem attached_character_inv {ι : Ql l ≃+* ℂ} {η : Hecke K} {e : ℤ} {θ : G → (Ol l)ˣ} (a : IsAttachedHalfExponent η.cusp ι e (c1 θ)) :
    IsAttachedHalfExponent (η.pow (-1)).cusp ι (-e) (c1 fun g => (θ g)⁻¹) := by
  obtain ⟨r, -, f⟩ := AutomorphyLifting.E.HalfExponentBaseChange.isAttachedHalfExponent_iff.1 a
  obtain ⟨P₀, hP₀, -⟩ := DworkFamily.ClearedFamilyPolarisation.ex_over (Fact.out : l.Prime)
  have v0 : AutomorphicTensorProduct.Pl K := (pt K P₀ hP₀).v
  have s1 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae (k := K) inferInstance (DworkFamily.FiniteOrderTwist.sat_unif BaseChangeAndInduction.Main.glob v0 η)
  have s2 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae (k := K) inferInstance (DworkFamily.FiniteOrderTwist.sat_unif BaseChangeAndInduction.Main.glob v0 (η.pow (-1)))
  refine AutomorphyLifting.E.HalfExponentBaseChange.isAttachedHalfExponent_iff.2 ⟨WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (WeilDeligneTheory.A.isWeilCharacter_inv (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 r)), ka.sph_AE _, ?_⟩
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and f (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and s1 s2)) fun P m H => ?_
  obtain ⟨⟨un, fr⟩, h1, h2⟩ := H
  refine ⟨fun g hg => Units.ext ?_, fun φ hφ => ?_⟩
  · have t := congrArg (fun x : GL (Fin 1) (Ql l) => x.val 0 0) (un g hg)
    simp only [DworkFamily.FiniteOrderTwist.c1_gen, Matrix.diagonal_apply_eq, Units.val_one, Matrix.one_apply_eq] at t
    have : θ g = 1 := Units.ext (Subtype.ext t)
    rw [DworkFamily.FiniteOrderTwist.c1_gen, this]
    simp
  · have t := fr φ hφ
    rw [DworkFamily.FiniteOrderTwist.charpoly_char_eq_X_sub_C, AutomorphyLifting.E.HalfExponentBaseChange.tF, dif_pos m, h1 m] at t
    rw [DworkFamily.FiniteOrderTwist.charpoly_char_eq_X_sub_C, AutomorphyLifting.E.HalfExponentBaseChange.tF, dif_pos m, h2 m, sq_neg P]
    have pf : ∀ x : ℂ, AutomorphicRepresentationsGL.polyOf {x} = X - C x := fun x => by simp [AutomorphicRepresentationsGL.polyOf]
    have hi : ∀ u : (Ol l)ˣ, (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = ((u : Ol l) : Ql l)⁻¹ := fun u =>
      eq_inv_of_mul_eq_one_left (by rw [← MulMemClass.coe_mul, ← Units.val_mul]; simp)
    rw [Multiset.map_singleton, pf] at t ⊢
    have t' := C_injective (sub_right_injective t)
    refine congrArg (fun x => X - C x) ?_
    rw [hi, map_inv₀, t', mul_inv]
    exact congrArg (_ * ·) (loc_inv η _ _).symm
end
end TotallyRealModularity.ResidualDeterminantField
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke IsGaloisCharacterOfHecke)
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄)
open DworkFamily.CharacterTwistImage (residueUnit₃ teichmullerUnitLift)
noncomputable section
namespace TotallyRealModularity.ResidualDeterminantField
open G Pg
variable {l : ℕ} [Fact l.Prime]
theorem uinv (u : (Ol l)ˣ) : (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = ((u : Ol l) : Ql l)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← MulMemClass.coe_mul, ← Units.val_mul]; simp)
def dl (R : Rep 2 (Ol l)) (g : G) : (Ol l)ˣ := (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g * Matrix.GeneralLinearGroup.det (R g))⁻¹
theorem det_val (R : Rep 2 (Ol l)) (g : G) : (((Matrix.GeneralLinearGroup.det (R g) : (Ol l)ˣ) : Ol l) : Ql l) = (gen R g).val.det :=
  RingHom.map_det (algebraMap (Ol l) (Ql l)) (R g).val
theorem coe_invCyclotomicDet_eq (R : Rep 2 (Ol l)) (g : G) : (((dl R g : (Ol l)ˣ) : Ol l) : Ql l) = (eps l g * (gen R g).val.det)⁻¹ := by
  rw [dl, uinv, Units.val_mul, MulMemClass.coe_mul, det_val, WeilDeligneTheory.A.coe_integralCyclotomicCharacter]
theorem isCharacter_det {H : Subgroup G} {R : Rep 2 (Ol l)} (hR : IsRep H R) : TensorProductLifting.IsCh H fun g => Matrix.GeneralLinearGroup.det (R g) := by
  refine ⟨fun a ha b hb => by simp only [hR.1 a ha b hb, map_mul], ?_⟩
  simp only [det_val]
  exact (Continuous.matrix_det continuous_id).comp_continuousOn hR.2
theorem isCharacter_invCyclotomicDet {H : Subgroup G} {R : Rep 2 (Ol l)} (hR : IsRep H R) : TensorProductLifting.IsCh H (dl R) :=
  WeilDeligneTheory.A.isWeilCharacter_inv (WeilDeligneTheory.A.isWeilCharacter_mul WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter (isCharacter_det hR))
theorem ru9_dl_eq_one_of_ek_mul_det_eq_one {R : Rep 2 (Ol l)} {g : G} (h : ek l g * (red R g).val.det = 1) : residueUnit₃ l (dl R g) = 1 := by
  obtain ⟨e, h1, h2⟩ := eps_res (l := l) g
  have k : ek l g = residue (Ol l) e := by
    rw [h2, ek, ZMod.natCast_val]
    rfl
  have d2 : (red R g).val.det = residue (Ol l) (R g).val.det := (RingHom.map_det (residue (Ol l)) _).symm
  have e1 : ((WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g : (Ol l)ˣ) : Ol l) = e := Subtype.ext (by rw [WeilDeligneTheory.A.coe_integralCyclotomicCharacter, h1])
  rw [dl, map_inv, inv_eq_one, map_mul]
  refine Units.ext ?_
  show residue (Ol l) ((WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g : (Ol l)ˣ) : Ol l) * residue (Ol l) (R g).val.det = 1
  rw [e1, ← k, ← d2, h]
theorem teich {L : Fld} (fL : FiniteDimensional ℚ L) {θ : G → (Ol l)ˣ} (hr : IsRep (Gal L) (c1 θ)) :
    ∃ θ₀ : G → (Ol l)ˣ, IsRep (Gal L) (c1 θ₀) ∧ Sm (Gal L) θ₀ ∧ Sm (Gal L) (fun g => residueUnit₃ l (θ g)) ∧
      (∀ g, residueUnit₃ l (θ₀ g) = residueUnit₃ l (θ g)) ∧ ∀ a b, residueUnit₃ l (θ a) * residueUnit₃ l (θ b) = 1 → θ₀ a * θ₀ b = 1 := by
  obtain ⟨N, fN, hN⟩ := hf.exists_finite_field_ru_eq_one fL hr
  have hom : IsHom (Gal L) θ := (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 hr).1
  have s : Sm (Gal L) (fun g => residueUnit₃ l (θ g)) := ⟨N, fN, fun g _ m => (hN g m).2⟩
  have h0 : IsHom (Gal L) fun g => teichmullerUnitLift l (residueUnit₃ l (θ g)) := fun a ha b hb => by simp only [hom a ha b hb, map_mul]
  have s0 : Sm (Gal L) fun g => teichmullerUnitLift l (residueUnit₃ l (θ g)) := ⟨N, fN, fun g _ m => by
    show teichmullerUnitLift l (residueUnit₃ l (θ g)) = 1
    rw [show residueUnit₃ l (θ g) = 1 from (hN g m).2, map_one]⟩
  exact ⟨fun g => teichmullerUnitLift l (residueUnit₃ l (θ g)), WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (DworkFamily.CharacterTwistImage.isCh_of_isHom_of_sm h0 s0), s0, s, fun g => DworkFamily.CharacterTwistImage.residueUnit_teichmullerUnitLift _,
    fun a b e => by rw [← map_mul, e, map_one]⟩
theorem multisetSum_singleton_eq_map_add {A : Type} [Add A] (s : Multiset A) (z : A) : multisetSumset s {z} = s.map (· + z) := by
  simp [multisetSumset, Multiset.bind_singleton]
theorem pol_tw {F L : Fld} (hkp : F ≤ kp L) (hFL : F ≤ L) {R : Rep 2 (Ol l)} {θ : G → (Ol l)ˣ} (hR : IsHom (Gal F) R)
    (hθ : IsHom (Gal L) θ) (hs : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L, θ g * θ (s * g * s⁻¹) = dl R g) :
    Pol (kp L) L (eps l) (gen (TensorProductLifting.tw R θ)) := by
  intro s hs' sn g hg
  have sF := Gal_anti hkp hs'
  have gF := Gal_anti hFL hg
  have hT : IsHom (Gal F) (gen R) := AutomorphyLiftingStatement.IsHom.gen hR
  have e1 : (gen R (s * g * s⁻¹)).val.trace = (gen R g).val.trace := by
    rw [hT _ (mul_mem sF gF) _ (inv_mem sF), hT _ sF _ gF, LocalLiftingRing.IsHom.inv hT sF, Units.val_mul, Units.val_mul,
      Matrix.trace_units_conj]
  have d0 : (gen R g).val.det ≠ 0 := (Matrix.isUnits_det_units (gen R g)).ne_zero
  have ep0 : eps l g ≠ 0 := AutomorphicRepresentationsGL.eps_ne g
  have a0 : ((θ g : Ol l) : Ql l) ≠ 0 := (Units.map (algebraMap (Ol l) (Ql l) : Ol l →* Ql l) (θ g)).ne_zero
  have rel := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (hs s hs' sn g hg)
  simp only [Units.val_mul, MulMemClass.coe_mul, coe_invCyclotomicDet_eq] at rel
  rw [AutomorphicRepresentationsGL.gen_tw, AutomorphicRepresentationsGL.gen_tw, Matrix.trace_smul, Matrix.trace_smul, e1, LocalLiftingRing.IsHom.inv hT gF,
    CyclicDescentNormLemmas.tr_inv2 _ (inv_mul_cancel₀ d0), LocalLiftingRing.IsHom.inv hθ hg, uinv]
  simp only [smul_eq_mul, Nat.add_one_sub_one, pow_one]
  have b : ((θ (s * g * s⁻¹) : Ol l) : Ql l) = ((θ g : Ol l) : Ql l)⁻¹ * (eps l g * (gen R g).val.det)⁻¹ := by
    rw [← rel]
    field_simp
  rw [b]
  field_simp
theorem c1_eq {θ : G → (Ol l)ˣ} {g : G} (h : c1 θ g = 1) : θ g = 1 := by
  have t := congrArg (fun x : GL (Fin 1) (Ol l) => x.val 0 0) h
  refine Units.ext ?_
  simpa [c1, TensorProductLifting.dg] using t
theorem tw_one' {n : ℕ} {R : Rep n (Ol l)} {θ : G → (Ol l)ˣ} {g : G} (a : R g = 1) (b : θ g = 1) : TensorProductLifting.tw R θ g = 1 :=
  Units.ext (by rw [AutomorphicRepresentationsGL.tw_val, a, b]; simp)
theorem ae_tw {F L : Fld} [NumberField L] {R : Rep 2 (Ol l)} {θ : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {η : Cusp L (Fin 1)} {e : ℤ}
    (le : F ≤ L) (h : AutomorphyLifting.UnrAe F R) (a : IsAttachedHalfExponent η ι e (c1 θ)) : AutomorphyLifting.UnrAe L (TensorProductLifting.tw R θ) := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨-, B, hB⟩ := a
  refine ⟨S ∪ B, fun P hP o g hg => ?_⟩
  obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.off_union o
  exact tw_one' (hS P hP o1 g ⟨hg.1, Gal_anti le hg.2⟩) (c1_eq ((hB P hP o2).2.1 g hg))
theorem fin_tw {F L : Fld} {R : Rep 2 (Ol l)} {θ : G → (Ol l)ˣ} (le : F ≤ L) (h : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll F R) (a : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L (c1 θ)) :
    AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L (TensorProductLifting.tw R θ) := fun P hP hl => by
  obtain ⟨N₁, f₁, h₁⟩ := h P hP hl
  obtain ⟨N₂, f₂, h₂⟩ := a P hP hl
  refine ⟨N₁ ⊔ N₂, inferInstance, fun g hg => ?_⟩
  obtain ⟨m1, m2⟩ := mem_Gal_sup.1 hg.2
  exact tw_one' (h₁ g ⟨⟨hg.1.1, Gal_anti le hg.1.2⟩, m1⟩) (c1_eq (h₂ g ⟨hg.1, m2⟩))
theorem Pcr_and_dR_twist_sumM {F L : Fld} (fL : FiniteDimensional ℚ L) (hFL : F ≤ L) {R : Rep 2 (Ol l)} {θ : G → (Ol l)ˣ} {h : HodgeTateWeightFamily l}
    {m : (Qb →+* Ql l) → ℤ} (rR : IsRep (Gal F) R) (rθ : IsRep (Gal L) (c1 θ)) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) (c : PadicHodge.D.IsPotentiallyCrystalline₂ F P R) (d : PadicHodge.D.dR 2 l F P R h) (cθ : PadicHodge.D.IsPotentiallyCrystalline₂ L P (c1 θ))
    (dθ : PadicHodge.D.dR 1 l L P (c1 θ) fun j => {m j}) :
    PadicHodge.D.IsPotentiallyCrystalline₂ L P (TensorProductLifting.tw R θ) ∧ PadicHodge.D.dR 2 l L P (TensorProductLifting.tw R θ) fun j => multisetSumset (h j) {m j} := by
  obtain ⟨k, lek, fk, c⟩ := c
  obtain ⟨k', lek', fk', c'⟩ := cθ
  have fM : FiniteDimensional ℚ (k ⊔ k' : Fld) := inferInstance
  have lo1 : AutomorphyLiftingStatement.loc (k ⊔ k') P ≤ AutomorphyLiftingStatement.loc k P := inf_le_inf_left _ (Gal_anti le_sup_left)
  have lo2 : AutomorphyLiftingStatement.loc (k ⊔ k') P ≤ AutomorphyLiftingStatement.loc k' P := inf_le_inf_left _ (Gal_anti le_sup_right)
  have lL : L ≤ k ⊔ k' := lek'.trans le_sup_right
  have lo3 : AutomorphyLiftingStatement.loc L P ≤ AutomorphyLiftingStatement.loc F P := inf_le_inf_left _ (Gal_anti hFL)
  have i1 : IsRep (AutomorphyLiftingStatement.loc (k ⊔ k') P) R := rR.mono (inf_le_right.trans (Gal_anti (hFL.trans lL)))
  have i2 : IsRep (AutomorphyLiftingStatement.loc (k ⊔ k') P) (c1 θ) := rθ.mono (inf_le_right.trans (Gal_anti lL))
  have c₁ : PadicHodge.D.cris 2 l (k ⊔ k') P R := PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) fM lo1 ⟨1, by simp⟩ c
  have c₂ : PadicHodge.D.cris 1 l (k ⊔ k') P (c1 θ) := PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) fM lo2 ⟨1, by simp⟩ c'
  exact ⟨⟨k ⊔ k', lL, fM, DworkFamily.ClearedFamilyPolarisation.cris_tw K.sim ⟨fM, hP, hl⟩ i1 i2 c₁ c₂⟩,
    DworkFamily.ClearedFamilyPolarisation.deRham_twist_weights_sum K.sim ⟨fL, hP, hl⟩ (rR.mono (inf_le_right.trans (Gal_anti hFL))) (rθ.mono inf_le_right)
      (PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fL lo3 ⟨1, by simp⟩ d) dθ⟩
theorem reg_sum {w : ℤ} {h : HodgeTateWeightFamily l} (hw : IsRegularPureWeight w h) (m : (Qb →+* Ql l) → ℤ) (P : Ideal Zb) :
    Regular 2 P fun j => multisetSumset (h j) {m j} := fun j _ => by
  obtain ⟨a, b, ab, -, e⟩ := hw j
  simp only [multisetSum_singleton_eq_map_add, e, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.nodup_cons,
    Multiset.mem_singleton, Multiset.card_cons, Multiset.card_singleton, Multiset.nodup_singleton, and_true]
  intro q
  omega
theorem lift_w (hAt : AutomorphyLifting.E.At) (hT : ThX) {w : ℤ} {h : HodgeTateWeightFamily l} {F N L : Fld} [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ)
    {R : Rep 2 (Ol l)} (tF : TR F) (t : PotCrystallineRegularWeightRep w h F R) (fz : IsHom (Gal F) (red R)) (hFN : F ≤ N) (hNL : N ≤ L)
    (hd : ∀ g ∈ Gal N, ek l g * (red R g).val.det = 1) (big : Big L (red R)) (ra : IsResiduallyAutomorphicOverCM ι L (red R))
    (Qf : Rep 2 (Ol l) → Prop) (hQ : ∀ θ : G → (Ol l)ˣ, AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L (c1 θ) → Qf (TensorProductLifting.tw R θ))
    (hl : ∀ (π : Cusp L (Fin 2)) (r R' : Rep 2 (Ol l)) (h' : HodgeTateWeightFamily l), IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf 2) r → AutomorphyLifting.IsPolarisedLift L R' r → Qf R' →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ L P R' ∧ PadicHodge.D.dR 2 l L P R' h' ∧ Regular 2 P h') →
      ∃ π₁ : Cusp L (Fin 2), IsUnitaryConjSelfDual π₁ ∧ π₁.IsRegularAlgebraic ∧ AutomorphyLifting.E.InfinityTypeMatchesHodgeTate ι π₁ h' ∧ IsAttachedHalfExponent π₁ ι (hf 2) R') :
    ∃ π : Cusp L (Fin 2), IsAttachedUnitaryOfWeight ι w h R π := by
  obtain ⟨π, r, cs, rA, at', iso⟩ := ra
  have hFL := hFN.trans hNL
  have fL : FiniteDimensional ℚ L := inferInstance
  have rL := t.rep.mono (Gal_anti hFL)
  obtain ⟨n, n0, hn⟩ := t.det
  obtain ⟨θ, η, m, uη, aη, hs, fθ, iη, pθ⟩ := hT l w F L ι (dl R) tF hFL (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (isCharacter_invCyclotomicDet t.rep))
    (fun c hc => Units.ext (Subtype.ext (by
      show ((dl R c : Ol l) : Ql l) = 1
      rw [coe_invCyclotomicDet_eq, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation hc, t.odd c hc]
      norm_num))) ⟨n, n0, fun g hg => by
      have e0 : eps l g ≠ 0 := AutomorphicRepresentationsGL.eps_ne g
      have d0 : (gen R g).val.det ≠ 0 := (Matrix.isUnits_det_units (gen R g)).ne_zero
      have e : (eps l g * (gen R g).val.det)⁻¹ * eps l g ^ (1 - w) = ((gen R g).val.det * eps l g ^ w)⁻¹ := by
        rw [zpow_sub₀ e0, zpow_one]
        field_simp
      rw [coe_invCyclotomicDet_eq, e, inv_pow, hn g hg, inv_one]⟩
  have rθ : IsRep (Gal L) (c1 θ) := aη.1
  have chθ := WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 rθ
  obtain ⟨θ₀, r₀, s₀, sθ, e₀, m₀⟩ := teich fL rθ
  have hp : ∀ c, GreenbergWilesCohomology.Conj c → ∀ g ∈ Gal L, θ₀ g * θ₀ (c * g * c⁻¹) = 1 := fun c hc g hg => m₀ _ _ (by
    rw [← map_mul, hs c (kb.conj_mem hc) (quotientKrullDim.complexConj_not_mem_gal₄ hc) g hg]
    exact ru9_dl_eq_one_of_ek_mul_det_eq_one (hd g (Gal_anti hNL hg)))
  obtain ⟨π', c', ra', a'⟩ := res_tw hAt ι cs rA at' r₀ s₀ hp
  have iso' : Iso (Gal L) (red (TensorProductLifting.tw R θ)) (red (TensorProductLifting.tw r θ₀)) := by
    rw [DworkFamily.CharacterTwistImage.red_tw, DworkFamily.CharacterTwistImage.red_tw, show (fun g => residueUnit₃ l (θ₀ g)) = fun g => residueUnit₃ l (θ g) from funext e₀]
    exact DworkFamily.CharacterTwistImage.iso_tw _ iso
  have big' : Big L (red (TensorProductLifting.tw R θ)) := by
    rw [DworkFamily.CharacterTwistImage.red_tw]
    exact DworkFamily.F.big_image_twist_stable l 2 L (red R) _ (fun a ha b hb => fz a (Gal_anti hFL ha.1) b (Gal_anti hFL hb.1))
      (fun a ha b hb => by simp only [chθ.1 a ha b hb, map_mul]) sθ big
  have lf : AutomorphyLifting.IsPolarisedLift L (TensorProductLifting.tw R θ) (TensorProductLifting.tw r θ₀) := ⟨AutomorphicRepresentationsGL.rep_tw rL chθ, pol_tw (hf.totallyReal_le_maximalRealSubfield tF hFL) hFL t.rep.1 chθ.1 hs, iso',
    ae_tw hFL t.ae aη, big'⟩
  obtain ⟨π₁, c₁, -, i₁, a₁⟩ := hl π' _ (TensorProductLifting.tw R θ) (fun j => multisetSumset (h j) {m j}) c' ra' a' lf (hQ θ fθ) fun P hP hl' =>
    have q := Pcr_and_dR_twist_sumM fL hFL t.rep rθ hP hl' (t.pcr P hP hl').1 (t.pcr P hP hl').2 (pθ P hP hl').1 (pθ P hP hl').2
    ⟨q.1, q.2, reg_sum t.hw m P⟩
  have ai : IsAttachedHalfExponent (η.pow (-1)).cusp ι (w - 1) (c1 fun g => (θ g)⁻¹) := by
    have := attached_character_inv aη
    rwa [neg_sub] at this
  have ap := ((hAt l 2 L ι π₁ (hf 2) (TensorProductLifting.tw R θ)).2 two_pos c₁.1 a₁).2.1 _ _ _ ai
  rw [DworkFamily.CharacterTwistImage.tw_inv, show hf 2 + (w - 1) = w by simp [hf]] at ap
  refine ⟨π₁.tw (η.pow (-1)), BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ (fun x => ?_) c₁.1, fun φ => ?_, ap⟩
  · have u := (AutomorphicRepresentationsGL.Hecke.unitary_iff η).1 uη x
    show ‖(((η.χ x ^ (-1 : ℤ) : ℂˣ)) : ℂ)‖ = 1
    simp [u]
  · have e : (π₁.tw (η.pow (-1))).tw η = π₁ := hv.tw_inv_tw π₁ η
    have q := da.inf_tw (π₁.tw (η.pow (-1))) η (rsC L φ)
    rw [e, i₁ φ, iη φ, multisetSum_singleton_eq_map_add] at q
    simp only [multisetSum_singleton_eq_map_add] at q
    refine Multiset.map_injective (add_left_injective (((1 - w : ℤ) : ℂ) / 2 - m (ι.symm.toRingHom.comp φ))) ?_
    refine q.symm.trans ?_
    rw [Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp]
    push_cast
    ring
end TotallyRealModularity.ResidualDeterminantField
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄)
noncomputable section
namespace TotallyRealModularity.ResidualDeterminantField
open G Pg CyclicDescentNormLemmas
variable {l : ℕ} [Fact l.Prime]
theorem core (hAt : AutomorphyLifting.E.At) (hT : ThX) (lk : LgK) (eg : DisjointCMDescentRegular) (su : SolubleDescentRegularWeight) {w : ℤ} {h : HodgeTateWeightFamily l} {F : Fld} [NumberField F]
    {ι : Ql l ≃+* ℂ} {R : Rep 2 (Ol l)} {Q : ResidualMatrixCondition} {k₀ : Subfield (kl l)} {Y : GL (Fin 2) (kl l)} (l7 : 7 ≤ l) (tF : TR F)
    (t : PotCrystallineRegularWeightRep w h F R) (rs : LargeResidualData Q F (red R) k₀ Y) {A : Fld → Fld → Prop} (Qf : Fld → Rep 2 (Ol l) → Prop)
    (hQ : ∀ (L : Fld) (θ : G → (Ol l)ˣ), F ≤ L → AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L (c1 θ) → Qf L (TensorProductLifting.tw R θ))
    (rp : ∀ N : Fld, TR N → (∀ g ∈ Gal N, ek l g * (red R g).val.det = 1) → LargeResidualData Q N (red R) k₀ Y → ∀ X : Fld,
      FiniteDimensional ℚ X → GalOver N X → ∃ (K E₀ L : Fld) (_ : NumberField L) (_ : IsCMField L), L = K ⊔ E₀ ∧
        GalOver N K ∧ TR K ∧ ImaginaryQuadratic E₀ ∧ HasLargeImage₂ (Gal L) (red R) k₀ Y ∧ IsResiduallyAutomorphicOverCM ι L (red R) ∧ A N L ∧
        ∃ B : Fld, SolStep N B ∧ TR B ∧ B ≤ K ∧ B ≤ X ∧ LinearlyDisjointFromGalois B L X)
    (Hl : ∀ (N L : Fld) [NumberField L] [IsCMField L], (∀ g ∈ Gal F, g ∈ Gal N ↔ ek l g * (red R g).val.det = 1) → A N L →
      ∀ (π : Cusp L (Fin 2)) (r R' : Rep 2 (Ol l)) (h' : HodgeTateWeightFamily l), IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf 2) r → AutomorphyLifting.IsPolarisedLift L R' r → Qf L R' →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ L P R' ∧ PadicHodge.D.dR 2 l L P R' h' ∧ Regular 2 P h') →
      ∃ π₁ : Cusp L (Fin 2), IsUnitaryConjSelfDual π₁ ∧ π₁.IsRegularAlgebraic ∧ AutomorphyLifting.E.InfinityTypeMatchesHodgeTate ι π₁ h' ∧ IsAttachedHalfExponent π₁ ι (hf 2) R') :
    ∃ π : Cusp F (Fin 2), IsAttachedUnitaryOfWeight ι w h R π := by
  have fF := tF.1
  obtain ⟨N, tN, sN, mN⟩ := exN tF rs.fz fun c hc => ek_mul_det_red_eq_one (by
    rw [AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation hc, t.odd c hc]
    norm_num)
  have fN := tN.1
  have : NumberField N := nf N
  have hFN := sN.1
  have leN := Gal_anti hFN
  have fzU : ∀ {M : Fld}, F ≤ M → IsOpenKernelHom (Gal M) (red R) := fun h => by
    obtain ⟨a₁, M₀, f₀, k₀'⟩ := rs.fz
    exact ⟨a₁.mono (Gal_anti h), M₀, f₀, fun g hg => k₀' g ⟨Gal_anti h hg.1, hg.2⟩⟩
  have lgN : HasLargeImage₂ (Gal N) (red R) k₀ Y := (lk l F (red R) k₀ Y l7 fF rs.fz rs.lg).2.1 N sN
  have rsN : LargeResidualData Q N (red R) k₀ Y := ⟨fzU hFN, lgN, fun g hg => rs.cnd g (leN hg)⟩
  have dtN : ∀ g ∈ Gal N, ek l g * (red R g).val.det = 1 := fun g hg => (mN g (leN hg)).1 hg
  have gN : GalOver N N := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨K₁, E₁, L₁, _, _, rfl, g₁, tK₁, iE₁, lg₁, ra₁, a₁, -⟩ := rp N tN dtN rsN N fN gN
  have gL₁ : GalOver N (K₁ ⊔ E₁) := go_sup g₁ fun g _ h hh => conj_mem_galois_imaginaryQuadratic iE₁ g hh
  have fL₁ : FiniteDimensional ℚ (K₁ ⊔ E₁ : Fld) := inferInstance
  obtain ⟨K₂, E₂, L₂, _, _, rfl, g₂, tK₂, iE₂, lg₂, ra₂, a₂, B, sB, tB, bK₂, bL₁, dj⟩ := rp N tN dtN rsN _ fL₁ gL₁
  have gL₂ : GalOver N (K₂ ⊔ E₂) := go_sup g₂ fun g _ h hh => conj_mem_galois_imaginaryQuadratic iE₂ g hh
  have fL₂ : FiniteDimensional ℚ (K₂ ⊔ E₂ : Fld) := inferInstance
  have fB := tB.1
  have : NumberField B := nf B
  have hNB := Gal_anti sB.1
  have hN₁ : F ≤ K₁ ⊔ E₁ := hFN.trans gL₁.1
  have hN₂ : F ≤ K₂ ⊔ E₂ := hFN.trans gL₂.1
  have lgLL := ((lk l N (red R) k₀ Y l7 fN (fzU hFN) lgN).2.2.2) _ _ gL₁ gL₂ lg₁ lg₂
  have fLL : FiniteDimensional ℚ ((K₁ ⊔ E₁) ⊔ (K₂ ⊔ E₂) : Fld) := inferInstance
  have irr : Irr (Gal ((K₁ ⊔ E₁) ⊔ (K₂ ⊔ E₂))) (red R) :=
    (lk l _ (red R) k₀ Y l7 fLL (fzU (hN₁.trans le_sup_left)) lgLL).1.1
  have big₁ := (lk l _ (red R) k₀ Y l7 fL₁ (fzU hN₁) lg₁).1.2 fun g hg => dtN g (Gal_anti gL₁.1 hg)
  have big₂ := (lk l _ (red R) k₀ Y l7 fL₂ (fzU hN₂) lg₂).1.2 fun g hg => dtN g (Gal_anti gL₂.1 hg)
  obtain ⟨π₁, at₁⟩ := lift_w hAt hT ι tF t rs.fz.1 hFN gL₁.1 dtN big₁ ra₁ (Qf _) (fun θ a => hQ _ θ hN₁ a) (Hl N _ mN a₁)
  obtain ⟨π₂, at₂⟩ := lift_w hAt hT ι tF t rs.fz.1 hFN gL₂.1 dtN big₂ ra₂ (Qf _) (fun θ a => hQ _ θ hN₂ a) (Hl N _ mN a₂)
  have hFB := Gal_anti (hFN.trans sB.1)
  obtain ⟨S, hS⟩ := t.ae
  have aeN : AutomorphyLifting.UnrAe N R := ⟨S, fun P hP o g hg => hS P hP o g ⟨hg.1, leN hg.2⟩⟩
  have m := eg l w B _ _ ι h R π₁ π₂ t.hw tB ⟨bL₁, fun g hg h hh => gL₁.2 g (hNB hg) h hh⟩
    ⟨bK₂.trans le_sup_left, fun g hg h hh => gL₂.2 g (hNB hg) h hh⟩ dj (t.rep.mono hFB)
    ⟨S, fun P hP o g hg => hS P hP o g ⟨hg.1, hFB hg.2⟩⟩ irr at₁ at₂
  have iB : Irr (Gal B) (red R) := Irr.mono irr (Gal_anti (bL₁.trans le_sup_left))
  have iN : Irr (Gal N) (red R) := Irr.mono iB hNB
  exact su l w F N ι h R t.hw tF tN sN t.rep t.ae iN (su l w N B ι h R t.hw tN tB sB (t.rep.mono leN) aeN iB m)
end TotallyRealModularity.ResidualDeterminantField
namespace TotallyRealModularity.G
open ResidualDeterminantField
theorem fontaineMazurFiniteInertiaImplication_holds : FontaineMazurFiniteInertiaImplication := by
  intro lw at' lk th eg su C Q hC rpa l w _ F _ ι h R k₀ Y hl tF t fi rs
  refine core at' th lk eg su (by omega) tF t rs (A := fun _ _ => True) (fun L R' => AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L R')
    (fun L θ le a => fin_tw le fi a) (fun N tN dN rsN X fX gX => ?_)
    fun N L _ _ _ _ π r R' h' cs ra a lf fi' p => lw l 2 L ι π r R' h' (by omega) (fun d => ?_) cs ra a lf fi' p
  · obtain ⟨K, E, L, a, b, c, d, e, f, g, i, j⟩ := rpa l N X ι (red R) k₀ Y hl tN fX gX rsN dN
    exact ⟨K, E, L, a, b, c, d, e, f, g, i, trivial, j⟩
  · have := Nat.le_of_dvd (by norm_num) d
    omega
theorem fontaineMazurAnyRamificationImplication_holds : FontaineMazurAnyRamificationImplication := by
  intro lm at' lk th eg su C Q hC rpa
  obtain ⟨C₀, lg⟩ := lm 2
  refine ⟨max C C₀, fun l w _ F _ ι h R k₀ Y hl tF t rs ⟨g, gF, eg', om⟩ => ?_⟩
  have h1 : C < l := lt_of_le_of_lt (le_max_left _ _) hl
  have h2 : C₀ < l := lt_of_le_of_lt (le_max_right _ _) hl
  refine core at' th lk eg su (by omega) tF t rs
    (A := fun N L => (Gal (cyc l)).relIndex (Gal L) = (Gal (cyc l)).relIndex (Gal N)) (fun _ _ => True)
    (fun _ _ _ _ => trivial) (fun N tN dN rsN X fX gX => rpa l N X ι (red R) k₀ Y h1 tN fX gX rsN dN)
    fun N L _ _ mN hA π r R' h' cs ra a lf _ p => lg l L ι π r R' h' h2 (by omega)
      (by rw [hA]; exact idx ((mN g gF).2 eg') om) cs ra a lf p
end TotallyRealModularity.G
end
end
