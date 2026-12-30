import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTotallyReal.DihedralCosetSpan
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.BiquadraticBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.RamifiedCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Twists
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.BiquadraticDescent
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.Y
namespace SelfDualBaseChangeSquares
open AutomorphyLifting.E AutomorphyLifting.E.GaloisAscentSplitSquares
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open AutomorphicTensorProduct (Isob WBC cf)
variable {l n : ℕ} [Fact l.Prime]

lemma conj_mem {F : Fld} [NumberField F] [IsTotallyReal F] {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal F := by
  obtain ⟨φ, hφ⟩ := hc
  refine mem_Gal.2 fun x hx => φ.injective ?_
  rw [hφ x]
  have r := IsTotallyReal.isReal (K := F) (InfinitePlace.mk (φ.comp (algebraMap F Qb)))
  have c := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 r)
  exact congrArg (fun f : F →+* ℂ => f ⟨x, hx⟩) c

lemma le_maximalTotallyReal {F K : Fld} [NumberField F] [IsTotallyReal F] (h : F ≤ K) : F ≤ kp K := fun x hx =>
  ⟨h hx, (IntermediateField.mem_fixedField_iff _ _).2 fun f hf =>
    mem_Gal.1 ((Subgroup.closure_le (Gal F)).2 (fun _ hc => conj_mem hc) hf) x hx⟩

lemma pol_up {F K : Fld} [NumberField F] [IsTotallyReal F] (h : F ≤ K) {R : Rep n (Ol l)} (L : IsRep (Gal F) R)
    (pol : ∀ g ∈ Gal F, eps l g ^ (n - 1) * (gen R g).val.trace = (gen R g⁻¹).val.trace) :
    Pol (kp K) K (eps l) (gen R) := by
  intro s hs _ g hg
  have hr : IsHom (Gal F) (gen R) := hu.hom_gen L.1
  have sF : s ∈ Gal F := Gal_anti (le_maximalTotallyReal h) hs
  have gF : g ∈ Gal F := Gal_anti h hg
  have e : gen R (s * g * s⁻¹) = gen R s * gen R g * (gen R s)⁻¹ := by
    rw [hr _ (mul_mem sF gF) _ (inv_mem sF), hr _ sF _ gF, hr.inv sF]
  rw [e, ← pol g gF]
  congr 1
  simp only [Units.val_mul]
  exact Matrix.trace_units_conj _ _

lemma liftingHypotheses_of_totallyReal {F K : Fld} [NumberField F] [IsTotallyReal F] (h : F ≤ K) {R r : Rep n (Ol l)} (L : TotallyRealLiftingHypotheses F R r)
    (b : Big K (red R)) : IsPolarisedLift K R r := by
  obtain ⟨B, hB⟩ := L.ae
  exact ⟨DworkFamily.BrauerDescentCMFields.isRep_mono (Gal_anti h) L.rep, pol_up h L.rep L.pol, mm1.iso_mono (Gal_anti h) L.iso,
    ⟨B, fun P hm o => DworkFamily.BrauerDescentCMFields.unram_mono h (hB P hm o)⟩, b⟩

theorem step (gl : BaseChangeAndInduction.Glob) (p1 : BaseChangeAndInduction.P1) (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) {K K' : Fld} [NumberField K] [NumberField K']
    [IsTotallyReal K] [IsCMField K'] {s σ η} (C : AutomorphicRepresentationsGL.CycExt K K' 2 s σ η) {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ}
    {R : Rep n (Ol l)} (hn : 0 < n) (u : π.Unitary) (h : IsAttachedHalfExponent π ι e R) (irr : Irr (Gal K') (gen R)) :
    ∃ π' : Cusp K' (Fin n), π'.Unitary ∧ WBC C.le {cf π hn} {cf π' hn} := by
  have hd := Nat.prime_two
  have ua := unit_singleton_of_unitary hn u
  obtain ⟨A', uA, wA⟩ := bcw K K' C.le (.inl inferInstance) (.inr inferInstance) _ ua
  by_cases ht : AutomorphicTensorProduct.twI η {cf π hn} = {cf π hn}
  · exfalso
    have ht' : π.tw η = π := eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 (Multiset.singleton_inj.1 ht))).2
    obtain ⟨ξ, hξ, hs⟩ := C.hom
    obtain ⟨χ, hχ, a⟩ := C.eta
    have s1 : s ∉ Gal K' := fun m => by
      have := (hξ ⟨s, C.mem⟩).2 m
      rw [hs] at this
      exact one_ne_zero (ofAdd_eq_one.1 this)
    exact ka.no_twist hn h.1 C.le irr C.mem s1 (HalfExponentBaseChange.tr_zero gl inferInstance hn h hχ a ht')
  · have c : A'.card = 1 := by
      rw [BaseChangeAndInduction.TwistActionPoleCount.isobaricTwist_eq_map, Multiset.map_singleton, Multiset.singleton_inj] at ht
      have h0 := BaseChangeAndInduction.TwistActionPoleCount.Tt_zero η
      have c1 : BaseChangeAndInduction.ipI A' A' = 1 := by
        rw [BaseChangeAndInduction.TwistActionPoleCount.scalarProduct_weakBaseChange C hd p1 ua ua uA uA wA wA, BaseChangeAndInduction.TwistActionPoleCount.twistOrbitSum_singleton, BaseChangeAndInduction.TwistActionPoleCount.isobaricInner_singleton]
        have := BaseChangeAndInduction.TwistActionPoleCount.count_orbit (fun j => BaseChangeAndInduction.TwistActionPoleCount.HeckePowerTwist η j (cf π hn)) hd.pos fun j hj hjd => by
          obtain rfl : j = 1 := by omega
          simpa [h0] using ht
        simpa [h0] using this
      have cl := BaseChangeAndInduction.TwistActionPoleCount.card_le_isobaricInner A'
      have ne : A' ≠ 0 := by rintro rfl; rw [show BaseChangeAndInduction.ipI (0 : Isob K') 0 = 0 from rfl] at c1; omega
      have := Multiset.card_pos.2 ne; omega
    obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 c
    have rk := ka.rank_eq gl C.le hn b wA
    obtain ⟨⟨m, π'⟩, hm⟩ := b
    change m = n at rk
    subst rk
    exact ⟨π', uA _ (Multiset.mem_singleton_self _), wA⟩

theorem conjSelfDual_of_weakBaseChange_selfDual (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) {K K' : Fld} [NumberField K] [NumberField K'] [IsTotallyReal K]
    [IsCMField K'] (le : K ≤ K') (hn : 0 < n) {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (u' : π'.Unitary)
    (wb : WBC le {cf π hn} {cf π' hn}) (hd : π.dual = π) : IsUnitaryConjSelfDual π' := by
  have W := (wops K K' le {cf π hn} 0 {cf π' hn} 0).2 wb
  have h1 := W.2.2.2.2.1 1 (IsCMField.complexConj K').toRingEquiv (fun a => by simpa using UnitaryTraceFormula.ConjugateSelfDualLift.conj_fix le a)
  have h2 := W.2.2.1
  rw [AutomorphicTensorProduct.galoisConj_one] at h1
  have ec : AutomorphicTensorProduct.dualI {cf π hn} = {cf π hn} := by simp [AutomorphicTensorProduct.dualI, hd]
  rw [ec] at h2
  have E := smo K' _ _ (BaseChangeAndInduction.TwistActionPoleCount.unitary_isobaricConj₃ _ (unit_singleton_of_unitary hn u')) (by
      simp only [AutomorphicTensorProduct.dualI, Multiset.map_singleton]; exact unit_singleton_of_unitary hn u'.dual)
    ((h1.and h2).mono fun w e => e.1.trans e.2.symm)
  simp only [BaseChangeAndInduction.cjI, AutomorphicTensorProduct.dualI, Multiset.map_singleton] at E
  exact ⟨u', inferInstance, (BaseChangeAndInduction.TwistActionPoleCount.cf_inj₂ _ _).1 (Multiset.singleton_inj.1 E)⟩

theorem form_up (gl : BaseChangeAndInduction.Glob) (p1 : BaseChangeAndInduction.P1) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (rr : TotallyRealFunctoriality.ReRes)
    {F : Fld} [NumberField F] [IsTotallyReal F] (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) {π : Cusp F (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ}
    {R : Rep n (Ol l)} (hn : 0 < n) (sd : π.dual = π) (h : IsAttachedHalfExponent π ι e R) (irr : Irr (Gal Q.k) (gen R)) (ra : π.IsRegularAlgebraic) :
    ∃ π' : Cusp Q.k (Fin n), IsUnitaryConjSelfDual π' ∧ π'.IsRegularAlgebraic ∧ IsAttachedHalfExponent π' ι e R := by
  have u : π.Unitary := AutomorphicRepresentationsGL.sd_unit π sd
  obtain ⟨π₁, u₁, w₁⟩ := step gl p1 bcw Q.C₁ hn u h fun V hV => irr V fun g hg => hV g (Gal_anti Q.C₂.le hg)
  have a₁ := (HalfExponentBaseChange.baseChange_iff_isAttachedHalfExponent hn h π₁ Q.C₁.le).1 ⟨_, hn, w₁⟩
  obtain ⟨π₂, u₂, w₂⟩ := GaloisAscentSplitSquares.step gl p1 wops bcw Q.C₂ hn u₁ a₁ irr
  have a₂ := (HalfExponentBaseChange.baseChange_iff_isAttachedHalfExponent hn a₁ π₂ Q.C₂.le).1 ⟨_, hn, w₂⟩
  obtain ⟨_, _, wb⟩ := (HalfExponentBaseChange.baseChange_iff_isAttachedHalfExponent hn h π₂ Q.le).2 a₂
  obtain ⟨a, ha⟩ := ra
  exact ⟨π₂, conjSelfDual_of_weakBaseChange_selfDual smo wops Q.le hn u₂ wb sd, ⟨_, UnitaryTraceFormula.ConjugateSelfDualLift.wt_lift rr Q.le hn u u₂ wb ha⟩, a₂⟩
end SelfDualBaseChangeSquares
end AutomorphyLifting.Y
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.Y
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.E.GaloisAscentSplitSquares
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem

theorem totallyRealAscent_of_baseChange (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) (p1 : BaseChangeAndInduction.P1) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts)
    (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (b4 : TotallyRealFunctoriality.BiquadraticBaseChangeExists) (hFl : PolarisedDeformation.K.Fl) (rr : TotallyRealFunctoriality.ReRes) : UpT := by
  intro l n _ F _ _ ι π r R one l2 sd ra att L
  have hn : 0 < n := by omega
  obtain ⟨B₁, h₁⟩ := big_up L.rep L.big
  obtain ⟨B₂, h₂⟩ := AutomorphyLifting.X.WeightSpreadDescent.idx_up (l := l) (F := F)
  refine ⟨B₁ ∪ B₂, fun Q hQ => ?_⟩
  have L' := SelfDualBaseChangeSquares.liftingHypotheses_of_totallyReal Q.le L (h₁ Q.k Q.le fun P hP m =>
    DworkFamily.InitialDataFieldChoice.sq_loc Q hQ hP (Finset.mem_union_left _ m))
  have idx := h₂ Q.k Q.le fun P hP m => DworkFamily.InitialDataFieldChoice.sq_loc Q hQ hP (Finset.mem_union_right _ m)
  obtain ⟨π', c', ra', a'⟩ := SelfDualBaseChangeSquares.form_up gl p1 wops smo bcw rr Q hn sd att (irreducible_of_lf L').2 ra
  exact ⟨DworkFamily.InitialDataFieldChoice.sq_fd hFl Q, Q.le, L', idx, π', c', ra', a'⟩

lemma SelfDualBaseChangeSquares.spl_ell (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] : ∃ B : Finset (AutomorphicTensorProduct.Pl F), ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B →
    ∀ (P : Ideal Zb) (hP : P.IsMaximal), (l : Zb) ∈ P → loc F P ≤ Gal Q.k := by
  obtain ⟨B, hB⟩ := DworkFamily.InitialDataFieldChoice.exists_finset_places_over_primes (F := F) {l}
  exact ⟨B, fun Q hQ P hP m => DworkFamily.InitialDataFieldChoice.sq_loc Q hQ hP
    (hB P hP fun o => o l (Finset.mem_singleton_self _) Fact.out m)⟩

theorem anyWeightLiftingTotallyReal_of (hW : AutomorphyLifting.X.LiftW) (hU : UpT) (hD : TotallyRealDescent) : AnyWeightLiftingTotallyReal := by
  intro l n _ F _ _ ι π r R h one nd sd ra att L fi hp'
  have l2 : l ≠ 2 := by
    rintro rfl
    exact nd (dvd_mul_right 2 n)
  obtain ⟨B, hB⟩ := hU l n F ι π r R one l2 sd ra att L
  obtain ⟨B₂, h₂⟩ := SelfDualBaseChangeSquares.spl_ell l F
  refine hD l n F ι R h (B ∪ B₂) one L.rep L.pol fun Q hQ => ?_
  obtain ⟨fd, le, L', -, π', c', ra', a'⟩ := hB Q fun v m => hQ v (Finset.mem_union_left _ m)
  have sp := h₂ Q fun v m => hQ v (Finset.mem_union_right _ m)
  obtain ⟨π₁, x, y, z, w⟩ := hW l n Q.k ι π' r R h one nd fd c' ra' a' L' (DworkFamily.F.QuadraticStepLemmas.finI_of_le le fi) fun P hP m =>
    ⟨DworkFamily.F.QuadraticStepLemmas.pcr_of_local_le_gal (L1 := Q.k) inferInstance (sp P hP m) (hp' P hP m).1,
      DworkFamily.GaloisDataAscent.deRham_of_loc_eq (L1 := Q.k) inferInstance (DworkFamily.GaloisDataAscent.loc_eq le (sp P hP m)) (hp' P hP m).2.1, (hp' P hP m).2.2⟩
  exact ⟨π₁, (irreducible_of_lf L').1, x, y, z, w⟩

theorem monodromyLiftingTotallyReal_of (hM : AutomorphyLifting.X.LiftM) (hU : UpT) (hD : TotallyRealDescent) : MonodromyLiftingTotallyReal := by
  intro n
  obtain ⟨C, hC⟩ := hM n
  refine ⟨max C 2, fun l _ F _ _ ι π r R h lC one ix sd ra att L hp' => ?_⟩
  have lC' : C < l := lt_of_le_of_lt (le_max_left _ _) lC
  have l2 : l ≠ 2 := (lt_of_le_of_lt (le_max_right _ _) lC).ne'
  obtain ⟨B, hB⟩ := hU l n F ι π r R one l2 sd ra att L
  obtain ⟨B₂, h₂⟩ := SelfDualBaseChangeSquares.spl_ell l F
  refine hD l n F ι R h (B ∪ B₂) one L.rep L.pol fun Q hQ => ?_
  obtain ⟨fd, le, L', idx, π', c', ra', a'⟩ := hB Q fun v m => hQ v (Finset.mem_union_left _ m)
  have sp := h₂ Q fun v m => hQ v (Finset.mem_union_right _ m)
  obtain ⟨π₁, x, y, z, w⟩ := hC l Q.k ι π' r R h lC' one fd (idx.symm ▸ ix) c' ra' a' L' fun P hP m =>
    ⟨DworkFamily.F.QuadraticStepLemmas.pcr_of_local_le_gal (L1 := Q.k) inferInstance (sp P hP m) (hp' P hP m).1,
      DworkFamily.GaloisDataAscent.deRham_of_loc_eq (L1 := Q.k) inferInstance (DworkFamily.GaloisDataAscent.loc_eq le (sp P hP m)) (hp' P hP m).2.1, (hp' P hP m).2.2⟩
  exact ⟨π₁, (irreducible_of_lf L').1, x, y, z, w⟩
end AutomorphyLifting.Y
end
end
