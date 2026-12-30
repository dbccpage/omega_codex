import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ExactnessStatement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.BaseChangeCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Globalisation
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnramifiedEulerFactors
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SplitQuadraticField
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ConjugateSelfDualCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LFactorPolynomial
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.IsobaricSums
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalLanglandsCorrespondence (UnitaryHeckeCharacterOver)
open PolarisedDeformation (Fd Spl)
variable {k : Fld} [NumberField k]
def cmInductionPairs (k : Fld) [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) : Set (LocalLanglandsCorrespondence.SupportCharacterPair (PolarisedDeformation.pt k P hP)) :=
  {p | ∃ (c : UnitaryHeckeCharacterOver k) (T : Isob k), IsInducedFromHeckeCharacter c T ∧ p = (LocalLanglandsCorrespondence.sP T P hP, c.R P)}
theorem cmInductionPairs_subset_family (I : In) {P hP} : cmInductionPairs k P hP ⊆ LocalLanglandsCorrespondence.Fam k P hP := by
  rintro _ ⟨c, T, ⟨-, u, W⟩, rfl⟩
  exact LocalLanglandsCorrespondence.gg.fam_mem I (LocalLanglandsCorrespondence.mEul LocalLanglandsCorrespondence.galA) c u W P hP
theorem induced_inv_eq_dual (c : UnitaryHeckeCharacterOver k) (P : Ideal Zb) :
    UnitaryHeckeCharacterOver.R ⟨c.K, c.le, c.χ.pow (-1), LocalLanglandsCorrespondence.mr.unitary_hecke_inv c.u⟩ P = LocalLanglandsCorrespondence.dv (c.R P) := funext fun g => by
  rw [show LocalLanglandsCorrespondence.dv (c.R P) g = c.R P g⁻¹ from rfl, LocalLanglandsCorrespondence.mr.R_eq, LocalLanglandsCorrespondence.mr.R_eq, LocalLanglandsCorrespondence.mr.ind, LocalLanglandsCorrespondence.mr.ind]
  refine finsum_congr fun t => ?_
  unfold LocalLanglandsCorrespondence.mr.fr
  rw [LocalLanglandsCorrespondence.mr.heckeLocalChar_inv_apply LocalLanglandsCorrespondence.galA]
  simp only [mul_inv_rev, inv_inv, mul_assoc]
theorem monomial_dual₂ (I : In) {c : UnitaryHeckeCharacterOver k} {T : Isob k} (m : IsInducedFromHeckeCharacter c T) :
    IsInducedFromHeckeCharacter (⟨c.K, c.le, c.χ.pow (-1), LocalLanglandsCorrespondence.mr.unitary_hecke_inv c.u⟩ : UnitaryHeckeCharacterOver k) (dualI T) := by
  obtain ⟨cm, u, W⟩ := m
  refine ⟨cm, BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual u, ?_⟩
  have := ((I.wops k c.K c.le T T (heckeCharIsobaric c.χ) (heckeCharIsobaric c.χ)).1 W).2.2.1
  have e : dualI (heckeCharIsobaric c.χ) = heckeCharIsobaric (c.χ.pow (-1)) := by
    simp only [heckeCharIsobaric, dualI, Multiset.map_singleton]
    exact congrArg (fun τ => ({cf τ one_pos} : Isob c.K)) (LocalCoefficients.Lift.cusp_dual c.χ)
  rwa [e] at this
theorem monomial_one₂ [IsCMField k] : IsInducedFromHeckeCharacter (⟨k, le_rfl, Hecke.one k, LocalLanglandsCorrespondence.mr.unitary_hecke_one⟩ : UnitaryHeckeCharacterOver k) {BaseChangeAndInduction.SupportCharacterSeparation.o1 k} := by
  refine ⟨inferInstance, fun π m => ?_, ?_⟩
  · rw [Multiset.mem_singleton.1 m]; exact BaseChangeAndInduction.SupportCharacterSeparation.o1_u
  · exact PolarisedDeformation.da.isWeakInduction_refl _
theorem pre_cmInductionPairs [IsCMField k] (I : In) (pre : LocalLanglandsCorrespondence.GlobalFamilyGammaProperty) (P hP) : LocalLanglandsCorrespondence.Pre (psi _) (cmInductionPairs k P hP) := by
  have F := pre k P hP
  refine ⟨F.good, fun p m => F.ok p (cmInductionPairs_subset_family I m), ?_, ?_, fun p m q n => F.gam p (cmInductionPairs_subset_family I m) q (cmInductionPairs_subset_family I n)⟩
  · rintro _ ⟨c, T, m, rfl⟩
    refine ⟨_, _, monomial_dual₂ I m, ?_⟩
    have e1 : LocalLanglandsCorrespondence.sP (dualI T) P hP = (LocalLanglandsCorrespondence.sP T P hP).map mirrorClass := (LocalLanglandsCorrespondence.pg.localSupport_eq_coe_isobaricSupport _ P hP).trans (LocalLanglandsCorrespondence.pg.isobaricSupport_dual I T _)
    exact Prod.ext e1.symm (induced_inv_eq_dual c P).symm
  · refine ⟨_, _, monomial_one₂, ?_⟩
    have e1 : LocalLanglandsCorrespondence.sP {BaseChangeAndInduction.SupportCharacterSeparation.o1 k} P hP = ({BaseChangeAndInduction.ch 1} : Multiset (Cl (PolarisedDeformation.pt k P hP))) := (LocalLanglandsCorrespondence.pg.localSupport_eq_coe_isobaricSupport _ P hP).trans (LocalLanglandsCorrespondence.pg.isobaricSupport_singleton_trivial _)
    refine Prod.ext e1.symm ?_
    refine funext fun g => ?_
    show chQ (PolarisedDeformation.pt k P hP) 1 g = UnitaryHeckeCharacterOver.R ⟨k, le_rfl, Hecke.one k, LocalLanglandsCorrespondence.mr.unitary_hecke_one⟩ P g
    rw [LocalLanglandsCorrespondence.mr.R_eq, LocalLanglandsCorrespondence.mr.ind_self (fun h hh P g => LocalLanglandsCorrespondence.mr.hq_smul_conj _ hh P g), LocalLanglandsCorrespondence.mr.heckeLocalChar_one hP]
theorem exists_pairs_add_induced_eq {K' : Fld} [NumberField K'] [IsCMField K'] {P : Ideal Zb} (hP : P.IsMaximal) (h : k ≤ K')
    (aa : ∀ B : Isob K', Unit B → ∃ A, Unit A ∧ IsWeakAutomorphicInduction h B A) (ξ : Hecke K') (ux : UH ξ)
    (hξ : ∀ w, und h w = (PolarisedDeformation.pt k P hP).v → w ≠ (PolarisedDeformation.pt K' P hP).v → ξ.loc w = 1) :
    ∃ p q, LocalLanglandsCorrespondence.Sp (cmInductionPairs k P hP) p ∧ LocalLanglandsCorrespondence.Sp (cmInductionPairs k P hP) q ∧
      p.2 + induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt K' P hP).W (WeilDeligneTheory.triv (PolarisedDeformation.pt K' P hP).W) =
        q.2 + induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt K' P hP).W (LocalLanglandsCorrespondence.hq ξ P) := by
  have u1 : UH (Hecke.one K') := LocalLanglandsCorrespondence.mr.unitary_hecke_one
  have u2 : UH ((Hecke.one K').mul ξ) := LocalLanglandsCorrespondence.gg.unitaryHecke_mul u1 ux
  obtain ⟨B₁, v₁, w₁⟩ := aa (heckeCharIsobaric (Hecke.one K')) (unit_one.2 ((Hecke.unitary_iff _).2 u1))
  obtain ⟨B₂, v₂, w₂⟩ := aa (heckeCharIsobaric ((Hecke.one K').mul ξ)) (unit_one.2 ((Hecke.unitary_iff _).2 u2))
  let c₁ : UnitaryHeckeCharacterOver k := ⟨K', h, Hecke.one K', u1⟩
  let c₂ : UnitaryHeckeCharacterOver k := ⟨K', h, (Hecke.one K').mul ξ, u2⟩
  have e : c₂.R P + induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt K' P hP).W (LocalLanglandsCorrespondence.hq (Hecke.one K') P) =
      c₁.R P + induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt K' P hP).W (LocalLanglandsCorrespondence.hq (Hecke.one K') P * LocalLanglandsCorrespondence.hq ξ P) :=
    (LocalLanglandsCorrespondence.mLoc LocalLanglandsCorrespondence.galA k c₁ P hP).2 ξ u2 hξ
  have t : LocalLanglandsCorrespondence.hq (Hecke.one K') P = WeilDeligneTheory.triv (PolarisedDeformation.pt K' P hP).W :=
    (LocalLanglandsCorrespondence.mr.heckeLocalChar_one hP).trans (LocalLanglandsCorrespondence.galA _ 0 0 0 0 ).2.2.2.2.2.1
  have t2 : WeilDeligneTheory.triv (PolarisedDeformation.pt K' P hP).W * LocalLanglandsCorrespondence.hq ξ P = LocalLanglandsCorrespondence.hq ξ P := funext fun g => by
    by_cases hg : g ∈ (PolarisedDeformation.pt K' P hP).W
    · simp [WeilDeligneTheory.triv, subgroupExtendByZero_of_mem₂ _ hg]
    · rw [LocalLanglandsCorrespondence.gg.hq_eq_chQ ξ hP]; simp [LocalLanglandsCorrespondence.gg.chQ_eq_zero_of_notMem _ hg]
  rw [t, t2] at e
  exact ⟨_, _, .base _ ⟨c₂, B₂, ⟨inferInstance, v₂, w₂⟩, rfl⟩, .base _ ⟨c₁, B₁, ⟨inferInstance, v₁, w₁⟩, rfl⟩, e⟩
theorem gen_cmInductionPairs [IsCMField k] (aa : AIa) (b : Base k) (P hP) (sk : Spl k P) : LocalLanglandsCorrespondence.Gen (cmInductionPairs k P hP) := by
  intro y θ₀ n le ic npos hn
  have fk : Fd k := PolarisedDeformation.flMain.2.2.2.2.2.2.1 k b
  obtain ⟨k₁, L₁, L, K', P₁, pk, far, hD⟩ := LocalLanglandsCorrespondence.fldG_holds k P hP y fk sk le
  obtain ⟨fk₁, hk₁⟩ := PolarisedDeformation.ke.fieldTower_isUnramifiedCMField_and_le pk.t1 pk.fd
  have : NumberField K' := PolarisedDeformation.da.nf pk.fd'
  have : NumberField k₁ := PolarisedDeformation.da.nf fk₁
  obtain ⟨cK, -⟩ := PolarisedDeformation.fd_cm K' pk.fd'
  obtain ⟨ck₁, -⟩ := PolarisedDeformation.fd_cm k₁ fk₁
  have h : k ≤ K' := hk₁.trans pk.le
  obtain ⟨eW, eI⟩ := LocalLanglandsCorrespondence.ga.congr (y := y) (y' := PolarisedDeformation.pt K' P hP) le.2.symm hD.symm
  obtain ⟨χ₀, c₀, rfl⟩ := (LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K' P hP) 1 1 θ₀ 0).2.2.2.2.2.2.1 ((eI 1 θ₀).1 ic)
  have f₀ : IsOfFinOrder χ₀ := LocalLanglandsCorrespondence.gg.fin_of_pow npos fun g hg => hn g (eW ▸ hg)
  have tok := LocalLanglandsCorrespondence.gg.conj_place_not_mem_placeSet hP pk.max far h pk.le sk pk.spl
  have cξ : ∀ w ∈ LocalLanglandsCorrespondence.gg.TT h (LocalLanglandsCorrespondence.gg.vp k P hP) (LocalLanglandsCorrespondence.gg.vp K' P₁ pk.max), cv w ∉ LocalLanglandsCorrespondence.gg.TT h (LocalLanglandsCorrespondence.gg.vp k P hP) (LocalLanglandsCorrespondence.gg.vp K' P₁ pk.max) ∧
      Continuous (LocalLanglandsCorrespondence.gg.ch1 (LocalLanglandsCorrespondence.gg.vp K' P hP) χ₀ w) ∧ IsOfFinOrder (LocalLanglandsCorrespondence.gg.ch1 (LocalLanglandsCorrespondence.gg.vp K' P hP) χ₀ w) :=
    fun w hw => ⟨tok w hw, LocalLanglandsCorrespondence.gg.continuous_and_isOfFinOrder_ch1 c₀ f₀ w⟩
  obtain ⟨ξ, fξ, -, -, lξ, -⟩ := (LocalLanglandsCorrespondence.chars LocalLanglandsCorrespondence.chevalleyDegreeOnePlaces_holds K' _ _ cξ).2
  have e₀ : und h (LocalLanglandsCorrespondence.gg.vp K' P hP) = LocalLanglandsCorrespondence.gg.vp k P hP := PolarisedDeformation.ke.under_place_point_of_le k K' P hP h
  have m₀ : LocalLanglandsCorrespondence.gg.vp K' P hP ∈ LocalLanglandsCorrespondence.gg.TT h (LocalLanglandsCorrespondence.gg.vp k P hP) (LocalLanglandsCorrespondence.gg.vp K' P₁ pk.max) := LocalLanglandsCorrespondence.gg.mem_TT.2 (Or.inl e₀)
  obtain ⟨p, q, hp, hq', e⟩ := exists_pairs_add_induced_eq hP h (aa k b K' h) ξ (AutomorphicTensorProduct.Ar.unitary_hecke_of_finite_order fξ) fun w a b' =>
    (lξ w (LocalLanglandsCorrespondence.gg.mem_TT.2 (Or.inl a))).trans (LocalLanglandsCorrespondence.gg.ch1_ne _ b')
  have hqξ : LocalLanglandsCorrespondence.hq ξ P = chQ (PolarisedDeformation.pt K' P hP) χ₀ := by
    rw [LocalLanglandsCorrespondence.gg.hq_eq_chQ ξ hP]
    exact congrArg _ ((lξ _ m₀).trans (LocalLanglandsCorrespondence.gg.ch1_self _ _))
  refine ⟨p, q, hp, hq', ?_⟩
  rw [hqξ] at e
  rw [eW]
  exact e
theorem cmInductionFamily_real [IsCMField k] (H : LocalLanglandsInputs₂) (b : Base k) {P : Ideal Zb} (hP : P.IsMaximal) (sp : Split (k := k) (PolarisedDeformation.pt k P hP).v) {T : Isob k}
    {F : Multiset (UnitaryHeckeCharacterOver k)} (R : LocalLanglandsCorrespondence.Real T (LocalLanglandsCorrespondence.RR F)) : LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt k P hP) T = LocalLanglandsCorrespondence.RR F P := by
  have s := (PolarisedDeformation.ke.spl_iff k P hP).2 sp
  have a : LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt k P hP) T = LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (LocalLanglandsCorrespondence.sP T P hP) :=
    LocalLanglandsCorrespondence.rect.isobaricChar_eq_sum_isobaricSupport H.Z H.I.glob (LocalLanglandsCorrespondence.recS LocalLanglandsCorrespondence.galA) (PolarisedDeformation.pt k P hP) T
  have r : LocalLanglandsCorrespondence.RR F P = LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (LocalLanglandsCorrespondence.sP T P hP) :=
    (H.ri H.Z _ _ _ (H.pre k P hP) (H.spn k P hP (PolarisedDeformation.flMain.2.2.2.2.2.2.1 k b) s) (H.tot k P hP b s) _ (LocalLanglandsCorrespondence.Sp.base _ ⟨T, F, R, rfl⟩)).2
  exact a.trans r.symm
theorem cmInductions_span (H : LocalLanglandsInputs₂) (_ : F0) : MonomialSeparatesWeilCharacters := fun aa k _ _ b v sp => by
  have sp' : Split (k := k) (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max).v := by rwa [LocalLanglandsCorrespondence.CharacterInduction.pt_v]
  have s := (PolarisedDeformation.ke.spl_iff k _ _).2 sp'
  have t : LocalLanglandsCorrespondence.CharacterInduction.SeparatesCharacters (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max) {τ | ∃ (c : UnitaryHeckeCharacterOver k) (T : Isob k), IsInducedFromHeckeCharacter c T ∧ τ = LocalLanglandsCorrespondence.CharacterInduction.wV T v} :=
    fun n n' θ θ' i i' e => by
      have pr := pre_cmInductionPairs H.I H.pre (k := k) (ptV k v).P (ptV k v).max
      refine LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.eq_of_pair LocalLanglandsCorrespondence.galA pr
        (LocalLanglandsCorrespondence.spanL LocalLanglandsCorrespondence.galA (LocalLanglandsCorrespondence.iso LocalLanglandsCorrespondence.galA (LocalLanglandsCorrespondence.galB LocalLanglandsCorrespondence.galA)) _ _ _ pr (gen_cmInductionPairs aa b _ _ s)) i i' ?_
      rintro _ ⟨c, T, m, rfl⟩
      have e1 : LocalLanglandsCorrespondence.RR ({c} : Multiset (UnitaryHeckeCharacterOver k)) = c.R := by funext P; simp [LocalLanglandsCorrespondence.RR]
      have R : LocalLanglandsCorrespondence.Real T (LocalLanglandsCorrespondence.RR ({c} : Multiset (UnitaryHeckeCharacterOver k))) := e1 ▸ LocalLanglandsCorrespondence.pg.real_of_weakAutInduction H.I (LocalLanglandsCorrespondence.mEul LocalLanglandsCorrespondence.galA) c m.2.1 m.2.2
      have e2 := cmInductionFamily_real H b _ sp' R
      rw [e1] at e2
      exact e _ ⟨c, T, m, e2.symm.trans (LocalLanglandsCorrespondence.CharacterInduction.wI_pt_eq_wV T v)⟩
  exact LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.pt_eq (ptV k v) ▸ t
end CMBaseChange
