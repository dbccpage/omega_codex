import Gln.Functoriality.AdmissibleClasses.SolubleCase.Part06
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.InducedCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.ExactTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.ExactCyclicLifts
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.ExactLifts
namespace AdmissibleClasses.P.SO.N
export _root_.SolubleTowers.N (wS IsExactBaseChange₂ IsExactInduction TPx)
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SO.N
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
section defs
variable {F K : Fld} [NumberField F] [NumberField K]
end defs
def AdmissibleRealizationComparison : Prop := ∀ (F : Fld) [NumberField F] (A : Isob F) (R R' : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver F)), Adm F →
  LocalLanglandsCorrespondence.Real A (fun P => LocalLanglandsCorrespondence.RR R P - LocalLanglandsCorrespondence.RR R' P) → ∀ P, P.IsMaximal → wS A P + LocalLanglandsCorrespondence.RR R' P = LocalLanglandsCorrespondence.RR R P
def WeakImpliesExactCyclicLift : Prop := Cyc fun k k' _ _ _ _ _ _ C => Adm k → ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  (WBC C.le A A' → IsExactBaseChange₂ k' A A') ∧ (IsWeakAutomorphicInduction C.le A' A → IsExactInduction k A' A)
def ExactTensorProductAdmissible : Prop := ∀ (F : Fld) [NumberField F], Adm F → TPx F
end SO.N
end
end
end AdmissibleClasses.P

namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SO.N
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
def LocalFamiliesSpanOverAdmissible : Prop := ∀ (F : Fld) [NumberField F] P hP, Adm F → LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam F P hP)
end SO.N
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.N
export _root_.SolubleTowers.N (wS)
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SO.N
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
def T3n : Prop := ∀ (F : Fld) [NumberField F] (X Z B : Isob F), Adm F → AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B → wS B = wS X * wS Z
end SO.N
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (ArtinReciprocityForCharacters HasFiniteLevel₅ Sol)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.InducedRealizationSpan
export _root_.SolubleTowers.InducedMonomialMatrices (ind_mat cg normal_conj extendChar_of_mem sol_of term)
end AdmissibleClasses.P.SO.InducedRealizationSpan
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.InducedRealizationSpan
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
section
variable {F K : Fld} [NumberField F] [NumberField K]
theorem ind_real (hAr : ArtinReciprocityForCharacters) (hC : SolubleArtinOverTower) {M : Fld} (le : F ≤ K) (hM : K ≤ M) (ss : SolStep F M) (tc : Adm F) (η : Hecke K) (u : UH η)
    (fo : IsOfFinOrder η.χ) : ∃ A : Isob F, LocalLanglandsCorrespondence.Real A (LocalLanglandsCorrespondence.RR ({⟨K, le, η, u⟩} : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver F))) := by
  obtain ⟨χ, fl, ar⟩ := (hAr K).2.1 η fo
  have := finiteIndex_gal_of_finiteDimensional K
  have : ((Gal K).subgroupOf (Gal F)).FiniteIndex := inferInstance
  have : Finite (Gal F ⧸ (Gal K).subgroupOf (Gal F)) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨n, ρ, tr, cm, tv⟩ := ind_mat ((Gal K).subgroupOf (Gal F)) (cg χ)
  obtain ⟨-, fM, nM, sM⟩ := ss
  obtain ⟨N₀, f₀, h₀⟩ := fl
  have := f₀
  have := fM
  let E : Fld := N₀ ⊔ M
  let N : Fld := IntermediateField.normalClosure ℚ E Qb
  have lN : E ≤ N := IntermediateField.le_normalClosure _
  have nN : Normal ℚ N := normalClosure.normal ℚ _ Qb
  have fN : FiniteDimensional ℚ N := inferInstance
  have flρ : HasFiniteLevel₅ ρ := ⟨N, fN, fun g hg => tv g fun x => by
    have h1 : (((x⁻¹ * g * x : Gal F)) : G) ∈ Gal N := by
      simpa using normal_conj nN (x⁻¹ : Gal F) hg
    have h2 : ((x⁻¹ * g * x : Gal F) : G) ∈ Gal K := Gal_anti (hM.trans (le_sup_right.trans lN)) h1
    rw [extendChar_of_mem _ _ (show _ ∈ (Gal K).subgroupOf (Gal F) from h2)]
    show ((χ ⟨_, h2⟩ : ℂˣ) : ℂ) = 1
    rw [h₀ _ (Gal_anti (le_sup_left.trans lN) h1)]; rfl⟩
  have sρ : Sol ρ := sol_of ρ ((Gal M).subgroupOf (Gal F)) sM fun a ha b hb => cm a b
    (fun x => Gal_anti hM (nM.conj_mem' a ha x)) (fun x => Gal_anti hM (nM.conj_mem' b hb x))
  obtain ⟨A, uA, B, hB⟩ := hC F n ρ tc flρ sρ
  refine ⟨A, uA, B, fun P hP o g hg => ?_⟩
  have gF : g ∈ Gal F := AutomorphyLiftingStatement.loc_le ((weil.le (PolarisedDeformation.pt F P hP)).2 hg)
  rw [← hB P hP o g hg, WeilDeligneTheory.ch, subgroupExtendByZero₃, dif_pos gF, tr]
  simp only [LocalLanglandsCorrespondence.RR, Multiset.map_singleton, Multiset.sum_singleton]
  exact finsum_congr fun t => term hAr le ⟨N₀, f₀, h₀⟩ ar hP hg t.out
end
end SO.InducedRealizationSpan
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.InducedRealizationSpan
end AdmissibleClasses.P.SO.InducedRealizationSpan
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (ArtinReciprocityForCharacters FiniteOrderCharactersWithComponents)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.N
export _root_.SolubleTowers.N (LocalExtensionGlobalisation)
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.N
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.LocalLanglandsCorrespondence (Sp sP RR hq)
open _root_.LocalLanglandsCorrespondence.gg
open _root_.SolubleTowers.InducedMonomialMatrices hiding spanT0 gen_K ind_real
open _root_.AdmissibleClasses.P.SO.InducedRealizationSpan
theorem _root_.AdmissibleClasses.P.SO.InducedRealizationSpan.gen_K (hAr : ArtinReciprocityForCharacters) (hC : SolubleArtinOverTower) {F K M : Fld} [NumberField F] [NumberField K] (hK : F ≤ K) (hM : K ≤ M) (ss : SolStep F M)
    (tc : Adm F) {P : Ideal Zb} (hP : P.IsMaximal) (χ₀ : Chr (PolarisedDeformation.pt K P hP)) (c₀ : Continuous χ₀) (ξ : Hecke K) (uξ : UH ξ) (fξ : IsOfFinOrder ξ.χ)
    (hξ : ∀ w, und hK w = (PolarisedDeformation.pt F P hP).v → w ≠ (PolarisedDeformation.pt K P hP).v → ξ.loc w = 1) (hqξ : hq ξ P = chQ (PolarisedDeformation.pt K P hP) χ₀) :
    ∃ p q, Sp (LocalLanglandsCorrespondence.Fam F P hP) p ∧ Sp (LocalLanglandsCorrespondence.Fam F P hP) q ∧ p.2 + induceCharacter (PolarisedDeformation.pt F P hP).W (PolarisedDeformation.pt K P hP).W (WeilDeligneTheory.triv (PolarisedDeformation.pt K P hP).W) =
      q.2 + induceCharacter (PolarisedDeformation.pt F P hP).W (PolarisedDeformation.pt K P hP).W (chQ (PolarisedDeformation.pt K P hP) χ₀) := by
  have uo : UH (Hecke.one K) := LocalLanglandsCorrespondence.mr.unitary_hecke_one
  have u₂ : UH ((Hecke.one K).mul ξ) := LocalLanglandsCorrespondence.mr.unitary_hecke_mul uo uξ
  obtain ⟨A₁, R₁⟩ := InducedRealizationSpan.ind_real hAr hC hK hM ss tc (Hecke.one K) uo IsOfFinOrder.one
  obtain ⟨A₂, R₂⟩ := InducedRealizationSpan.ind_real hAr hC hK hM ss tc ((Hecke.one K).mul ξ) u₂ (by
    have : ((Hecke.one K).mul ξ).χ = ξ.χ := MonoidHom.ext fun a => one_mul (ξ.χ a)
    rw [this]; exact fξ)
  have e : LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver.R ⟨K, hK, (Hecke.one K).mul ξ, u₂⟩ P + induceCharacter (PolarisedDeformation.pt F P hP).W (PolarisedDeformation.pt K P hP).W (hq (Hecke.one K) P) =
      LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver.R ⟨K, hK, Hecke.one K, uo⟩ P + induceCharacter (PolarisedDeformation.pt F P hP).W (PolarisedDeformation.pt K P hP).W (hq (Hecke.one K) P * hq ξ P) :=
    (LocalLanglandsCorrespondence.M.ml F ⟨K, hK, Hecke.one K, uo⟩ P hP).2 ξ u₂ hξ
  have t₁ : hq (Hecke.one K) P = WeilDeligneTheory.triv (PolarisedDeformation.pt K P hP).W := by
    rw [LocalLanglandsCorrespondence.mr.heckeLocalChar_one hP]; exact (LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) 0 0 0 0).2.2.2.2.2.1
  have t₂ : hq (Hecke.one K) P * hq ξ P = chQ (PolarisedDeformation.pt K P hP) χ₀ := by
    rw [LocalLanglandsCorrespondence.mr.heckeLocalChar_one hP, hqξ, ← ((LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) 0 0 0 0).2.2.2.2.1 1 χ₀ continuous_const).2.1]
    exact congrArg _ (MonoidHom.ext fun b => one_mul _)
  rw [t₂, t₁, SolubleTowers.InducedMonomialMatrices.character_local_eq_singleton ⟨K, hK, (Hecke.one K).mul ξ, u₂⟩, SolubleTowers.InducedMonomialMatrices.character_local_eq_singleton ⟨K, hK, Hecke.one K, uo⟩] at e
  exact fin2 R₂ R₁ hP e
theorem _root_.AdmissibleClasses.P.SO.InducedRealizationSpan.spanT0 (I : AutomorphicTensorProduct.In) (hAr : ArtinReciprocityForCharacters) (hC : SolubleArtinOverTower) (hX : FiniteOrderCharactersWithComponents) (gl : LocalExtensionGlobalisation) : LocalFamiliesSpanOverAdmissible := by
  intro F _ P hP tc
  refine LocalLanglandsCorrespondence.spanL LocalLanglandsCorrespondence.galA LocalLanglandsCorrespondence.M.is _ _ _ (LocalLanglandsCorrespondence.M.pg I F P hP) ?_
  intro y θ₀ n le ic npos hn
  obtain ⟨K, M, hK, hM, ss, hD⟩ := gl F P hP y le
  have fM : FiniteDimensional ℚ M := ss.2.1
  have fK : FiniteDimensional ℚ K :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hM).toLinearMap (IntermediateField.inclusion hM).injective
  have : NumberField K := { to_finiteDimensional := fK }
  obtain ⟨eW, eI⟩ := LocalLanglandsCorrespondence.ga.congr (y := y) (y' := PolarisedDeformation.pt K P hP) le.2.symm hD.symm
  obtain ⟨χ₀, c₀, rfl⟩ := (LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) 1 1 θ₀ 0).2.2.2.2.2.2.1 ((eI 1 θ₀).1 ic)
  have f₀ : IsOfFinOrder χ₀ := fin_of_pow npos fun g hg => hn g (eW ▸ hg)
  obtain ⟨ξ, fξ, uξ, lξ⟩ := hX K (BaseChangeAndInduction.ov hK (PolarisedDeformation.pt F P hP).v) (ch1 (vp K P hP) χ₀) fun w _ => continuous_and_isOfFinOrder_ch1 c₀ f₀ w
  have e₀ : und hK (vp K P hP) = (PolarisedDeformation.pt F P hP).v := PolarisedDeformation.ke.under_place_point_of_le F K P hP hK
  have hξ : ∀ w, und hK w = (PolarisedDeformation.pt F P hP).v → w ≠ (PolarisedDeformation.pt K P hP).v → ξ.loc w = 1 := fun w a b =>
    (lξ w (AutomorphicTensorProduct.mem_placesOver₅.2 a)).trans (ch1_ne _ b)
  have hqξ : hq ξ P = chQ (PolarisedDeformation.pt K P hP) χ₀ := by
    rw [hq_eq_chQ ξ hP]
    exact congrArg _ ((lξ _ (AutomorphicTensorProduct.mem_placesOver₅.2 e₀)).trans (ch1_self _ _))
  rw [eW]
  exact InducedRealizationSpan.gen_K hAr hC hK hM ss tc hP χ₀ c₀ ξ uξ fξ.1 hξ hqξ
end SO.N
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.N
export _root_.SolubleTowers.N (SpanningFamilyReciprocity wS cS)
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.N
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open _root_.LocalLanglandsCorrespondence
open _root_.LocalLanglandsCorrespondence.virtualInductionSum_of_inputs
open _root_.LocalLanglandsCorrespondence.pg
theorem _root_.AdmissibleClasses.P.SO.InducedRealizationSpan.xV0 (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (sT : LocalFamiliesSpanOverAdmissible) (rS : SpanningFamilyReciprocity) : AdmissibleRealizationComparison := by
  intro k _ S F F' tc R P hP
  have A := galA
  have B := M.gb
  have h1 := M.ml
  have h2 := M.mg
  have h3 := M.me
  have h4 := M.mm
  have RS : RecS := recS A
  obtain ⟨s, hs⟩ := Z (PolarisedDeformation.pt k P hP)
  have gp : GoodPsi (PolarisedDeformation.pt k P hP) (psi _) := WeilDeligneTheory.F.psi_good _
  have pre := M.pg I k P hP
  have spn := sT k P hP tc
  have wS' : wI (PolarisedDeformation.pt k P hP) S = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP S P hP) := rect.isobaricChar_eq_sum_isobaricSupport Z I.glob RS (PolarisedDeformation.pt k P hP) S
  have iw : IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) S) := recs.isWeilChar_paramChar _
  have e₀ : wS S P = wI (PolarisedDeformation.pt k P hP) S := dif_pos hP
  rw [e₀]
  refine eq_of_pair A pre spn (isWeilChar_add_dim_add A iw (ic_dg_RR A h1 F' P hP)) (ic_dg_RR A h1 F P hP) ?_
  rintro _ ⟨Sg, Fg, Rg, rfl⟩ μ kμ
  obtain ⟨F₁, e₁⟩ := ex_mul h4 F' Fg
  obtain ⟨F₂, e₂⟩ := ex_mul h4 F Fg
  obtain ⟨a, b, a0, b0, e⟩ := deligneGamma_inducedCharSum_mul_proportional (P := P) (hP := hP) I A B h1 h2 h3 R.1 Rg.1 R Rg e₁ e₂
  have rg : RR Fg P = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP Sg P hP) := (rS _ _ _ pre spn _ (Sp.base _ ⟨Sg, Fg, Rg, rfl⟩)).2
  have cS := cus_sP_holds S P hP
  have cg := cus_sP_holds Sg P hP
  have gm : ∀ z, multisetGammaFactor ((sP S P hP).map (tw μ)) (sP Sg P hP) (psi _) z =
      gD (PolarisedDeformation.pt k P hP) (psi _) (wI (PolarisedDeformation.pt k P hP) S * RR Fg P * chQ _ μ) z := fun z => by
    rw [continuous_galois_character_reciprocity.gmM A B Z hs gp (cS.tw kμ) cg, continuous_galois_character_reciprocity.W_tw Z hs cS kμ, ← wS', ← rg]
    congr 1
    ring
  have ig := ic_dg_RR A h1 Fg P hP
  have i0 := isCharacter_chQ A kμ
  have i1 := isWeilChar_mul_dim_mul A (isWeilChar_mul_dim_mul A iw ig) i0
  have i2 := isWeilChar_mul_dim_mul A (isWeilChar_mul_dim_mul A (ic_dg_RR A h1 F' P hP) ig) i0
  refine virtualInductionSum_of_inputs.trivialMult_eq_of_deligneGamma_proportional A B gp (isWeilChar_mul_dim_mul A (isWeilChar_mul_dim_mul A (isWeilChar_add_dim_add A iw (ic_dg_RR A h1 F' P hP)) ig) i0)
    (isWeilChar_mul_dim_mul A (isWeilChar_mul_dim_mul A (ic_dg_RR A h1 F P hP) ig) i0) a0 b0 ((MeromorphicEq.of_eq fun z => ?_).trans (e μ kμ))
  rw [gm, add_mul, add_mul, iso.deligneGamma_add B gp i1 i2]
  rfl
end SO.N
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (ArtinReciprocityForCharacters FiniteOrderCharactersWithComponents)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.N
export _root_.SolubleTowers.N (LocalExtensionGlobalisation SpanningFamilyReciprocity)
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
namespace SO.N
theorem localFamiliesSpan_of_solubleArtinOverTower (I : AutomorphicTensorProduct.In) (hAr : ArtinReciprocityForCharacters) (hC : SolubleArtinOverTower) (hX : FiniteOrderCharactersWithComponents) (gl : LocalExtensionGlobalisation) : LocalFamiliesSpanOverAdmissible := InducedRealizationSpan.spanT0 I hAr hC hX gl
theorem xV (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (sT : LocalFamiliesSpanOverAdmissible) (rS : SpanningFamilyReciprocity) : AdmissibleRealizationComparison := InducedRealizationSpan.xV0 I Z sT rS
end SO.N
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.N
export _root_.SolubleTowers.N (SpanningFamilyReciprocity IsExactBaseChange₂ CharacterSystemRestriction)
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P.SO.N.TensorLocalParameters
export _root_.SolubleTowers.N.ExactTensorProducts (rf rt weilSystem_eq_localChar_of_isMaximal weilSystem_eq_zero_of_not_isMaximal)
end AdmissibleClasses.P.SO.N.TensorLocalParameters
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.N
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
namespace TensorLocalParameters
open _root_.LocalLanglandsCorrespondence
open _root_.LocalLanglandsCorrespondence.t3s
variable {k K : Fld} [NumberField k] [NumberField K]
section main
variable (I : AutomorphicTensorProduct.In) (h : SupercuspidalCorrespondenceExists) (hS : LocalFamiliesSpanOverAdmissible) (hR : SpanningFamilyReciprocity)
include I h hS hR
theorem gen (b : Adm k) {P : Ideal Zb} (hP : P.IsMaximal) {X : Isob k} {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real X (RR F)) :
    wI (PolarisedDeformation.pt k P hP) X = RR F P := by
  have m : ((sP X P hP, RR F P) : SupportCharacterPair (PolarisedDeformation.pt k P hP)) ∈ Fam k P hP := ⟨X, F, R, rfl⟩
  have r := hR (PolarisedDeformation.pt k P hP) (psi _) (Fam k P hP) (M.pg I k P hP) (hS k P hP b) _ (Sp.base _ m)
  exact (isobaricChar_eq_sum_bind_support h (PolarisedDeformation.pt k P hP) X).trans r.2.symm
theorem localTrace_weakTensor_eq_mul (t : TPu) (b : Adm k) {P : Ideal Zb} (hP : P.IsMaximal) {Z Ag C : Isob k} {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real Ag (RR F))
    (W : IsWeakTensorProduct₂ Ag Z C) : wI (PolarisedDeformation.pt k P hP) C = RR F P * wI (PolarisedDeformation.pt k P hP) Z := by
  have ic : ∀ Y : Isob k, IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) Y) := fun Y => recs.isWeilChar_paramChar _
  refine eq_of_span galA (M.pg I k P hP) (hS k P hP b) (ic C)
    ((gen I h hS hR b hP R) ▸ iso.isWeilChar_mul_of_properties galA (ic Ag) (ic Z)) fun p hp μ kμ => ?_
  obtain ⟨A', F', R', rfl⟩ := hp
  obtain ⟨D, uD, WD⟩ := t k (Or.inl b) Ag A' R.1 R'.1 (sat_norm I R)
  obtain ⟨F'', eF⟩ := pg.ex_mul M.mm F F'
  have RD := real_of_wTen R R' uD WD eF
  have gD' := gen I h hS hR b hP RD
  have gA := gen I h hS hR b hP R'
  have e : ∀ᶠ v in cofinite, tens (satI C v) (satI A' v) = tens (satI Z v) (satI D v) := by
    filter_upwards [W, WD] with v a c
    rw [a, c, ← tens_assoc]
    congr 1
    simp only [tens, ← Multiset.bind_singleton]
    rw [Multiset.bind_bind]
    simp only [mul_comm]
  have key := gam_m1 galA M.gb h rf (finitePlaceGammaComparison_of_inputs I) e P hP μ kμ
  rw [gD', eF P hP, gA] at key
  convert key using 2 <;> ring
theorem local_parameter_mul_of_admissible_weak_tensor (t : TPu) (b : Adm k) {P : Ideal Zb} (hP : P.IsMaximal) {X Z Bf : Isob k} (uZ : AutomorphicTensorProduct.Unit Z) (W : IsWeakTensorProduct₂ X Z Bf) :
    wI (PolarisedDeformation.pt k P hP) Bf = wI (PolarisedDeformation.pt k P hP) X * wI (PolarisedDeformation.pt k P hP) Z := by
  have ic : ∀ Y : Isob k, IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) Y) := fun Y => recs.isWeilChar_paramChar _
  refine eq_of_span galA (M.pg I k P hP) (hS k P hP b) (ic Bf) (iso.isWeilChar_mul_of_properties galA (ic X) (ic Z))
    fun p hp μ kμ => ?_
  obtain ⟨A', F', R', rfl⟩ := hp
  obtain ⟨C, -, WC⟩ := t k (Or.inl b) A' Z R'.1 uZ (sat_norm I R')
  have gC := localTrace_weakTensor_eq_mul I h hS hR t b hP R' WC
  have gA := gen I h hS hR b hP R'
  have e : ∀ᶠ v in cofinite, tens (satI Bf v) (satI A' v) = tens (satI X v) (satI C v) := by
    filter_upwards [W, WC] with v a c
    rw [a, c, tens_assoc]
    congr 1
    simp only [tens, ← Multiset.bind_singleton]
    rw [Multiset.bind_bind]
    simp only [mul_comm]
  have key := gam_m1 galA M.gb h rf (finitePlaceGammaComparison_of_inputs I) e P hP μ kμ
  rw [gC, gA] at key
  convert key using 2 <;> ring
open _root_.LocalLanglandsCorrespondence.CharacterInduction
theorem testElement (b : Adm k) (v : AutomorphicTensorProduct.Pl k) :
    SeparatesCharacters (ptV k v) {τ | ∃ (T : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real T (RR F) ∧ τ = wV T v} := by
  have t : SeparatesCharacters (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max) {τ | ∃ (T : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real T (RR F) ∧ τ = wV T v} :=
    fun n n' θ θ' i i' e => by
    refine virtualInductionSum_of_inputs.eq_of_pair galA (M.pg I k _ _) (hS k _ _ b) i i' ?_
    rintro _ ⟨T, F, R, rfl⟩
    exact e _ ⟨T, F, R, (gen I h hS hR b _ R).symm.trans (wI_pt_eq_wV T v)⟩
  exact ParameterRestrictionInduction₂.pt_eq (ptV k v) ▸ t
theorem local_automorphic_induction_of_weak (b : Adm k) (b' : Adm K) (l : k ≤ K) (bc : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC l A A') (v : AutomorphicTensorProduct.Pl k)
    {A' : Isob K} {A : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uA : AutomorphicTensorProduct.Unit A) (W : IsWeakAutomorphicInduction l A' A) : AIv l A' A v := by
  refine localInduction_of_baseChange_restriction ⟨h, I, galA, M.gb⟩ (testElement I h hS hR b v) ?_ uA' uA W
  rintro _ ⟨T, F, R, rfl⟩
  obtain ⟨T', u', b₁⟩ := bc T R.1
  obtain ⟨F', e⟩ := tg.res_F M.mr l F
  refine ⟨T, T', R.1, u', b₁, rfl, fun w m => (baseChangeAtPlace_iff h rt m (ptV K w).max (pt_v w) T T').1 ?_⟩
  rw [BaseChangeAtPlace, gen I h hS hR b' _ (realises_restrict_of_weakBaseChange l b₁ u' R e), gen I h hS hR b _ R, e]
theorem xbc (b : Adm k) (b' : Adm K) (l : k ≤ K) (bc : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC l A A')
    (ai : ∀ B : Isob K, AutomorphicTensorProduct.Unit B → ∃ C, AutomorphicTensorProduct.Unit C ∧ IsWeakAutomorphicInduction l B C) {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A')
    (W : WBC l A A') : IsExactBaseChange₂ K A A' := by
  refine ⟨uA', funext fun P => ?_⟩
  by_cases hP : P.IsMaximal
  · have m : (PolarisedDeformation.pt K P hP).v ∈ ov l (PolarisedDeformation.pt k P hP).v := AutomorphicTensorProduct.mem_placesOver₅.2 (PolarisedDeformation.ke.under_place_point_of_le k K P hP l)
    have q := (baseChangeAtPlace_iff h rt m hP rfl A A').2 (localBaseChange_of_induction ⟨h, I, galA, M.gb⟩ m (testElement I h hS hR b' _)
      (by rintro _ ⟨T, F, R, rfl⟩; exact ⟨T, R.1, rfl⟩) (fun B uB => by
        obtain ⟨C, uC, wC⟩ := ai B uB
        exact ⟨C, uC, wC, local_automorphic_induction_of_weak I h hS hR b b' l bc _ uB uC wC⟩) uA uA' W)
    rw [CharacterSystemRestriction, weilSystem_eq_localChar_of_isMaximal A hP, weilSystem_eq_localChar_of_isMaximal A' hP]
    exact q
  · rw [CharacterSystemRestriction, weilSystem_eq_zero_of_not_isMaximal A hP, weilSystem_eq_zero_of_not_isMaximal A' hP, tg.restrictChar_zero]
end main
end TensorLocalParameters
theorem exact_tensor_product_admissible_holds (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (hS : LocalFamiliesSpanOverAdmissible) (hR : SpanningFamilyReciprocity) (t : TPu) : ExactTensorProductAdmissible := by
  intro F _ b X Y uX uY tX
  obtain ⟨B, uB, W⟩ := t F (Or.inl b) X Y uX uY tX
  refine ⟨B, uB, funext fun P => ?_⟩
  by_cases hP : P.IsMaximal
  · rw [Pi.mul_apply, TensorLocalParameters.weilSystem_eq_localChar_of_isMaximal B hP, TensorLocalParameters.weilSystem_eq_localChar_of_isMaximal X hP, TensorLocalParameters.weilSystem_eq_localChar_of_isMaximal Y hP]
    exact TensorLocalParameters.local_parameter_mul_of_admissible_weak_tensor I Z hS hR t b hP uY W
  · rw [Pi.mul_apply, TensorLocalParameters.weilSystem_eq_zero_of_not_isMaximal B hP, TensorLocalParameters.weilSystem_eq_zero_of_not_isMaximal X hP, zero_mul]
end SO.N
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.N
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P.SO.N
export _root_.SolubleTowers.N (SpanningFamilyReciprocity)
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P.SO.N.TensorLocalParameters
export _root_.SolubleTowers.N.ExactTensorProducts (weilSystem_eq_localChar_of_isMaximal weilSystem_eq_zero_of_not_isMaximal)
end AdmissibleClasses.P.SO.N.TensorLocalParameters
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open IsDedekindDomain
open Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.SolubleCaseSecondAuxiliary
open _root_.AutomorphicRepresentationsGL
open _root_.WeilDeligneTheory
open _root_.WeilDeligneTheory.F
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.BaseChangeAndInduction
open _root_.ClassFieldsTheory.D (th th_mem th_conj)
open _root_.SolubleTowers.SystemCompactness (exists_inertia_reciprocity_pow_ne_one exists_conj_reciprocity_pow_ne)
end SO.SolubleCaseSecondAuxiliary
namespace SO.N
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
theorem t3n (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (hS : LocalFamiliesSpanOverAdmissible) (hR : SpanningFamilyReciprocity) (t : TPu) : T3n := by
  intro F _ X Y B b uX uY W
  refine funext fun P => ?_
  by_cases hP : P.IsMaximal
  · rw [Pi.mul_apply, TensorLocalParameters.weilSystem_eq_localChar_of_isMaximal B hP, TensorLocalParameters.weilSystem_eq_localChar_of_isMaximal X hP, TensorLocalParameters.weilSystem_eq_localChar_of_isMaximal Y hP]
    exact TensorLocalParameters.local_parameter_mul_of_admissible_weak_tensor I Z hS hR t b hP uY W
  · rw [Pi.mul_apply, TensorLocalParameters.weilSystem_eq_zero_of_not_isMaximal B hP, TensorLocalParameters.weilSystem_eq_zero_of_not_isMaximal X hP, zero_mul]
end SO.N
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.N
export _root_.SolubleTowers.N (SpanningFamilyReciprocity WsA IsExactBaseChange₂)
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (PrimeCyclicTowerLe)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.SystemTensorProducts
export _root_.SolubleTowers.At (exists_unitary_weakBaseChange)
end AdmissibleClasses.P.SO.SystemTensorProducts
namespace AdmissibleClasses.P.SO.Md
export _root_.SolubleTowers.InductionAlongTowers (hasAutomorphicInduction_of_unitary)
end AdmissibleClasses.P.SO.Md
namespace AdmissibleClasses.P.SO.N.TensorLocalParameters
export _root_.SolubleTowers.N.ExactTensorProducts (characterSystem_eq_induced_of_twist_eq)
end AdmissibleClasses.P.SO.N.TensorLocalParameters
namespace AdmissibleClasses.P.SO.TwN
export _root_.SolubleTowers.PrimeCyclicTowerLe (step)
end AdmissibleClasses.P.SO.TwN
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.N
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
namespace TensorLocalParameters
open _root_.LocalLanglandsCorrespondence
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
end TensorLocalParameters
theorem xC (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (hS : LocalFamiliesSpanOverAdmissible) (hR : SpanningFamilyReciprocity) (ac : ArthurClozelCyclic) (tw : TwF) (W : WsA) : WeakImpliesExactCyclicLift := by
  intro k k' _ _ d s σ η C hd b A A' uA uA'
  have b' : Adm k' := adm_step C hd b
  obtain ⟨ai, bc, -⟩ := ac k k' d s σ η C hd ((tw.2.2.2.2.2.1 k).2.1 (Or.inl b))
  have x : ∀ {A : Isob k} {A' : Isob k'}, AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' → IsExactBaseChange₂ k' A A' := fun u u' w =>
    TensorLocalParameters.xbc I Z hS hR b b' C.le (SystemTensorProducts.exists_unitary_weakBaseChange I C.le bc) (fun B uB => by
      obtain ⟨X, a, c, -⟩ := Md.hasAutomorphicInduction_of_unitary C.le ai B uB
      exact ⟨X, a, c⟩) u u' w
  refine ⟨x uA uA', fun w => ⟨uA, ?_⟩⟩
  obtain ⟨hb, ht⟩ := ((I.p1 k k' d s σ η C hd A A A' A' uA uA uA' uA').2.1).1 w
  exact TensorLocalParameters.characterSystem_eq_induced_of_twist_eq W C hd (x uA (BaseChangeAndInduction.TwistActionPoleCount.unit_orb σ d uA') hb).2 ht
end SO.N
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.N
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P.SO.M
export _root_.SolubleTowers.M (I Z ws)
end AdmissibleClasses.P.SO.M
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (art xH)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
namespace SO.M
open _root_.SolubleTowers.N hiding FamilySpansTotallyComplex spanT weak_tensor_products_exact WeakTensorProductsExact xC WeakCyclicLiftsExact₂ xV VirtualRealizationExact
open _root_.AdmissibleClasses.P.SO.N
theorem spt : LocalFamiliesSpanOverAdmissible := localFamiliesSpan_of_solubleArtinOverTower I art solubleArtinOverTower_holds xH globL
theorem xv : AdmissibleRealizationComparison := xV I Z spt (recSp Z)
theorem xc : WeakImpliesExactCyclicLift := xC I Z spt (recSp Z) ac twF ws
theorem xt : ExactTensorProductAdmissible := exact_tensor_product_admissible_holds I Z spt (recSp Z) tpu
end SO.M
end
end AdmissibleClasses.P
