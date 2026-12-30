import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MonomialMatrices
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ConstantIsOne
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.VirtualAtSplitPlaces
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.InducedMonomialMatrices
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem normal_conj {N : Fld} (hN : Normal ℚ N) (g : G) {h : G} (hh : h ∈ Gal N) : g * h * g⁻¹ ∈ Gal N := by
  refine mem_Gal.2 fun x hx => ?_
  have y : g⁻¹ x ∈ N := (IntermediateField.normal_iff_forall_map_le.1 hN) (g⁻¹ : G).toAlgHom ⟨x, hx, rfl⟩
  have := mem_Gal.1 hh _ y
  show g (h (g⁻¹ x)) = x
  rw [this]; exact g.apply_symm_apply x
section
variable {F K : Fld} [NumberField F] [NumberField K]
def cg (χ : Gal K →* ℂˣ) : (Gal K).subgroupOf (Gal F) →* ℂˣ :=
  χ.comp { toFun := fun h => ⟨h.1.1, h.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
theorem term (hAr : ArtinReciprocityForCharacters) (le : F ≤ K) {χ : Gal K →* ℂˣ} {η : Hecke K} (fl : HasFiniteLevel₅ χ) (ar : AutomorphicRepresentationsGL.IsArt χ η) {P : Ideal Zb} (hP : P.IsMaximal)
    {g : G} (hg : g ∈ WW F P) (s : Gal F) :
    LocalLanglandsCorrespondence.hq η ((s : G)⁻¹ • P) ((s : G)⁻¹ * g * s) = ph _ (cg (F := F) χ) (s⁻¹ * ⟨g, (weil.le (PolarisedDeformation.pt F P hP)).2 hg |> AutomorphyLiftingStatement.loc_le⟩ * s) := by
  have hQ : ((s : G)⁻¹ • P).IsMaximal := WeilDeligneTheory.max_smul _ hP
  have hy : (s : G)⁻¹ * g * s ∈ WW F ((s : G)⁻¹ • P) := by
    have := (weil.conj (PolarisedDeformation.pt F _ hQ) s g s.2).1
    refine this.1 ?_
    show g ∈ WW F ((s : G) • (s : G)⁻¹ • P)
    simpa using hg
  by_cases m : (s : G)⁻¹ * g * s ∈ Gal K
  · have hw : (s : G)⁻¹ * g * s ∈ WW K ((s : G)⁻¹ • P) := by
      rw [weilGroup_eq_inf_gal le]; exact ⟨hy, m⟩
    have e := ((hAr K).2.2 χ η fl ar).2 _ hQ ⟨_, m⟩ ⟨_, hw⟩ rfl
    rw [LocalLanglandsCorrespondence.gg.hq_eq_chQ η hQ, extendChar_of_mem _ _ (show _ ∈ (Gal K).subgroupOf (Gal F) from m)]
    show chQ _ _ _ = ((χ ⟨_, m⟩ : ℂˣ) : ℂ)
    rw [e, chQ, subgroupExtendByZero_of_mem₂ _ hw]
    rfl
  · have hw : (s : G)⁻¹ * g * s ∉ WW K ((s : G)⁻¹ • P) := fun h => by
      rw [weilGroup_eq_inf_gal le] at h
      exact m h.2
    rw [LocalLanglandsCorrespondence.gg.hq_eq_chQ η hQ, ph_eq_zero_of_notMem _ _ (show _ ∉ (Gal K).subgroupOf (Gal F) from m), chQ, subgroupExtendByZero_of_not_mem _ hw]
theorem ind_real (hAr : ArtinReciprocityForCharacters) (hC : StrongArtinTotallyComplex) {M : Fld} (le : F ≤ K) (hM : K ≤ M) (ss : SolStep F M) (tc : IsTowerOverCMField F) (η : Hecke K) (u : UH η)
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
end SolubleTowers.InducedMonomialMatrices
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalLanglandsCorrespondence (Sp sP RR hq)
open LocalLanglandsCorrespondence.gg InducedMonomialMatrices
theorem _root_.SolubleTowers.InducedMonomialMatrices.character_local_eq_singleton {F : Fld} [NumberField F] (c : LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver F) (P : Ideal Zb) : c.R P = RR {c} P := by
  simp only [RR, Multiset.map_singleton, Multiset.sum_singleton]
theorem _root_.SolubleTowers.InducedMonomialMatrices.fin2 {F : Fld} [NumberField F] {A₁ A₂ : Isob F} {F₁ F₂ : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver F)} (R₁ : LocalLanglandsCorrespondence.Real A₁ (RR F₁)) (R₂ : LocalLanglandsCorrespondence.Real A₂ (RR F₂))
    {P : Ideal Zb} (hP : P.IsMaximal) {X Y : G → ℂ} (e : RR F₁ P + X = RR F₂ P + Y) :
    ∃ p q, Sp (LocalLanglandsCorrespondence.Fam F P hP) p ∧ Sp (LocalLanglandsCorrespondence.Fam F P hP) q ∧ p.2 + X = q.2 + Y :=
  ⟨(LocalLanglandsCorrespondence.sP A₁ P hP, RR F₁ P), (LocalLanglandsCorrespondence.sP A₂ P hP, RR F₂ P), Sp.base _ ⟨A₁, F₁, R₁, rfl⟩, Sp.base _ ⟨A₂, F₂, R₂, rfl⟩, e⟩
theorem _root_.SolubleTowers.InducedMonomialMatrices.gen_K (hAr : ArtinReciprocityForCharacters) (hC : StrongArtinTotallyComplex) {F K M : Fld} [NumberField F] [NumberField K] (hK : F ≤ K) (hM : K ≤ M) (ss : SolStep F M)
    (tc : IsTowerOverCMField F) {P : Ideal Zb} (hP : P.IsMaximal) (χ₀ : Chr (PolarisedDeformation.pt K P hP)) (c₀ : Continuous χ₀) (ξ : Hecke K) (uξ : UH ξ) (fξ : IsOfFinOrder ξ.χ)
    (hξ : ∀ w, und hK w = (PolarisedDeformation.pt F P hP).v → w ≠ (PolarisedDeformation.pt K P hP).v → ξ.loc w = 1) (hqξ : hq ξ P = chQ (PolarisedDeformation.pt K P hP) χ₀) :
    ∃ p q, Sp (LocalLanglandsCorrespondence.Fam F P hP) p ∧ Sp (LocalLanglandsCorrespondence.Fam F P hP) q ∧ p.2 + induceCharacter (PolarisedDeformation.pt F P hP).W (PolarisedDeformation.pt K P hP).W (WeilDeligneTheory.triv (PolarisedDeformation.pt K P hP).W) =
      q.2 + induceCharacter (PolarisedDeformation.pt F P hP).W (PolarisedDeformation.pt K P hP).W (chQ (PolarisedDeformation.pt K P hP) χ₀) := by
  have uo : UH (Hecke.one K) := LocalLanglandsCorrespondence.mr.unitary_hecke_one
  have u₂ : UH ((Hecke.one K).mul ξ) := LocalLanglandsCorrespondence.mr.unitary_hecke_mul uo uξ
  obtain ⟨A₁, R₁⟩ := InducedMonomialMatrices.ind_real hAr hC hK hM ss tc (Hecke.one K) uo IsOfFinOrder.one
  obtain ⟨A₂, R₂⟩ := InducedMonomialMatrices.ind_real hAr hC hK hM ss tc ((Hecke.one K).mul ξ) u₂ (by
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
theorem _root_.SolubleTowers.InducedMonomialMatrices.spanT0 (I : AutomorphicTensorProduct.In) (hAr : ArtinReciprocityForCharacters) (hC : StrongArtinTotallyComplex) (hX : FiniteOrderCharactersWithComponents) (gl : LocalExtensionGlobalisation) : FamilySpansTotallyComplex := by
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
  exact InducedMonomialMatrices.gen_K hAr hC hK hM ss tc hP χ₀ c₀ ξ uξ fξ.1 hξ hqξ
end SolubleTowers.N
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalLanglandsCorrespondence LocalLanglandsCorrespondence.virtualInductionSum_of_inputs LocalLanglandsCorrespondence.pg
theorem _root_.SolubleTowers.InducedMonomialMatrices.xV0 (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (sT : FamilySpansTotallyComplex) (rS : SpanningFamilyReciprocity) : VirtualRealizationExact := by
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
end SolubleTowers.N
end
end
section
namespace SolubleTowers.N
theorem spanT (I : AutomorphicTensorProduct.In) (hAr : ArtinReciprocityForCharacters) (hC : StrongArtinTotallyComplex) (hX : FiniteOrderCharactersWithComponents) (gl : LocalExtensionGlobalisation) : FamilySpansTotallyComplex := InducedMonomialMatrices.spanT0 I hAr hC hX gl
theorem xV (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (sT : FamilySpansTotallyComplex) (rS : SpanningFamilyReciprocity) : VirtualRealizationExact := InducedMonomialMatrices.xV0 I Z sT rS
end SolubleTowers.N
end
