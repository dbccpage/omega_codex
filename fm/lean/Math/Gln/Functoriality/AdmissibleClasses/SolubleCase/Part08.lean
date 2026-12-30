import Gln.Functoriality.AdmissibleClasses.SolubleCase.Part07
import Gln.Functoriality.AdmissibleClasses.CuspidalityCriteria.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MixedArtin
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowersAtInfinity
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.NonNormalTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.ConjugateFields
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters

namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SO
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange TemperedAtInfinityOfSupercuspidal)
def SolubleSphericalTemperedness : Prop := ∀ (K : Fld) [NumberField K] (X : Isob K), Adm K → AutomorphicTensorProduct.Unit X → CMBaseChange.IsTemperedAlmostEverywhere₃ X → ∀ v, SphI X v → CMBaseChange.Tp X v
end SO
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.N
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (Cmp)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.Ai
export _root_.SolubleTowers.CyclicPatching (isTotallyComplex_of_le₃)
end AdmissibleClasses.P.SO.Ai
namespace AdmissibleClasses.P.SO.Tc
export _root_.SolubleTowers.Tc (gal_of)
end AdmissibleClasses.P.SO.Tc
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.SolubleInductiveStep
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.SolubleTowers.N hiding FamilySpansTotallyComplex WeakTensorProductsExact WeakCyclicLiftsExact₂ VirtualRealizationExact
open _root_.AdmissibleClasses.P.SO.N
open _root_.SolubleTowers.InductionMatching
open _root_.UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
variable {F₀ M K K' E : Fld} [NumberField F₀] [NumberField M] [NumberField K] [NumberField K'] [NumberField E]
  [NumberField (K ⊔ E : Fld)] [NumberField (K' ⊔ E : Fld)]
theorem exists_extension_decompositionGroup_le (Cm : Cmp) (AO : ArthurClozelTotallyComplex₂) {s σ} {χ : Hecke Q0} (C : CycExt Q0 E 2 s σ χ) (cm : IsCMField E) (nE : ¬ E ≤ K) (ad : Adm K)
    {R : Finset (AutomorphicTensorProduct.Pl Q0)} (hR : ∀ r ∈ R, lch χ r = 1) :
    ∃ (τ₀ : G) (τ : (K ⊔ E : Fld) ≃+* (K ⊔ E : Fld)) (D : CycExt K (K ⊔ E) 2 τ₀ τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) χ)), AllAutomorphicInduction D.le ∧ AllUnitaryCuspFormsHaveBaseChange D.le ∧
      ∀ P hP, (PolarisedDeformation.pt Q0 P hP).v ∈ R → Dec P ⊓ Gal K ≤ Gal (K ⊔ E) := by
  rcases Cm Q0 E 2 s σ χ C Nat.prime_two K (K ⊔ E) (rationals_le K) rfl with c | ⟨τ₀, τ, -, D⟩
  · exact absurd c nE
  have tc : IsTotallyComplex (K ⊔ E : Fld) := Ai.isTotallyComplex_of_le₃ le_sup_right (inferInstance : IsTotallyComplex E)
  obtain ⟨aAI, aBC, -⟩ := AO K (K ⊔ E) 2 _ _ _ D Nat.prime_two ad (.inr ⟨rfl, tc⟩)
  refine ⟨τ₀, τ, D, aAI, aBC, fun P hP m => ?_⟩
  have sp := ((CMBaseChange.f1 Q0 E (Tc.gal_of C)).1 P hP).1 ((splitIn_iff AutomorphicTensorProduct.places C Nat.prime_two _).2 (hR _ m))
  rw [show Gal (K ⊔ E) = Gal K ⊓ Gal E from IntermediateField.fixingSubgroup_sup]
  exact fun g hg => ⟨hg.2, sp ⟨hg.1, Gal_anti (rationals_le K) hg.2⟩⟩
end SO.SolubleInductiveStep
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.N
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P.SO.SolubleInductiveStep
end AdmissibleClasses.P.SO.SolubleInductiveStep
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (SplitImaginaryQuadraticExists₂ Cmp InfCharTensorTotallyComplex)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.InfinityTypeLifts
export _root_.SolubleTowers.QuadraticAdmissibleFields (mix_up infTw)
end AdmissibleClasses.P.SO.InfinityTypeLifts
namespace AdmissibleClasses.P.SO.Ai
export _root_.SolubleTowers.CyclicPatching (isTotallyComplex_of_le₃)
end AdmissibleClasses.P.SO.Ai
namespace AdmissibleClasses.P.SO.AdmissibleCyclicExtensions
export _root_.SolubleTowers.In (card_fib)
end AdmissibleClasses.P.SO.AdmissibleCyclicExtensions
namespace AdmissibleClasses.P.SO.Tc
export _root_.SolubleTowers.Tc (half_cancel)
end AdmissibleClasses.P.SO.Tc
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO.InfinityTypeLifts
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.SolubleTowers.N hiding FamilySpansTotallyComplex T3n WeakTensorProductsExact WeakCyclicLiftsExact₂ VirtualRealizationExact
open _root_.AdmissibleClasses.P.SO.N
open _root_.SolubleTowers.InductionMatching
open _root_.SolubleTowers.MixedArtinSystems hiding exists_split_cyclic_ext_induction_baseChange
open _root_.AdmissibleClasses.P.SO.SolubleInductiveStep
open _root_.UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
variable {K K' : Fld} [NumberField K] [NumberField K']
def PairwiseExactTransfers : Prop := ∀ (K K' : Fld) [NumberField K] [NumberField K'], K ≤ K' → Adm K → Adm K' → AIx K K' ∧ BCx K K'
theorem infinitesimalCharacter_exactInduction_eq_sum (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ArthurClozelTotallyComplex₂) (IA : InfinitesimalCharacterCyclicLifts) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense)
    (X : PairwiseExactTransfers) (b : K ≤ K') (aK : Adm K) (aK' : Adm K')
    {B : Isob K'} {A : Isob K} (uB : AutomorphicTensorProduct.Unit B) (x : IsExactInduction K B A) (φ : K →+* ℂ) :
    isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl b) = φ), isobaricInfinitesimalCharacter B φ' := by
  obtain ⟨E, _, s, σ, χ, cmE, C, hR, hE⟩ := Q K' ∅
  have nK := (hE K b).1
  have nK' := (hE K' le_rfl).1
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K E
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K' E
  obtain ⟨τ₀, τ, D, -, bc, sp⟩ := exists_extension_decompositionGroup_le Cm AO C cmE nK aK hR
  obtain ⟨τ₀', τ', D', -, bc', sp'⟩ := exists_extension_decompositionGroup_le Cm AO C cmE nK' aK' hR
  obtain ⟨A₁, B₁, u₁, w₁, g₁⟩ := exists_baseChange_exact_at_good_primes I Z hW D bc sp x.1
  obtain ⟨Bb, B₂, ub, wb, g₂⟩ := exists_baseChange_exact_at_good_primes I Z hW D' bc' sp' uB
  obtain ⟨aix, -⟩ := X (K ⊔ E) (K' ⊔ E) (sup_le_sup_right b E) (adm_step D Nat.prime_two aK) (adm_step D' Nat.prime_two aK')
  obtain ⟨Y, uY, eY⟩ := aix Bb ub
  have h₁ : K ⊔ E ≤ K' ⊔ E := sup_le_sup_right b E
  obtain ⟨Bs, hs⟩ := off_sph I A₁
  obtain ⟨Bt, ht⟩ := off_sph I Y
  have eq : A₁ = Y := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I _ A₁ Y (LocalLanglandsCorrespondence.pg.ev_of_off (B := B₁ ∪ B₂ ∪ Bs ∪ Bt) fun P hP o =>
    sat_eq (k := K ⊔ E) P hP fun g hg => by
      have o1 : Off B₁ P := fun p m => o p (by simp [m])
      have o2 : Off B₂ P := fun p m => o p (by simp [m])
      have o3 : Off Bs P := fun p m => o p (by simp [m])
      have o4 : Off Bt P := fun p m => o p (by simp [m])
      rw [← weilSystem_spherical_eq_sum_zpow I Z A₁ P hP (hs P hP o3) hg, ← weilSystem_spherical_eq_sum_zpow I Z Y P hP (ht P hP o4) hg, g₁ P hP (.inl o1),
        weilSystem_eq_res_ind_at_good_prime hW hS D D' b eY g₂ hP (.inl o2), x.2])
  have tc : IsTotallyComplex (K ⊔ E : Fld) := Ai.isTotallyComplex_of_le₃ le_sup_right (inferInstance : IsTotallyComplex E)
  have wai : IsWeakAutomorphicInduction h₁ Bb Y := xa I Z h₁ Y Bb eY
  have ind : ∀ ψ, isobaricInfinitesimalCharacter A₁ ψ = ∑ χ' ∈ Finset.univ.filter (fun χ' : (K' ⊔ E : Fld) →+* ℂ => χ'.comp (incl h₁) = ψ), isobaricInfinitesimalCharacter Bb χ' := fun ψ => by
    rw [eq]
    exact UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter.infinitesimalCharacter_eq_sum_of_isWeakInduction h₁ hd BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.gj0 RankinSelbergTheory.Main.ms ub uY wai ψ
  have iA : ∀ ψ, isobaricInfinitesimalCharacter A₁ ψ = isobaricInfinitesimalCharacter A (ψ.comp (incl D.le)) := (IA K (K ⊔ E) 2 _ _ _ D Nat.prime_two aK A A₁ x.1 u₁).1 w₁
  have iB : ∀ χ', isobaricInfinitesimalCharacter Bb χ' = isobaricInfinitesimalCharacter B (χ'.comp (incl D'.le)) := (IA K' (K' ⊔ E) 2 _ _ _ D' Nat.prime_two aK' B Bb uB ub).1 wb
  have h₃ : K ≤ K' ⊔ E := b.trans le_sup_left
  have L1 := sum_embeddings_fiber_tower D.le h₁ h₃ φ (fun χ' => isobaricInfinitesimalCharacter Bb χ')
  have L2 := sum_embeddings_fiber_tower b D'.le h₃ φ (fun χ' => isobaricInfinitesimalCharacter Bb χ')
  have c1 : ∑ ψ ∈ Finset.univ.filter (fun ψ : (K ⊔ E : Fld) →+* ℂ => ψ.comp (incl D.le) = φ),
      ∑ χ' ∈ Finset.univ.filter (fun χ' : (K' ⊔ E : Fld) →+* ℂ => χ'.comp (incl h₁) = ψ), isobaricInfinitesimalCharacter Bb χ' = 2 • isobaricInfinitesimalCharacter A φ := by
    have : ∀ ψ ∈ Finset.univ.filter (fun ψ : (K ⊔ E : Fld) →+* ℂ => ψ.comp (incl D.le) = φ),
        ∑ χ' ∈ Finset.univ.filter (fun χ' : (K' ⊔ E : Fld) →+* ℂ => χ'.comp (incl h₁) = ψ), isobaricInfinitesimalCharacter Bb χ' = isobaricInfinitesimalCharacter A φ := fun ψ m => by
      rw [← ind, iA, (Finset.mem_filter.1 m).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, AdmissibleCyclicExtensions.card_fib D Nat.prime_two φ]
  have c2 : ∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl b) = φ),
      ∑ χ' ∈ Finset.univ.filter (fun χ' : (K' ⊔ E : Fld) →+* ℂ => χ'.comp (incl D'.le) = φ'), isobaricInfinitesimalCharacter Bb χ' =
      2 • ∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl b) = φ), isobaricInfinitesimalCharacter B φ' := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun φ' _ => ?_
    have : ∀ χ' ∈ Finset.univ.filter (fun χ' : (K' ⊔ E : Fld) →+* ℂ => χ'.comp (incl D'.le) = φ'), isobaricInfinitesimalCharacter Bb χ' = isobaricInfinitesimalCharacter B φ' := fun χ' m => by
      rw [iB, (Finset.mem_filter.1 m).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, AdmissibleCyclicExtensions.card_fib D' Nat.prime_two φ']
  refine Tc.half_cancel ?_
  rw [← two_nsmul, ← two_nsmul, ← c1, ← c2, ← L1, ← L2]
theorem infinitesimalCharacter_weakBaseChange_eq_comp (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ArthurClozelTotallyComplex₂) (IA : InfinitesimalCharacterCyclicLifts) (tc : InfCharTensorTotallyComplex) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense)
    (X : PairwiseExactTransfers) (b : K ≤ K') (aK : Adm K) (aK' : Adm K')
    {A : Isob K} {A' : Isob K'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (w : WBC b A A') (φ' : K' →+* ℂ) :
    isobaricInfinitesimalCharacter A' φ' = isobaricInfinitesimalCharacter A (φ'.comp (incl b)) := by
  obtain ⟨E, _, s, σ, χ, cmE, C, hR, hE⟩ := Q K' ∅
  have nK := (hE K b).1
  have nK' := (hE K' le_rfl).1
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K E
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K' E
  obtain ⟨τ₀, τ, D, -, bc, sp⟩ := exists_extension_decompositionGroup_le Cm AO C cmE nK aK hR
  obtain ⟨τ₀', τ', D', -, bc', sp'⟩ := exists_extension_decompositionGroup_le Cm AO C cmE nK' aK' hR
  obtain ⟨A₁, B₁, u₁, w₁, -⟩ := exists_baseChange_exact_at_good_primes I Z hW D bc sp uA
  obtain ⟨Bb, B₂, ub, wb, -⟩ := exists_baseChange_exact_at_good_primes I Z hW D' bc' sp' uA'
  obtain ⟨aix, bcx⟩ := X (K ⊔ E) (K' ⊔ E) (sup_le_sup_right b E) (adm_step D Nat.prime_two aK) (adm_step D' Nat.prime_two aK')
  obtain ⟨A₂, u₂, e₂⟩ := bcx A₁ u₁
  have h₁ : K ⊔ E ≤ K' ⊔ E := sup_le_sup_right b E
  have tK : IsTotallyComplex (K ⊔ E : Fld) := Ai.isTotallyComplex_of_le₃ le_sup_right (inferInstance : IsTotallyComplex E)
  have key := infTw I Z hW hS tc hd h₁ aix u₁ u₂ e₂
  have wA : WBC h₁ A₁ A₂ := xb I Z h₁ A₁ A₂ e₂
  have t1 : WBC (D.le.trans h₁) A A₂ := ((BaseChangeAndInduction.Main.wOps K (K ⊔ E) D.le A A A₁ A₁).2 w₁).2.2.2.2.2 (K' ⊔ E) h₁ A₂ wA
  have t2 : WBC (b.trans D'.le) A Bb := ((BaseChangeAndInduction.Main.wOps K K' b A A A' A').2 w).2.2.2.2.2 (K' ⊔ E) D'.le Bb wb
  have e : A₂ = Bb := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I _ _ _ (by
    filter_upwards [t1, t2] with x p q
    rw [p, q])
  obtain ⟨ψ, hψ⟩ := ext_emb D'.le φ'
  have iA := (IA K (K ⊔ E) 2 _ _ _ D Nat.prime_two aK A A₁ uA u₁).1 w₁
  have iB := (IA K' (K' ⊔ E) 2 _ _ _ D' Nat.prime_two aK' A' Bb uA' ub).1 wb
  rw [← hψ, ← iB ψ, ← e, key ψ, iA]
  rfl
theorem weakBaseChange_infinitesimal_and_satake_pow (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ArthurClozelTotallyComplex₂) (IA : InfinitesimalCharacterCyclicLifts) (tc : InfCharTensorTotallyComplex) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense)
    (X : PairwiseExactTransfers) (h : K ≤ K') (aK : Adm K) (aK' : Adm K') :
    (∀ B : Isob K', AutomorphicTensorProduct.Unit B → ∃ A : Isob K, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h B A ∧
      ∀ φ, isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter B φ') ∧
    ∀ A : Isob K, AutomorphicTensorProduct.Unit A → ∃ A' : Isob K', AutomorphicTensorProduct.Unit A' ∧ rank A' = rank A ∧ (∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))) ∧
      ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w) := by
  have ex := X K K' h aK aK'
  refine ⟨fun B uB => ?_, fun A uA => ?_⟩
  · obtain ⟨A, x⟩ := ex.1 B uB
    exact ⟨A, x.1, xa I Z h A B x.2, infinitesimalCharacter_exactInduction_eq_sum I Z hW hS Q Cm TF AO IA hd X h aK aK' uB x⟩
  · obtain ⟨A', x⟩ := ex.2 A uA
    have w := xb I Z h A A' x.2
    exact ⟨A', x.1, ((BaseChangeAndInduction.Main.wOps K K' h A A A' A').2 w).2.1, infinitesimalCharacter_weakBaseChange_eq_comp I Z hW hS Q Cm TF AO IA tc hd X h aK aK' uA x.1 w,
      fun v s => spherical_and_satake_baseChange I Z h uA x.1 x.2 v s⟩
end SO.InfinityTypeLifts
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO.CentralSymmetricInfinityType
export _root_.SolubleTowers.E3 (unitary_singleton_of_unitary₂ hs infChar_isobaric_add hs_zero hs_one hs_rec)
end AdmissibleClasses.P.SO.CentralSymmetricInfinityType
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (TPw)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO
namespace CentralSymmetricInfinityType
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.TotallyRealFunctoriality (ofUnitaryCusp)
section
variable {K : Fld} [NumberField K]
theorem cen_inf (I : AutomorphicTensorProduct.In) (hi : InfCharTensorAdmissible) (hr : RamanujanSelberg.RkL) (up : RamanujanSelberg.Up) (adm : Adm K) {f : Cusp K (Fin 2)} (u : f.Unitary)
    (uO : (CMBaseChange.om (cf f two_pos)).cusp.Unitary) (τ : K →+* ℂ) {s t : ℂ} (e : f.inf τ = {s, t}) :
    isobaricInfinitesimalCharacter (CMBaseChange.heckeCharIsobaric (CMBaseChange.om (cf f two_pos))) τ = {s + t} := by
  set ω := CMBaseChange.om (cf f two_pos) with hω
  have uP : AutomorphicTensorProduct.Unit {cf f two_pos} := unitary_singleton_of_unitary₂ u
  have uO' : AutomorphicTensorProduct.Unit (CMBaseChange.heckeCharIsobaric ω) := unitary_singleton_of_unitary₂ uO
  have uD : f.dual.Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (A := {cf f two_pos}) uP (cf f.dual two_pos) (by simp [dualI])
  have wt : IsWeakTensorProduct₂ {cf f.dual two_pos} (CMBaseChange.heckeCharIsobaric ω) {cf f two_pos} := by
    filter_upwards [TotallyRealFunctoriality.ae_pair I u] with v h
    obtain ⟨s0, a, b, r, hab, -, -, a0, b0, -, hw⟩ := h
    obtain ⟨-, d2⟩ := AutomorphicTensorProduct.sat_dual I.glob I.exp two_pos u s0
    have e1 : satI (CMBaseChange.heckeCharIsobaric ω) v = {a * b} := by rw [CMBaseChange.heckeCharIsobaric, isobaric_satake_singleton]; exact hw
    rw [e1, isobaric_satake_singleton, isobaric_satake_singleton]
    show sat (f.loc v) = tens (sat (f.dual.loc v)) {a * b}
    rw [d2, hab]
    simp only [tens, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.cons_bind,
      Multiset.singleton_bind]
    rw [inv_mul_cancel_left₀ a0, show b⁻¹ * (a * b) = a by field_simp]
    exact Multiset.cons_swap _ _ _ |>.trans (by simp)
  have key := hi K {cf f.dual two_pos} (CMBaseChange.heckeCharIsobaric ω) {cf f two_pos} adm (unitary_singleton_of_unitary₂ uD) uO' uP wt τ
  have c1 : (isobaricInfinitesimalCharacter (CMBaseChange.heckeCharIsobaric ω) τ).card = 1 := by
    have := ((hr up K).1 ⟨⟨1, ω.cusp⟩, one_pos, uO⟩).1 τ
    rw [CMBaseChange.heckeCharIsobaric, isobaricInfinitesimalCharacter, Multiset.singleton_bind]
    exact this
  obtain ⟨c, hc⟩ := Multiset.card_eq_one.1 c1
  have d1 : isobaricInfinitesimalCharacter {cf f.dual two_pos} τ = (f.inf τ).map (-·) :=
    (Multiset.singleton_bind _ _).trans (UnitaryBaseChange.UClW.inf_dual LocalCoefficients.locInf f τ)
  have p1 : isobaricInfinitesimalCharacter {cf f two_pos} τ = f.inf τ := Multiset.singleton_bind _ _
  rw [hc, d1, p1, e] at key
  have sm := congrArg Multiset.sum key
  simp [Multiset.insert_eq_cons] at sm
  rw [hc]
  congr 1
  linear_combination (-1 / 2 : ℂ) * sm
theorem sym_inf (I : AutomorphicTensorProduct.In) (hi : InfCharTensorAdmissible) (hr : RamanujanSelberg.RkL) (up : RamanujanSelberg.Up) (adm : Adm K) (pw : TPw K) {f : Cusp K (Fin 2)} (u : f.Unitary)
    (hT : ∀ v, (f.loc v).Sph → CMBaseChange.Tp {cf f two_pos} v) (S : ℕ → Isob K) (S0 : S 0 = CMBaseChange.heckeCharIsobaric (Hecke.one K))
    (S1 : S 1 = {cf f two_pos}) (hS : ∀ j, AutomorphicTensorProduct.Unit (S j) ∧ rank (S j) = j + 1 ∧ ∀ v a b, (f.loc v).Sph → sat (f.loc v) = {a, b} →
      SphI (S j) v ∧ satI (S j) v = TensorProductLocalParameters.hsym a b j) (τ : K →+* ℂ) {s t : ℂ} (e : f.inf τ = {s, t}) :
    ∀ j, isobaricInfinitesimalCharacter (S j) τ = hs s t j := by
  set ω := CMBaseChange.om (cf f two_pos) with hω
  have cc : f.IsCC ω := f.exists_cc.choose_spec
  have uO : ω.cusp.Unitary := TotallyRealAndCMFunctoriality.cc_unitary u cc
  have uO' : AutomorphicTensorProduct.Unit (CMBaseChange.heckeCharIsobaric ω) := unitary_singleton_of_unitary₂ uO
  have uP : AutomorphicTensorProduct.Unit {cf f two_pos} := unitary_singleton_of_unitary₂ u
  have cO := cen_inf I hi hr up adm u uO τ e
  have tO : CMBaseChange.IsTemperedAlmostEverywhere₃ (CMBaseChange.heckeCharIsobaric ω) := by
    filter_upwards [TotallyRealFunctoriality.ae_pair I u] with v h
    obtain ⟨s0, a, b, r, hab, -, -, -, -, sw, hw⟩ := h
    refine ⟨isobaric_spherical_singleton_iff.2 sw, fun α m => ?_⟩
    have tp := hT v s0
    have na := tp.2 a (by rw [isobaric_satake_singleton]; show a ∈ sat (f.loc v); rw [hab]; simp [Multiset.insert_eq_cons])
    have nb := tp.2 b (by rw [isobaric_satake_singleton]; show b ∈ sat (f.loc v); rw [hab]; simp [Multiset.insert_eq_cons])
    rw [CMBaseChange.heckeCharIsobaric, isobaric_satake_singleton] at m
    have m' : α ∈ ({a * b} : Multiset ℂ) := by rw [← hw]; exact m
    rw [Multiset.mem_singleton.1 m', norm_mul, na, nb, one_mul]
  have step : ∀ j, isobaricInfinitesimalCharacter (S (j + 2)) τ + (isobaricInfinitesimalCharacter (S j) τ).map ((s + t) + ·) =
      ({s, t} : Multiset ℂ).bind fun p => (isobaricInfinitesimalCharacter (S (j + 1)) τ).map (p + ·) := fun j => by
    obtain ⟨B, uB, wB⟩ := pw (CMBaseChange.heckeCharIsobaric ω) (S j) uO' (hS j).1 tO
    have Wn : IsWeakTensorProduct₂ {cf f two_pos} (S (j + 1)) (S (j + 2) + B) := by
      filter_upwards [TotallyRealFunctoriality.ae_pair I u, wB] with v h b2
      obtain ⟨s0, a, b, r, hab, -, -, -, -, sw, hw⟩ := h
      have e1 : satI (CMBaseChange.heckeCharIsobaric ω) v = {a * b} := by rw [CMBaseChange.heckeCharIsobaric, isobaric_satake_singleton]; exact hw
      have e2 : satI (S (j + 2) + B) v = satI (S (j + 2)) v + satI B v := Multiset.add_bind _ _ _
      rw [e2, b2, e1, ((hS j).2.2 v a b s0 hab).2, ((hS (j + 1)).2.2 v a b s0 hab).2, ((hS (j + 2)).2.2 v a b s0 hab).2, isobaric_satake_singleton]
      show _ = tens (sat (f.loc v)) _
      rw [hab, CMBaseChange.clebschGordan_tens_hsym]
      simp [tens, mul_comm]
    have uW : AutomorphicTensorProduct.Unit (S (j + 2) + B) := fun ρ m => (Multiset.mem_add.1 m).elim ((hS _).1 ρ) (uB ρ)
    have e1 := hi K {cf f two_pos} (S (j + 1)) (S (j + 2) + B) adm uP (hS _).1 uW Wn τ
    have e2 := hi K (CMBaseChange.heckeCharIsobaric ω) (S j) B adm uO' (hS j).1 uB wB τ
    have p1 : isobaricInfinitesimalCharacter {cf f two_pos} τ = {s, t} := (Multiset.singleton_bind _ _).trans e
    rw [infChar_isobaric_add, e2, p1, cO, Multiset.singleton_bind] at e1
    exact e1
  have two : ∀ j, isobaricInfinitesimalCharacter (S j) τ = hs s t j ∧ isobaricInfinitesimalCharacter (S (j + 1)) τ = hs s t (j + 1) := fun j => by
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [S0, hs_zero, CMBaseChange.heckeCharIsobaric, isobaricInfinitesimalCharacter, Multiset.singleton_bind]
        exact CyclicBaseChange.A.UnitaryCuspFormDual.inf_one τ
      · rw [zero_add, S1, hs_one, isobaricInfinitesimalCharacter, Multiset.singleton_bind]
        exact e
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have := step j
      rw [ih.1, ih.2, hs_rec] at this
      exact add_right_cancel this
  exact fun j => (two j).1
end
end CentralSymmetricInfinityType
end SO
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
export _root_.SolubleTowers (AutomorphicTransferInputs PlaceDictionary₃ C4g TPw)
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.SolubleCaseSixthAuxiliary
export _root_.SolubleTowers.AlmostEverywhereTempered (tempered_of_spherical_of_halfIntegral_exponents)
end AdmissibleClasses.P.SO.SolubleCaseSixthAuxiliary
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
open NumberField
open Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SO
namespace SolubleCaseSeventhAuxiliary
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.TotallyRealFunctoriality (ofUnitaryCusp)
section
variable {K : Fld} [NumberField K]
theorem r4_fld (I : AutomorphicTensorProduct.In) (T : AutomorphicTransferInputs) (hp : PlaceDictionary₃) (h4 : C4g) (hi : InfCharTensorAdmissible) (adm : Adm K) (pw : TPw K)
    (hT0 : ∀ f : Cusp K (Fin 2), f.Unitary → ∀ v, (f.loc v).Sph → CMBaseChange.Tp {cf f two_pos} v) : RamanujanSelberg.R4 K := by
  intro π0 h k
  obtain ⟨⟨n, f⟩, hn, u⟩ := π0
  obtain rfl : n = 2 := h
  have uP : (cf f two_pos).f.Unitary := u
  have hT := hT0 f u
  obtain ⟨S, S0, S1, hS⟩ := h4 K f pw u hT
  obtain ⟨-, -, -, -, c5⟩ := hp K K le_rfl fun _ => rfl
  obtain ⟨S', -, hU', hSat⟩ := c5 (S k)
  obtain ⟨u1, u2⟩ := hU' (hS k).1
  refine ⟨S', u1, fun v α β s e => ?_, fun τ s t e => ?_⟩
  · obtain ⟨b1, b2⟩ := (hS k).2.2 v α β s e
    have := hSat v b1
    rw [b2] at this
    exact this
  · rw [u2, CentralSymmetricInfinityType.sym_inf I hi (T.rkl) T.up adm pw u hT S S0 S1 hS τ e k]
    rfl
end
end SolubleCaseSeventhAuxiliary
end SO
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.SO
end AdmissibleClasses.P.SO
namespace AdmissibleClasses.P.SO.N
end AdmissibleClasses.P.SO.N
namespace AdmissibleClasses.P.ExactLifts₂
export _root_.AdmissibleField (Prerequisites₂ RamanujanSelbergLeSixOrEssSelfDualSeven)
end AdmissibleClasses.P.ExactLifts₂
namespace AdmissibleClasses.P.ExactLifts₂.In
export _root_.AdmissibleField.In (TensorSphericalEverywhere)
end AdmissibleClasses.P.ExactLifts₂.In
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [NumberFieldClassFrame]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
open NumberField
open Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ExactLifts₂
namespace LowRankTransfers
open _root_.AutomorphicRepresentationsGL hiding WBC
open _root_.SolubleTowers hiding Adm Tow IsTowerOverCMField Admissible ForallAdmissibleCyclicExtensions TwF CyclicInductionAndBaseChange ComplexCyclicInductionAndBaseChange CyclicTransferInfinitesimalCharacters BCt TPu twF infTa InfCharTensorAdmissible infinitesimalChar_zero_of_baseChange ArtinInfinityTypeOfMatching m4 Cfg TransitiveVirtuallyAutomorphic M4 m12 VirtualAutomorphyStep AllCocyclesAutomorphic m11 TransitiveCocycleAutomorphic Up AllCocyclesAutomorphyStep ForallConfigurationsGivenLowerDegree Ref up m10 T9 TransitiveAutomorphyStep m9 M9 axT AxB TensorDescentOfExists ForallConfigurationsUnderInduction SolubleStepInductionHypothesis axP AxP ref axE AxE AxI axI axB pAll SolubleStepInductionAllDegrees strongArtinTotallyComplex_of StrongArtinTotallyComplex strongArtinTower_of StrongArtinTower TemperedAtSphericalPlaces₂
open _root_.AdmissibleClasses.P.SO
open _root_.WeilDeligneTheory
open _root_.CharactersWithLocalConditions
open _root_.AutomorphyLiftingStatement
open _root_.AutomorphicTensorProduct
open _root_.BaseChangeAndInduction
open _root_.TotallyRealFunctoriality (ofUnitaryCusp)
theorem tensor_satake_and_infinityType (H : Prerequisites₂) (second_assembled_auxiliary_statement : SolubleSphericalTemperedness) (ifa : InfCharTensorAdmissible) {K : Fld} [NumberField K] {X Z B : Isob K} (adm : Adm K) (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z)
    (tX : CMBaseChange.IsTemperedAlmostEverywhere₃ X) (W : IsWeakTensorProduct₂ X Z B) : AutomorphicTensorProduct.Unit B ∧
      (∀ v, SphI X v → SphI Z v → SphI B v ∧ satI B v = tens (satI X v) (satI Z v)) ∧
      ∀ φ, isobaricInfinitesimalCharacter B φ = (isobaricInfinitesimalCharacter X φ).bind fun p => (isobaricInfinitesimalCharacter Z φ).map (p + ·) := by
  have uB := H.uni K X Z B uX uZ tX W
  exact ⟨uB, fun v s s' => H.wXt K X Z B v uX uZ uB W (second_assembled_auxiliary_statement K X adm uX tX v s) s', ifa K X Z B adm uX uZ uB W⟩
theorem r2_fld (H : Prerequisites₂) (second_assembled_auxiliary_statement : SolubleSphericalTemperedness) (ifa : InfCharTensorAdmissible) {k : Fld} [NumberField k] (adm : Adm k) (tS : In.TensorSphericalEverywhere k) : RamanujanSelberg.R2 k := by
  intro π π'
  have uX : AutomorphicTensorProduct.Unit {ofUnitaryCusp π} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp π
  have uZ : AutomorphicTensorProduct.Unit {ofUnitaryCusp π'} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp π'
  obtain ⟨B, rB, hB, -⟩ := tS {ofUnitaryCusp π} {ofUnitaryCusp π'} uX uZ
  have W : IsWeakTensorProduct₂ {ofUnitaryCusp π} {ofUnitaryCusp π'} B := by
    filter_upwards [sph_ev H.I ({ofUnitaryCusp π} : Isob k), sph_ev H.I ({ofUnitaryCusp π'} : Isob k)] with w a b using (hB w trivial a b).2
  obtain ⟨-, -, -, -, c5⟩ := H.plD k k le_rfl fun _ => rfl
  obtain ⟨S, rS, hU, hS⟩ := c5 B
  refine ⟨S, fun w p p' => ?_, fun ht => ?_⟩
  · obtain ⟨b1, b2⟩ := hB w trivial (isobaric_spherical_singleton_iff.2 p) (isobaric_spherical_singleton_iff.2 p')
    have := hS w b1
    rw [b2, isobaric_satake_singleton, isobaric_satake_singleton] at this
    exact this
  · have G : AutomorphicTensorProduct.Unit B ∧ ∀ φ, isobaricInfinitesimalCharacter B φ = (isobaricInfinitesimalCharacter {ofUnitaryCusp π} φ).bind fun p => (isobaricInfinitesimalCharacter {ofUnitaryCusp π'} φ).map (p + ·) := by
      rcases ht with t1 | t2
      · obtain ⟨a, -, c⟩ := tensor_satake_and_infinityType H second_assembled_auxiliary_statement ifa adm uX uZ (E3.temperedAE_ofUnitaryCusp t1) W
        exact ⟨a, c⟩
      · obtain ⟨a, -, c⟩ := tensor_satake_and_infinityType H second_assembled_auxiliary_statement ifa adm uZ uX (E3.temperedAE_ofUnitaryCusp t2) (E3.weakTensorProduct_comm W)
        exact ⟨a, fun φ => by rw [E3.add_comm']; exact c φ⟩
    obtain ⟨u1, u2⟩ := hU G.1
    refine ⟨u1, fun τ => ?_⟩
    rw [u2, G.2, E3.infChar_singleton_ofUnitaryCusp, E3.infChar_singleton_ofUnitaryCusp]
open _root_.SolubleTowers.N hiding t3n FamilySpansTotallyComplex T3n spanT weak_tensor_products_exact WeakTensorProductsExact xC WeakCyclicLiftsExact₂ xV VirtualRealizationExact
open _root_.AdmissibleClasses.P.SO.N
theorem endRam (H : Prerequisites₂) (kd : AdmissibleClasses.P.MainClauseHypotheses AdmissibleFieldClass.A) (md : AdmissibleClasses.P.Mod AdmissibleFieldClass.IsAdmissible₃ AdmissibleFieldClass.A) (K : Type) [Field K] [NumberField K] (a : Admissible K) : RamanujanSelbergLeSixOrEssSelfDualSeven K := by
  intro f hf
  obtain ⟨k, k', _, _, _, s, σ, -⟩ := H.model₂ K K
  have hAd := md k K s
  obtain ⟨pl, -, hd, -⟩ := RamanujanSelberg.ClauseTransportFieldIso.setup H.automorphicTransferInputs_holds.tr s
  have M : ∀ g : RamanujanSelberg.Form K, ∃ x : AutomorphicRepresentationsGL.UC k, x.1.1 = g.n ∧ (∀ v a, RamanujanSelberg.Sat v g.φ a → AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp x} (pl v) = a) ∧
      (TotallyRealAndCMFunctoriality.Tempered x → g.Tempered) := fun g => by
    obtain ⟨π, hn, hS, -, -, ht⟩ := H.automorphicTransferInputs_holds.dn K g
    obtain ⟨x, r⟩ := hd π
    refine ⟨x, r.hn.trans hn, fun v a h => ?_,
      fun T => ht (RamanujanSelberg.ClauseTransportFieldIso.temperedCondition_of_rel r ((RamanujanSelberg.TemperedSatakeParameter.b3' ⟨H.I, H.Z⟩ H.parU H.jacB).1 k x T))⟩
    exact (CyclicBaseChange.RamanujanGL6.CuspFormSystem.satake_singleton₄ (TotallyRealFunctoriality.ofUnitaryCusp x) _).trans ((r.hsat v (hS v a h).1).trans (hS v a h).2)
  obtain ⟨x, hn, hS, ht⟩ := M f
  refine ht (kd.c67 k (hAd a) x (hf.imp (hn ▸ ·) fun ⟨r, χ, r1, e⟩ => ⟨hn.trans r, ?_⟩))
  obtain ⟨y, yn, yS, -⟩ := M χ
  refine ⟨y, yn.trans r1, ?_⟩
  filter_upwards [pl.symm.injective.tendsto_cofinite.eventually e] with w h
  obtain ⟨t, c, h1, h2, h3⟩ := h
  have x1 := hS _ t h1
  have x2 := yS _ _ h2
  rw [Equiv.apply_symm_apply] at x1 x2
  exact ⟨c, x2, by rw [x1]; exact h3⟩
end LowRankTransfers
end ExactLifts₂
end
end
end
end AdmissibleClasses.P
