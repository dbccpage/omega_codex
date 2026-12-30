import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.SumsAndLevels
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.InductionConfiguration
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.DescentFrobeniusTraces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanMultisets
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.InductionAdjunction
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N
namespace FormSystemExactLifts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem temperedAE_add {K : Fld} [NumberField K] {A B : Isob K} (a : CMBaseChange.IsTemperedAlmostEverywhere₃ A) (b : CMBaseChange.IsTemperedAlmostEverywhere₃ B) : CMBaseChange.IsTemperedAlmostEverywhere₃ (A + B) := by
  filter_upwards [a, b] with v x y
  refine ⟨fun π m => (Multiset.mem_add.1 m).elim (x.1 π) (y.1 π), fun α m => ?_⟩
  rw [satI, Multiset.add_bind] at m
  exact (Multiset.mem_add.1 m).elim (x.2 α) (y.2 α)
theorem temperedAE_twist {K : Fld} [NumberField K] (I : AutomorphicTensorProduct.In) {η : Hecke K} (u : UH η) (X : Isob K) (t : CMBaseChange.IsTemperedAlmostEverywhere₃ X) : CMBaseChange.IsTemperedAlmostEverywhere₃ (twI η X) := by
  induction X using Multiset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun v => ⟨fun π m => by simp [twI] at m, fun α m => by simp [twI, satI] at m⟩
  | cons a s ih =>
    have e : twI η (a ::ₘ s) = {CMBaseChange.twC η a} + twI η s := by simp [twI, CMBaseChange.twC]
    rw [e]
    exact temperedAE_add (CMBaseChange.twist_isTemperedAlmostEverywhere I u (AlmostEverywhereTempered.tempered_ae_of_mem (Multiset.mem_cons_self a s) t))
      (ih (TotallyRealModularity.PairingOfInductions.tempered_of_le_isobaric (Multiset.le_cons_self s a) t))
theorem continuous_of_hasFiniteLevel₂ {K : Fld} [NumberField K] {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) : Continuous ψ := by
  obtain ⟨N, hN, h⟩ := f
  exact continuous_of_continuousAt_one ψ (continuousAt_const.congr (f := fun _ => 1) (by
    filter_upwards [((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds (one_mem (Gal N))] with g hg
    exact (h g hg).symm))
theorem hasFiniteLevel_comp_inclusion {K K₁ : Fld} (hl : K ≤ K₁) {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) : HasFiniteLevel₅ (ψ.comp (Subgroup.inclusion (Gal_anti hl))) := by
  obtain ⟨N, hN, e⟩ := f
  exact ⟨N, hN, fun g hg => e _ hg⟩
theorem deep_res (c : Kf) {N : Fld} {ψ : Gal c.K →* ℂˣ} {P : Ideal Zb} (gN : GalOver c.F N) (hN : c.K₁ ≤ N) (d : Deep c.F N ψ P) :
    Deep c.F₁ N (ψ.comp (Subgroup.inclusion (Gal_anti c.D.le))) P := by
  intro t ht t' ht' hn
  have hk : t⁻¹ * t' ∉ Gal c.K := fun m => hn (by
    rw [c.e, show Gal (c.K ⊔ c.F₁) = Gal c.K ⊓ Gal c.F₁ from IntermediateField.fixingSubgroup_sup]
    exact Subgroup.mem_inf.2 ⟨m, (Gal c.F₁).mul_mem ((Gal c.F₁).inv_mem ht) ht'⟩)
  have tF := Gal_anti c.C.le ht
  have tF' := Gal_anti c.C.le ht'
  obtain ⟨u, hu, ne⟩ := d t tF t' tF' hk
  refine ⟨u, hu, ?_⟩
  have ev : ∀ r ∈ Gal c.F, subgroupExtendByZero₃ (fun g : Gal c.K₁ => (((ψ.comp (Subgroup.inclusion (Gal_anti c.D.le))) g : ℂˣ) : ℂ)) (r⁻¹ * u * r) =
      subgroupExtendByZero₃ (fun g : Gal c.K => ((ψ g : ℂˣ) : ℂ)) (r⁻¹ * u * r) := fun r hr => by
    have m₀ : r⁻¹ * u * r ∈ Gal N := by simpa using gN.2 r⁻¹ (inv_mem hr) u hu.2
    have m₁ : r⁻¹ * u * r ∈ Gal c.K₁ := Gal_anti hN m₀
    rw [subgroupExtendByZero_of_mem₂ _ m₁, subgroupExtendByZero_of_mem₂ _ (Gal_anti c.D.le m₁)]
    rfl
  rw [ev t tF, ev t' tF']
  exact ne
end FormSystemExactLifts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction FormSystemExactLifts
theorem gDiag (I : AutomorphicTensorProduct.In) (Ws : WsA) (xw : ExactLiftsAreWeakLifts) (sy : SyA) (iu : InvariantsOfInductionProduct) (xc : WeakCyclicLiftsExact₂) (xt : WeakTensorProductsExact) (ac : SolubleTowers.CyclicInductionAndBaseChange) (twf : TwF) (ar : SolubleTowers.ArtinReciprocityForCharacters) : GDiag := by
  intro n q c hn S S' Sψ S'ψ B y y' T N ψ iS iS' tS' ne lvl fl hT tw tw' ds ds' xtn
  have H : Hy := ⟨I, Ws, xw, sy, iu, xc, xt, ac, CyclicBaseChange.adj I BaseChangeAndInduction.Main.poleX, twf, ar⟩
  obtain ⟨uy, Y, uY, wY, aY⟩ := ds
  obtain ⟨uy', Y', uY', wY', aY'⟩ := ds'
  obtain ⟨μ, aμ, rfl⟩ := tw
  obtain ⟨μ', aμ', rfl⟩ := tw'
  have lt := (InductionConfiguration.rank_lt c.toCfg).trans_le hn
  have tc₁ := InductionConfiguration.tc₁ c.toCfg
  have sl₁ := InductionConfiguration.sol₁ c.toCfg twf
  have hKM : c.K₁ ≤ c.M := by rw [c.e]; exact sup_le c.hM c.le
  have hKN : c.K₁ ≤ N := hKM.trans lvl.2.2
  obtain ⟨ai, bc, -⟩ := q c.F₁ c.M c.F₁ c.K₁ tc₁ sl₁ lt le_rfl c.h₁ hKM
  have tk := (q c.F₁ c.M c.K₁ c.K₁ tc₁ sl₁ lt c.h₁ le_rfl hKM).2.2
  have fl₁ := hasFiniteLevel_comp_inclusion c.D.le fl
  have ei : (ψ⁻¹).comp (Subgroup.inclusion (Gal_anti c.D.le)) = (ψ.comp (Subgroup.inclusion (Gal_anti c.D.le)))⁻¹ := by
    ext g
    simp
  have fi : HasFiniteLevel₅ ψ⁻¹ := by
    obtain ⟨L, hL, e⟩ := fl
    exact ⟨L, hL, fun g hg => by simp [e g hg]⟩
  have fl₂ := hasFiniteLevel_comp_inclusion c.D.le fi
  have a₁ := AutomorphicTensorProduct.isArt_res c.D.le (continuous_of_hasFiniteLevel₂ fl) aμ
  have a₂ := AutomorphicTensorProduct.isArt_res c.D.le (continuous_of_hasFiniteLevel₂ fi) aμ'
  have u₁ : UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) := DescentFrobeniusTraces.unitary_of_artin_character ar fl₁ a₁
  have u₂ : UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ') := DescentFrobeniusTraces.unitary_of_artin_character ar fl₂ a₂
  have eSp := (Ws c.K₁ S 0).2.2.2.1 _ _ fl₁ a₁
  have eSp' := (Ws c.K₁ S' 0).2.2.2.1 _ _ fl₂ a₂
  rw [ei] at eSp'
  obtain ⟨Z, u, d, i⟩ := FormSystemExactLifts.core H c.C c.pp c.tc c.h₁ ai bc tk lvl.1 lvl.2.1 hKN fl₁ (AutomorphicTensorProduct.Ar.unit_tw u₁ iS.1) (AutomorphicTensorProduct.Ar.unit_tw u₂ iS'.1) xtn.1
    uy uy' uY uY' eSp eSp' xtn.2 (temperedAE_twist I u₂ S' tS') wY aY wY' aY' ne fun P hP => by
      obtain ⟨m, d, l, l'⟩ := hT P hP
      exact ⟨m, deep_res c lvl.2.1 hKN d, l, l'⟩
  exact ⟨Z, ⟨u, d⟩, i⟩
end SolubleTowers.N
