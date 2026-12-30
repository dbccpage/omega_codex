import Gln.ArtinConjecture.SolubleLayers.Main.Layers.WeakBaseChange
import Gln.ArtinConjecture.SolubleLayers.Main.Layers.ExactTransfer
import Gln.ArtinConjecture.SolubleLayers.Main.Layers.Descent
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.WeakInduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisClosureBaseChange.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Transfer.FieldIsomorphism
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.GaloisEmbedding
open NumberField
namespace ArtinSoluble.Main.Wide
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.AutomorphicParameterComparison
open DworkFamily.St (Fld)

structure Nodes : Prop extends In where
  a02 : SingleFormBaseChange
  b03 : ArtinGalois.BEnd.TheoremB0_3'
  funSum : FunSum
  funGam : FunGam
  conv : ArtinGalois.ConverseTheoremRankAtLeastTwo.ConverseTheoremRankGeTwo
  cond : CondInd2
  swap : LocalTwistFactorExchange
  wdb : ArtinGalois.EL.WDb
  wdc : ArtinGalois.EL.WDc
  ranks : ArtinGalois.FamilyRanksAndTraces.Ranks
  e22 : ParameterEqOfGammaFactorEq
  e23 : WeakInductionBaseChangeTransfer
  exactOf : ExactOf
  strongArtinUnderHypothesis : StrongArtinOfHypothesis
  monomialFactorComparison₂ : MonomialFactorComparison
  e52 : WeakInductionExists
  sa : StrongArtinTransfer
  ib : InductionBaseChangeTransfer

namespace Nodes
variable (I : Nodes)
include I

theorem weakBC {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {p} (t : TemperedOfBoundedAbovePrime K p) :
    (∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F, WeakInd f S) → ∀ f : RamanujanSelberg.Form F, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, WeakBC f S :=
  WeakBaseChange₂.weakBC I.main I.base I.ops I.funSum I.conv I.toIn I.cond I.swap I.e23 I.wdb I.wdc I.ranks K t

theorem weakInd {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) (hF : Layer F) (hK : Layer K) {p} (t : TemperedOfBoundedAbovePrime F p)
    (tF : ∀ σ : RamanujanSelberg.Form F, Sph σ.φ → HasTowerBaseChanges σ) (tK : ∀ σ : RamanujanSelberg.Form K, Sph σ.φ → HasTowerBaseChanges σ) (σ : RamanujanSelberg.Form K) (s : Sph σ.φ) :
    letI := ArtinGalois.Top.alg h; ∃ S : RamanujanSelberg.RealIsobaricSum F, WeakInd σ S := by
  have iF : Inducible F := fun σ s => ArtinGaloisProofs.WeakInductionGalois.layer_ind I.a02 I.b03 F hF σ s (tF σ s)
  have iK : Inducible K := fun σ s => ArtinGaloisProofs.WeakInductionGalois.layer_ind I.a02 I.b03 K hK σ s (tK σ s)
  obtain ⟨M, _, le, g⟩ := ArtinGaloisProofs.e_e52.exists_galois F
  have iM : Inducible M := (ArtinGalois.GaloisBaseChangeReductions.galoisInducibilityReduction_holds I.base I.a02 I.b03).1 M g
  have := ArtinGaloisProofs.BaseChangeFibres.isGalois_rat_of_galois_over_rat g
  exact I.e52 F K M h le iF g iM (I.weakBC t iF) (I.weakBC (TemperedOfBoundedAbovePrime.up I.toIn (temperedAt_of_isTotallyReal (F := ℚ) I.toIn p) iM) iM)
    (fun σ s => ⟨tF σ s, fun g h => iF g h.1⟩) σ s ⟨tK σ s, fun g h => iK g h.1⟩

theorem temperedOfBoundedAbovePrime_holds (F N : Type) [Field F] [NumberField F] [Field N] [NumberField N] [Algebra F N] [IsTotallyReal F]
    [IsTotallyComplex N] [IsGalois F N] (p) : TemperedOfBoundedAbovePrime N p := by
  obtain ⟨k, k', _, _, le, e, e', c, -⟩ := ArtinGalois.TopJ.nEmb_holds F N
  let := ArtinGalois.Top.alg le
  have : IsTotallyReal k := .ofRingEquiv e
  have tc : IsTotallyComplex k' := letI := e'.toRingHom.toAlgebra; isTotallyComplex_of_algebra N k'
  have : IsGalois k k' := .of_equiv_equiv (f := e) (g := e') (RingHom.ext fun x => Subtype.ext (c x).symm)
  have t := temperedAt_of_isTotallyReal (F := k) I.toIn p
  exact TemperedOfBoundedAbovePrime.congr I.toIn (TemperedOfBoundedAbovePrime.up I.toIn t (I.weakInd le ((isLayer_iff e).1 (.of_galois F F)) ((isLayer_iff e').1 (.of_galois F N)) t
    (I.base.solC k k (.inr (ArtinGaloisProofs.WeakInductionGalois.admissible k))).2 (I.base.solC k' k' (.inl tc)).2)) e'.symm

theorem weak : Exact.Weak := by
  intro F K _ _ h hF hK
  obtain ⟨⟨_, t⟩, tF⟩ := layers I.toIn I.temperedOfBoundedAbovePrime_holds ((isLayer_iff (.refl F)).2 hF)
  obtain ⟨⟨_, t'⟩, tK⟩ := layers I.toIn I.temperedOfBoundedAbovePrime_holds ((isLayer_iff (.refl K)).2 hK)
  let := ArtinGalois.Top.alg h
  exact ⟨I.weakInd h hF hK t tF tK, I.weakBC t' (I.weakInd h hF hK t tF tK)⟩

theorem head : Head := by
  refine fun a ε r hL F _ _ hF => ⟨fun N ρ hρ hN irr _ => ?_, fun K _ _ _ hK => ?_⟩
  · obtain ⟨k, _, _, _, _, e, -⟩ := ArtinGalois.TopJ.nEmb_holds F F
    exact I.sa a ε r hL F k e N (I.weak.artin I.strongArtinUnderHypothesis k ((isLayer_iff e).1 hF) N) N ρ hρ hN irr le_rfl
  obtain ⟨k, k', _, _, le, e, e', c, -⟩ := ArtinGalois.TopJ.nEmb_holds F K
  rw [isLayer_iff e] at hF; rw [isLayer_iff e'] at hK
  have hI := Exact.exI I.main I.base I.ops I.funGam I.funSum I.e22 I.exactOf I.strongArtinUnderHypothesis I.monomialFactorComparison₂ I.weak I.ranks k k' le hF hK
  have hB := Exact.exB I.main I.base I.ops I.funGam I.funSum I.e22 I.exactOf I.strongArtinUnderHypothesis I.monomialFactorComparison₂ I.weak I.ranks k k' le hF hK
  let := ArtinGalois.Top.alg le
  let := e.toRingHom.toAlgebra; let := e.symm.toRingHom.toAlgebra
  let := e'.toRingHom.toAlgebra; let := e'.symm.toRingHom.toAlgebra
  have hc (x : F) : algebraMap K k' (algebraMap F K x) = algebraMap k k' (algebraMap F k x) := Subtype.ext (c x)
  obtain ⟨hi, hb⟩ := I.ib a ε r hL F K fun _ => True
  refine ⟨fun n π x => hi (fun f hf _ => ?_) n π x trivial, fun n π x => hb (fun f hf _ => ?_) n π x trivial⟩
  · exact ArtinGaloisProofs.DegreeOneInductionRestriction.exists_exactInduction_of_fieldIso I.main I.base.dict I.ops e.symm_apply_apply e.apply_symm_apply
      e'.symm_apply_apply e'.apply_symm_apply hc hI f hf
  · exact ArtinGaloisProofs.DegreeOneInductionRestriction.exists_exactBaseChange_of_fieldIso I.main I.base.dict I.ops e.symm_apply_apply e.apply_symm_apply
      e'.symm_apply_apply e'.apply_symm_apply hc hB f hf

end Nodes
end ArtinSoluble.Main.Wide
