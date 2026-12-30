import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.ZetaTranslates
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.GodementJacquet
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.TemperedParameters
import Gln.Functoriality.SmallRank.Assembly.RamanujanSelbergGL2.FromCohomology
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace DedekindConjecture
namespace ZetaTranslates
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl)

theorem temp {k : Fld} [NumberField k] [IsTotallyReal k] (π : UC k) (v : Pl k) (hv : AutomorphicRepresentationsGL.SCusp (π.1.2.loc v)) : TotallyRealAndCMFunctoriality.Tempered π := by
  refine LocalLanglandsCorrespondence.Top.theoremC.c3c k π (.inl ⟨v, (((GT.smfCoh LocalLanglandsCorrespondence.Top.coh LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2 k (TotallyRealFunctoriality.ofUnitaryCusp π) v π.2.2).2.2.1).2 fun c hc => ?_⟩)
  have cu : LocalHarmonicAnalysis.LinkedSegments.Cu (AutomorphicTensorProduct.localComponentClass π.1.2 v) := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal (x := ptV k v) ⟨⟨0, π.2.1⟩⟩ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π.1.2 v) hv
  have hc' : c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π.1.2 v) := hc
  rw [cu.supp, Multiset.mem_singleton] at hc'
  rw [hc']
  exact AutomorphicTensorProduct.cc_unit π.2.2 v

theorem parameterLFactorInv_bind {l : SymmetricPowerDeduction.Loc} {X : Type} (S : Multiset X) (f : X → l.Par) (s : ℂ) :
    ParameterLFactorInv (S.bind f) s = (S.map fun p => ParameterLFactorInv (f p) s).prod := by
  simp only [ParameterLFactorInv, Multiset.map_bind, Multiset.prod_bind]

theorem mem_of {k : Fld} [NumberField k] (eul : ∀ s : ℂ, 1 < s.re → HasProd (fun v : Pl k => (1 - (SymplecticTransfer.qv v : ℂ) ^ (-s))⁻¹) (riemannZeta s))
    (ρ : UC k) : Mem fun (v : Pl k) s => (ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters ρ).fin v) s)⁻¹ := by
  by_cases a : ArtinSatoTate.IsAbs ρ
  · obtain ⟨t, ht⟩ := a
    refine mem_abs t fun s hs => ?_
    have := eul (s + t * Complex.I) (by simpa using hs)
    have e : (fun v : Pl k => (ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters ρ).fin v) s)⁻¹) =
        fun v : Pl k => (1 - (SymplecticTransfer.qv v : ℂ) ^ (-(s + t * Complex.I)))⁻¹ := funext fun v => by
      have q : ((SymplecticTransfer.qv v : ℝ) : ℂ) = (Ideal.absNorm v.asIdeal : ℂ) := by simp [SymplecticTransfer.qv]
      rw [ht v s, q]
    rw [e]
    exact this
  · obtain ⟨f, x₀, df, hf⟩ := ArtinSatoTate.godementJacquetLFunction k ρ a
    exact mem_ent df x₀ hf
end ZetaTranslates
theorem adL (h : DegreeOneFieldProperties) : FunctorialityConsequence := by
  intro k _ n π v hk hn hu hs
  obtain ⟨tr, -, -, -, -, -, eul⟩ := h k hk
  have : IsTotallyReal k := tr
  have : Fact AutomorphicRepresentationsGL.CharCusp := ⟨LocalCoefficients.gl1.1⟩
  let u : AutomorphicRepresentationsGL.UC k := ⟨⟨n, π⟩, hn, hu⟩
  have T : TotallyRealAndCMFunctoriality.Tempered u := ZetaTranslates.temp u v hs
  refine ⟨?_, T.2.1⟩
  have ud' := (LocalCoefficients.cusps k n π).2.2.2.2.2.1 hu
  let ud : AutomorphicRepresentationsGL.UC k := ⟨⟨n, π.dual⟩, hn, ud'⟩
  have gp : ∀ v, WeilDeligneTheory.GoodPsi (WeilDeligneTheory.ptV k v) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) := fun v => (WeilDeligneTheory.psi'.std _).2
  have sh := fun v => RankinSelbergTheory.Main.sha k n π v (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) hn (gp v).1 (gp v).2
  have sh' := fun v => RankinSelbergTheory.Main.sha k n π.dual v (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) hn (gp v).1 (gp v).2
  choose P Pd ε J using fun v => LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (WeilDeligneTheory.ptV k v) n n (π.loc v) (π.dual.loc v) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) hn hn
    (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2
  obtain ⟨S, -, -, c2⟩ := LocalLanglandsCorrespondence.Top.theoremC.c2 k u ud
  obtain ⟨un, fin, -⟩ := c2 (.inl (Filter.Eventually.of_forall T.1))
  have Pe : ∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = (S.map fun p => SymmetricPowerDeduction.Loc.ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters p.1).fin v) s).prod := fun v s => by
    refine (((LocalCoefficients.recs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).1 (WeilDeligneTheory.ptV k v)).pair n n (π.loc v) (π.dual.loc v) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) (P v) (Pd v) (ε v) hn
      hn (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2 (J v) s).1.trans ?_
    have e : (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).fin v = _ := fin v
    have e' := congrArg (fun φ => SymmetricPowerDeduction.Loc.ParameterLFactorInv φ s) e
    refine e'.symm.trans ?_
    show SymmetricPowerDeduction.Loc.ParameterLFactorInv (S.bind _) s = _
    rw [ZetaTranslates.parameterLFactorInv_bind]
    refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
    rw [un p hp]
    simp [SymmetricPowerDeduction.Loc.shift]
  have Pi : ∀ v s, ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹ = (S.map fun p => (SymmetricPowerDeduction.Loc.ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters p.1).fin v) s)⁻¹).prod := fun v s => by
    rw [Pe, Multiset.prod_map_inv]
  obtain ⟨f, df, -, f1, x₀, lf⟩ := (RankinSelbergTheory.Main.ent k n n π π.dual P Pd ε hn hn hu ud' J).2 0 ⟨rfl, by simp [AutomorphicRepresentationsGL.twAbs_zero]⟩
  obtain ⟨E, Q, dE, dQ, oQ, y, hy⟩ := ZetaTranslates.core S (fun p v s => (SymmetricPowerDeduction.Loc.ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters p.1).fin v) s)⁻¹)
    (fun p _ => ZetaTranslates.mem_of (fun s hs => (eul s hs).2) p.1) df (by simpa using f1) ⟨x₀, fun s hs => by
      obtain ⟨a, ha, e⟩ := lf s hs
      refine ⟨a, ?_, by simpa using e⟩
      simpa only [Pi] using ha⟩
  refine ⟨P, Pd, ε, RankinSelbergTheory.C4.areFiniteLocalFactors_iff_isLocalFactorData.1 J, E, Q, dE, dQ, oQ, y, fun s hs => ?_⟩
  obtain ⟨a, ha, e⟩ := hy s hs
  exact ⟨a, by simpa only [Pi] using ha, e⟩
end DedekindConjecture
