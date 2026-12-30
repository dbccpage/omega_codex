import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.FiniteGroupAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinSatoTate
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
namespace GodementJacquetFromRankinSelberg
theorem one_loc [Fact CharCusp] (x : Pt) :
    (Hecke.one x.k).cusp.IsLoc x.v (twC (AutomorphicRepresentationsGL.triv _) ((1 : x.Kˣ →* ℂˣ).comp GeneralLinearGroup.det)) := by
  refine ⟨⟨fun y => by simp [twC, AutomorphicRepresentationsGL.triv], (inferInstance : Nontrivial ℂ), fun V _ => ?_⟩,
    LinearMap.toSpanSingleton ℂ _ 1, fun e => ?_, fun y => ?_, fun g y => ?_⟩
  · exact (isSimpleModule_iff_finrank_eq_one.2 (Module.finrank_self ℂ)).eq_bot_or_eq_top V
  · have : (1 : ℂ) • (1 : ℂ) = 0 := congrFun (DFunLike.congr_fun e (1 : ℂ)) 1
    simp at this
  · exact Submodule.mem_span_singleton.2 ⟨y, rfl⟩
  · funext h; simp [twC, AutomorphicRepresentationsGL.triv, SymplecticTransfer.rt]
theorem one_par [Fact CharCusp] (x : Pt) : (Hecke.one x.k).cusp.par x = {((trivialIrreducibleWeilCharacter x.k x.P, 0), 0)} :=
  (LocalCoefficients.Det.par_eq LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (one_loc x)).trans ((LocalCoefficients.Det.rec_iso LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (ρ' := AutomorphicRepresentationsGL.triv _) (one_loc x).1
    ⟨LinearEquiv.refl ℂ ℂ, fun g y => one_smul ℂ y⟩).trans (Lc.rec_triv LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (by simp)))
theorem tw_one [Fact CharCusp] (x : Pt) (z : ℂ) : ((Hecke.one x.k).cusp.twAbs z).par x = {Lc.un x z} := by
  obtain ⟨a1, -, -, -, a5, -⟩ := LocalCoefficients.locF_holds _ 1 (Hecke.one x.k).cusp x.v
  refine (LocalCoefficients.Det.par_eq LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (a5 z)).trans ((Lc.rec_tw LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) a1.1 z).trans ?_)
  exact congrArg (Lc.twP z) (one_par x)
open scoped Classical in
theorem parameterLFactorInv_dual₂ (x : Pt) {z : ℂ} (hz : z.re = 0) (s : ℂ) :
    ParameterLFactorInv (dualP (l := locOf x) {Lc.un x z}) s = 1 - (x.q : ℂ) ^ (-(s - z)) := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := (LocalCoefficients.wlf.laws x).unr_dual _ (Lc.unramified_unramifiedPoint (x := x) z)
  have z2 : (Lc.un x z).2 = 0 := by simp [Lc.un, Lc.tw1, hz]
  have ea : (locOf x).ev (Lc.un x z).1 = (x.q : ℂ) ^ (-z) := by
    have := Lc.satake_unramifiedPoint (x := x) z
    rwa [z2, Complex.ofReal_zero, neg_zero, Complex.cpow_zero, mul_one] at this
  have e : ∀ w, (locOf x).Linv ((locOf x).dual (Lc.un x z).1) w =
      1 - (locOf x).ev ((locOf x).dual (Lc.un x z).1) * (x.q : ℂ) ^ (-w) := fun w => by
    show (if IsUnramifiedIrreducible ((locOf x).dual (Lc.un x z).1).1 then 1 - _ * (x.q : ℂ) ^ (-(w + ((((locOf x).dual (Lc.un x z).1).2 : ℕ) : ℂ) / 2)) else 1) = _
    rw [if_pos h1, h0]; simp [locOf]
  have q0 : (x.q : ℂ) ≠ 0 := by
    have := (LocalCoefficients.wlf.weil.phi x).2.2.1
    exact_mod_cast (by omega : x.q ≠ 0)
  simp only [ParameterLFactorInv, dualP, Multiset.map_singleton, Multiset.prod_singleton, z2, neg_zero, Complex.ofReal_zero, add_zero]
  rw [e, h2, ea, ← Complex.cpow_neg, neg_neg, ← Complex.cpow_add _ _ q0]
  congr 2; ring
theorem abs_of [Fact CharCusp] {k : Fld} [NumberField k] (c : Cusp k (Fin 1)) (t : ℝ)
    (e : (Hecke.one k).cusp.twAbs (t * Complex.I) = c.dual) (v : Pl k) (s : ℂ) :
    ParameterLFactorInv (Cusp.par (ptV k v) c) s = 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s + (-t : ℝ) * Complex.I)) := by
  have h2 : c.dual.par (ptV k v) = {Lc.un (ptV k v) (t * Complex.I)} := by
    rw [← e]; exact tw_one (ptV k v) _
  have h3 := (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal 1 (ptV k v) c.dual).1
  rw [show c.dual.dual = c from (LocalCoefficients.cusps k 1 c).2.1, h2] at h3
  rw [h3, parameterLFactorInv_dual₂ _ (by simp), show ((ptV k v).q : ℂ) = (Ideal.absNorm v.asIdeal : ℂ) from
    congrArg Nat.cast (LocalCoefficients.wlf.weil.phi (ptV k v)).2.2.2]
  push_cast; ring_nf
end GodementJacquetFromRankinSelberg
theorem godementJacquetLFunction : GodementJacquetLFunction₂ := by
  intro k _ π hA
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  obtain ⟨⟨n, c⟩, hn, hu⟩ := π
  replace hn : 0 < n := hn
  let c' : Cusp k (Fin 1) := (Hecke.one k).cusp
  have u' : c'.Unitary := (UC.one k).2.2
  have gp : ∀ v, GoodPsi (ptV k v) (psi (ptV k v)) := fun v => (WeilDeligneTheory.psi'.std _).2
  have sh := fun v => RankinSelbergTheory.Main.sha k n c v (psi (ptV k v)) hn (gp v).1 (gp v).2
  have sh' := fun v => RankinSelbergTheory.Main.sha k 1 c' v (psi (ptV k v)) one_pos (gp v).1 (gp v).2
  choose P Pd ε h using fun v => LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (ptV k v) n 1 (c.loc v) (c'.loc v) (psi (ptV k v)) hn one_pos
    (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2
  have Pe : ∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) c) s := fun v s => by
    refine (((LocalCoefficients.recs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).1 (ptV k v)).pair n 1 (c.loc v) (c'.loc v) (psi (ptV k v)) (P v) (Pd v) (ε v) hn
      one_pos (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2 (h v) s).1.trans ?_
    have o : rec' (ptV k v) (Fin 1) (c'.loc v) = {((locOf (ptV k v)).one, 0)} := GodementJacquetFromRankinSelberg.one_par (ptV k v)
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]
    rfl
  have nd : ∀ t, ¬ RankinSelbergTheory.Du c c' t := by
    rintro t ⟨rfl, e⟩
    exact hA ⟨-t, fun v s => GodementJacquetFromRankinSelberg.abs_of c t e v s⟩
  obtain ⟨f, df, -, x₀, hf⟩ := (RankinSelbergTheory.Main.ent k n 1 c c' P Pd ε hn one_pos hu u' h).1 nd
  refine ⟨f, x₀, df, fun s hs => ?_⟩
  obtain ⟨a, ha, e⟩ := hf s hs
  have e' : f s = a := by simpa using e
  rw [e']
  have r : (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) =
      fun v => (ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters ⟨⟨n, c⟩, hn, hu⟩).fin v) s)⁻¹ := funext fun v => by rw [Pe]; rfl
  exact r ▸ ha
end ArtinSatoTate
