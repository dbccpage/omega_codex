import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.GlobalInduction
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open LocalCorrespondence (lf)
open WeilDeligneDictionary (FinPar ptOf ForAllNumberFieldModels IsGaloisRepTransport)
open AdmissibleField.In (atEm IndFin IndInf ResFin ResInf IsArtinInfiniteComponent)
namespace Tr
variable {f k : Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K]
theorem exOver (h : f ≤ k) : ∃ u u', PlaceLiesOver₆ h u u' := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 k)
  let w : HeightOneSpectrum (𝓞 k) := ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField k)⟩
  exact ⟨(AutomorphicRepresentationsGL.ptk f _ (WeilDeligneTheory.ptV k w).max).v, w, (AutomorphicRepresentationsGL.CM.over_iff h _ w (WeilDeligneTheory.ptV k w).ov).2 rfl⟩
theorem ind (kit : AutomorphicHypotheses) (lc : CuspidalModelLifting) (ls : FormalSumModelLifting) {a ε rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K)
    (hs : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) (j1 : J1 h) : Induction F rec (Formal rec) K := by
  intro n π x hc hx
  obtain ⟨π', l⟩ := (lc a ε rec hL k K σ n).1 π hc
  have hn : 0 < n := hc.1
  obtain ⟨ψ', N, hS, hI, hII⟩ := j1 n π' x hn ((l.expo x).1 hx)
  have hN : N = n * Module.finrank F K := by
    obtain ⟨u, u', -⟩ := exOver h
    have e := (ls a ε rec hL f F s).2.1 ψ' N {x} hS u
    rw [hI u] at e
    rw [← e]
    exact (kit.df.dim.2.2 f k F K h s σ hs).1 _ n u fun u' => (kit.df.dim.1 kit.sch (WeilDeligneTheory.ptV k u') n π').1
  subst hN
  obtain ⟨⟨ψ, hψ⟩, hf⟩ := (ls a ε rec hL f F s).1 ψ' _ {x} hS
  obtain ⟨φ, hφ⟩ := l.ex
  refine ⟨φ, ψ, (l.rc φ).2 hφ, ⟨?_, ?_⟩, hf ψ hψ⟩
  · intro v _ e he
    exact kit.df.ind f k F K h s σ hs (famC π').fin v e n _ (fun w => φ.fin w.1) (ψ.fin v) (fun w => ⟨he w, hφ.1 w.1⟩)
      (by have := hψ.1 v; rwa [hI] at this)
  · exact kit.di.ind f k F K h s σ hs n _ φ ψ _ ψ' hφ hψ hII
theorem res (kit : AutomorphicHypotheses) (lc : CuspidalModelLifting) (ls : FormalSumModelLifting) {a ε rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K)
    (hs : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) (j6 : J6 h) : BaseChange F rec (Formal rec) K := by
  intro n π x hc hx
  obtain ⟨π', l⟩ := (lc a ε rec hL f F s n).1 π hc
  have hn : 0 < n := hc.1
  obtain ⟨ψ', N, hS, hI, hII⟩ := j6 n π' x hn ((l.expo x).1 hx)
  have hN : N = n := by
    obtain ⟨u, u', o⟩ := exOver h
    have e := (ls a ε rec hL k K σ).2.1 ψ' N {x} hS u'
    rw [hI u u' o] at e
    rw [← e, (kit.df.dim.2.2 f k F K h s σ hs).2 u u' _ o]
    exact (kit.df.dim.1 kit.sch (WeilDeligneTheory.ptV f u) n π').1
  subst hN
  obtain ⟨⟨ψ, hψ⟩, hf⟩ := (ls a ε rec hL k K σ).1 ψ' _ {x} hS
  obtain ⟨φ, hφ⟩ := l.ex
  refine ⟨φ, ψ, (l.rc φ).2 hφ, ⟨?_, ?_⟩, hf ψ hψ⟩
  · intro v w e he
    exact kit.df.res f k F K h s σ hs (famC π').fin ψ'.fin hI v w e N (φ.fin v) (ψ.fin w) he (hφ.1 v) (hψ.1 w)
  · exact kit.di.res f k F K h s σ hs N φ ψ _ ψ' hφ hψ hII
end Tr
theorem tTr : TTr := by
  intro kit kd tw md lc ls a ε rec hL F _ _ hF K _ _ _ hK
  obtain ⟨f, k, _, _, h, s, σ, hs⟩ := md.2.1 F K
  have hf : SolubleTowers.Adm f := md.2.2.1 f F s hF
  have hk : SolubleTowers.Adm k := md.2.2.1 k K σ hK
  have J := (tw kit.sch kit.df.dim f).2.2 k h
  exact ⟨Tr.ind kit lc ls hL h s σ hs (J.1 (kd.c1 f k h hf hk)), Tr.res kit lc ls hL h s σ hs (J.2 (kd.c6 f k h hf hk))⟩
end AutomorphicRepComparison
