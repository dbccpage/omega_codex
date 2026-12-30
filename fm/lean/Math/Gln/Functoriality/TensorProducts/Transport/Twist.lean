import Gln.Functoriality.TensorProducts.Transport.TwistLocalComponents
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicRepComparison (famC tw)
namespace TwistTransport
variable {k : Fld} [NumberField k]
theorem cons_sh (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (N : ℕ) (ψ : TotallyRealAndCMFunctoriality.Fam k) (x : ℝ) (h : Cons N ψ) : Cons N (shF x ψ) := by
  obtain ⟨r, m, σ, V₀, V₁, hN, hm, hI, hInd, hO⟩ := h
  have sV : ∀ f ∈ V₁, RankinSelbergTheory.Sm f := fun f hf => (hInd f hf).1.sm
  refine ⟨r, m, fun i => (σ i).twAbs (x : ℂ), tw x V₀, tw x V₁, hN, hm, irreducibleSubquotient_twist x hI sV, ?_, fun v hv => ?_,
    fun w => stdAt_tw x sV (hO.2 w)⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact inInd_tw x hm σ (hInd f hf)
  · obtain ⟨ρ, g, l, e⟩ := hO.1 v hv
    refine ⟨ρ.tw (x : ℂ), AutomorphicRepresentationsGL.Lc.good_tw (x := ptV k v) g _, localComponent_twist₂ x v ρ l, ?_⟩
    refine (AutomorphicRepresentationsGL.Lc.rec_tw (x := ptV k v) LocalCoefficients.wlf (LocalLanglandsCorrespondence.recs.locP (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)) g _).trans ?_
    rw [AutomorphicRepresentationsGL.Ex.twistParam_ofReal, e]
    rfl
end TwistTransport
theorem twC : TwistCompatibility := fun hG k _ =>
  ⟨TwistTransport.cons_sh hG, fun _ π hn => TwistTransport.exp_ex hG π hn, fun φ φ' x x' => TwistTransport.tensorFamily_shiftFamily φ φ' x x'⟩
end FontaineMazurTheory
