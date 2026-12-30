import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.NonvanishingInduction

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CommutingActionsContinuousFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem rightTranslate_prod_eq_act (A : UniformInfinitePlaces k 𝕜 ι) (l : List ι) (o : ι → GL (Fin n) 𝕜) (v : AdelicBoundedContinuous k n) :
    RankinSelbergDefinitions.RightTranslationOperator₂ ((l.map fun i => jA A i (o i)).prod) v = act (fun i => RepresentationAtInfinitePlace A i) l o v := by
  induction l with
  | nil => exact congrArg (fun T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n => T v) (RtH (k := k) (n := n)).map_one
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    have := congrArg (fun T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n => T v) ((RtH (k := k) (n := n)).map_mul (jA A i (o i)) ((l.map fun i => jA A i (o i)).prod))
    refine this.trans ?_
    show RankinSelbergDefinitions.RightTranslationOperator₂ (jA A i (o i)) (RankinSelbergDefinitions.RightTranslationOperator₂ ((l.map fun i => jA A i (o i)).prod) v) = RepresentationAtInfinitePlace A i (o i) (act (fun i => RepresentationAtInfinitePlace A i) l o v)
    rw [ih]; rfl

theorem placeTranslate_comm (A : UniformInfinitePlaces k 𝕜 ι) {i j : ι} (h : i ≠ j) (g g' : GL (Fin n) 𝕜) (v : AdelicBoundedContinuous k n) :
    RepresentationAtInfinitePlace A i g (RepresentationAtInfinitePlace A j g' v) = RepresentationAtInfinitePlace A j g' (RepresentationAtInfinitePlace A i g v) := by
  have h1 := congrArg (fun T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n => T v) ((RtH (k := k) (n := n)).map_mul (jA A i g) (jA A j g'))
  have h2 := congrArg (fun T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n => T v) ((RtH (k := k) (n := n)).map_mul (jA A j g') (jA A i g))
  rw [(GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.commute_place_embedding A h g g').eq] at h1
  exact h1.symm.trans h2

theorem main : ArchimedeanModels.St_top → ArchimedeanModels.SmoothVectorTranslationBound → ArchimedeanModels.St_res → ArchimedeanModels.PrincipalSeriesPairingNonzero := by
  intro htop _ hres k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 ℓ₀ x τ ν _ hν hCS hV hP
  have hR : ∀ i, SmoothVectorSpace (RepresentationAtInfinitePlace A i) 𝒱 (DerivativeWordsBound A) := htop k 𝕜 μ ι A f M 𝒰 𝒱 hCS hV
  obtain ⟨φ, hφ, v, hv, hn⟩ := core (R := fun i => RepresentationAtInfinitePlace A i) hres hR (fun i j h g g' v => placeTranslate_comm A h g g' v) ν hν x
    Finset.univ.toList (Finset.nodup_toList _) τ hP.ct hP.ne (fun i _ v hv y t hy => by
      have := (hP.em i (Finset.mem_univ i)).2.2.2 v hv y t hy
      simpa [TwistedWhittakerCoefficient, mp] using this)
  refine ⟨φ, fun i => (hφ i (Finset.mem_toList.2 (Finset.mem_univ i))).1, v, hv, ?_⟩
  unfold TranslateFunctionalIntegral pj
  simp only [rightTranslate_prod_eq_act]
  simpa only [Finset.prod_map_toList] using hn

end GeneralLinearForms.Proofs₂.CommutingActionsContinuousFunctional
