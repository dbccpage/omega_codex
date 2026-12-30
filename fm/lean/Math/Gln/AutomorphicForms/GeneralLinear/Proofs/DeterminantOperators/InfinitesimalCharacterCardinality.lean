import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.DerivativeLemmas

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfinitesimalCharacterCardinality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.WhittakerRays GeneralLinearForms.DeterminantOperators
open InfinitePlace

theorem card_inf {k : Type} [Field k] [NumberField k] {n : ℕ} (σ : k →+* ℂ) (φ : G k n → ℂ) (l : Multiset ℂ) (h : HasInfinitesimalCharacter σ φ l) : l.card = n := by
  rcases isReal_or_isComplex (mk σ) with hr | hr
  · exact (h.1 (Completion.ringEquivRealOfIsReal hr)).1
  · rcases embedding_mk_eq σ with he | he
    · exact (h.2 (Completion.ringEquivComplexOfIsComplex hr) (Completion.isometry_extensionEmbedding _).continuous
        (fun x => (Completion.extensionEmbedding_coe (mk σ) _).trans (by rw [he]; rfl))).1
    · refine (h.2 ((Completion.ringEquivComplexOfIsComplex hr).trans (starRingAut (R := ℂ)))
        (continuous_conj.comp (Completion.isometry_extensionEmbedding _).continuous) (fun x => ?_)).1
      have h1 : Completion.ringEquivComplexOfIsComplex hr (algebraMap k _ x) = (mk σ).embedding x :=
        Completion.extensionEmbedding_coe (mk σ) _
      rw [RingEquiv.trans_apply, h1, he]
      simp [ComplexEmbedding.conjugate_coe_eq]

end GeneralLinearForms.Proofs₂.InfinitesimalCharacterCardinality
