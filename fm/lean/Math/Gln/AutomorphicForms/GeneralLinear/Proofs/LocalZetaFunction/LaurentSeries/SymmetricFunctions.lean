import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixCoefficientConjugation
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.SpinorDefinitions GeneralLinearForms.RankinSelbergDefinitions

theorem esymm_map_conj₂ (a : Multiset ℂ) (i : ℕ) : (a.map fun z => conj z).esymm i = conj (a.esymm i) := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_map, Multiset.map_map, map_multiset_sum, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun s _ => by simp only [Function.comp]; rw [map_multiset_prod]
theorem fs {ι : Sort*} (f : ι → ℂ) : ∑ᶠ i, conj (f i) = conj (∑ᶠ i, f i) :=
  ((starRingEnd ℂ).toAddMonoidHom.map_finsum_of_injective (starRingEnd ℂ).injective f).symm
theorem fsm {ι : Type} (s : Set ι) (f : ι → ℂ) : ∑ᶠ i ∈ s, conj (f i) = conj (∑ᶠ i ∈ s, f i) := by
  rw [← fs]; exact finsum_congr fun i => fs _

theorem main : MatrixCoefficientConjugate := by
  intro k _ _ _ n S M g F h
  refine ⟨⟨continuous_conj.comp h.bc.1, ?_⟩, ?_, fun z => ?_, fun y x hy => congrArg conj (h.lev y x hy), fun v hv => ?_⟩
  · obtain ⟨C, hC⟩ := h.bc.2
    exact ⟨C, fun x => by rw [Complex.norm_conj]; exact hC x⟩
  · intro h0; exact h.one ((map_eq_zero _).1 h0)
  · obtain ⟨c, hc⟩ := h.cen z
    exact ⟨conj c, fun x => by rw [hc, map_mul]⟩
  · obtain ⟨ϖ, ω, hϖ, ⟨⟨s1, s2⟩, z2, z3⟩, hFa⟩ := h.loc v hv
    refine ⟨ϖ, fun y => conj (ω y), hϖ, ⟨⟨fun x hx y => congrArg conj (s1 x hx y), fun i hi y => ?_⟩, fun x hx y => congrArg conj (z2 x hx y), by show conj (ω 1) = 1; rw [z3, map_one]⟩, fun x y hx => by show conj (F _) = conj (F _) * conj (ω _); rw [hFa x y hx, map_mul]⟩
    have := congrArg conj (s2 i hi y)
    rw [fsm, this, esymm_map_conj₂]
    simp only [map_mul, map_pow, Complex.conj_ofReal]

end GeneralLinearForms.Proofs₂.MatrixCoefficientConjugation
