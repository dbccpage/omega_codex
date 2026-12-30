import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.MultiplierStatements
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Embeddings
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.MultiplierForm
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.AxSenTate

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open Filter Topology Weights

private theorem hasWeight_of_hasHodgeTateWeight {L : Type} [Field L] [NumberField L] {p a : ℕ}
    [Fact p.Prime] {δ : GaloisGroup L →ₜ* ℚ_[p]} {e : AlgebraicClosure L →+* PadicAlgCl p}
    (h : HasHodgeTateWeight δ ((algebraMap _ _).comp e) a) : DeRham.Multiplier.HasWeight δ e a := by
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨D, res, hres, -⟩ := DeRham.exists_decomposition e
  refine ⟨z, hz, (D.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : D)).ge (eventually_map.2 ?_)⟩
  filter_upwards [((map_continuous res).tendsto' 1 1 (map_one res)).eventually
    (eventually_comap.1 h)] with g hg σ hσ
  have hi := DeRham.isometry_localGroup (p := p)
  rw [DeRham.cyclotomic_eq hσ, Algebra.smul_def, Algebra.smul_def, map_pow]
  exact hg ⟨(σ, UniformSpace.Completion.mapRingEquiv g.1.toRingEquiv (hi g).continuous
    (hi g.1.symm).continuous), UniformSpace.Completion.continuous_map, fun y =>
      (UniformSpace.Completion.map_coe (hi g).uniformContinuous _).trans (congrArg _ (hσ y).symm)⟩
    (AlgEquiv.ext fun y => e.injective ((hσ y).trans (hres g y).symm))

theorem HasHodgeTateWeight.unique {L : Type} [Field L] [NumberField L] {p a b : ℕ} [Fact p.Prime]
    {δ : GaloisGroup L →ₜ* ℚ_[p]} {ι : AlgebraicClosure L →+* ℂ_[p]} (ha : HasHodgeTateWeight δ ι a)
    (hb : HasHodgeTateWeight δ ι b) : a = b := by
  obtain ⟨e, rfl⟩ := Embedding.exists_factorization ι
  exact (hasWeight_of_hasHodgeTateWeight ha).unique (DeRham.axSenTate p)
    (hasWeight_of_hasHodgeTateWeight hb)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
