import Gln.GaussianModel.FiniteCovers.Assembly.GaloisNumberFieldEmbedding

namespace FiniteCoverTheory.Forms

theorem frobenius_exists : Statement.FrobeniusExists := fun F _ _ v => by
  obtain ⟨k, _, ⟨e⟩⟩ := Join.exists_subfield F
  obtain ⟨g, h⟩ := Join.exists_identifies e
  obtain ⟨σ, frob⟩ : ∃ σ, GaussianFoundations.SlidingFunctions.IsFrobAt (Join.under e v) σ := ⟨_, GaussianFoundations.SlidingFunctions.Systems.Ideals.isFrobAt_frobAt _⟩
  obtain ⟨𝔓, prime, above, eq⟩ := (h v (g.symm σ) v.asIdeal.absNorm).2 (by rwa [g.apply_symm_apply, ← Join.normOf_under e])
  exact ⟨𝔓, prime, above, _, eq⟩

end FiniteCoverTheory.Forms
