import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VectorBundleRank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SecondCohomology.WeilGroup
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {R : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]

theorem exists_kills_two (hp : p ≠ 2) {δ : Kˣ →ₜ* Rˣ} {f : R →+* ℂ_[p]} {η} (h : Spec f δ η) (l : IsLin p f) (o : AvoidsH2Collisions η) : ∃ g, f g ≠ 0 ∧
    ∀ c : weil K → weil K → Unit → Per p R, Continuous ↿c → (∀ u v w, c (u * v) w + c u v = tw (ofChar δ) u (c v w) + c u (v * w)) →
      ∃ b : weil K → Unit → Per p R, Continuous b ∧ ∀ u v, g • c u v = tw (ofChar δ) u (b v) - b (u * v) + b u := by
  obtain ⟨M, t, γ, Φ, I, J, fund, gen, two⟩ := BlockBundleRank.model_two hp δ
  obtain ⟨g, g1, g2⟩ := BlockBundleRank.exists_top M.e_e M.e_d
  obtain ⟨i, ne⟩ := g2 _ f ((BlockBundleRank.ranks hp t h).2.1 o)
  obtain ⟨X, e⟩ := g1 i
  exact ⟨g i, ne, fun c cc hc => Two.kills (c := c)
    (continuous_pi fun j => cc.comp (continuous_fst.prodMk (continuous_snd.prodMk (continuous_const (y := j))))) hc gen fund (two _ X e)⟩

end ArtinSoluble.L.Blk
