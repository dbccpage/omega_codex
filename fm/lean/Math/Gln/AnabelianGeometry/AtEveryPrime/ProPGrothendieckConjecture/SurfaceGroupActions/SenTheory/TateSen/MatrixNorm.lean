import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.MatrixNorm
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

theorem tx_of_tm_atEveryPrime : TMAtEveryPrime → TateSenMatricesAtEveryPrime := by
  intro tm p _ G A _ _ _ _ _ _ κ χ k e H 𝒩 δ n u hp h d0 hd hu hc hn
  obtain ⟨d, θ, Θ, h1, h2, h3, h4⟩ := tm p hp G (Mx (Fin n) A) (Mx.one_le h.one) (Mx.iso h.iso) κ χ k e H 𝒩 δ u (Mx.ts h) hd hu (Mx.cn h.bas hc) fun s => (Mx.le_iff _ d0).2 (hn s)
  exact ⟨d, θ, Θ, h1, fun i j => ⟨(Mx.ent _ i j).trans h2, (Mx.ent _ i j).trans h3, (Mx.ent _ i j).trans h4⟩⟩

end ProPGrothendieck.SenTheoryCharts
