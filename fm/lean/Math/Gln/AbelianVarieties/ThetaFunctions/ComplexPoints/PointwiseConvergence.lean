import Mathlib

namespace Five.ComplexPointConvergence

variable {F R : Type} [Field F] [CommRing R] [Algebra F R] [Algebra F ℂ]

noncomputable scoped instance instTopologicalSpaceAlgHomComplex_abelianVarieties : TopologicalSpace (R →ₐ[F] ℂ) :=
  .induced (fun (w : R →ₐ[F] ℂ) (a : R) => w a) inferInstance

theorem emb : Topology.IsEmbedding fun (w : R →ₐ[F] ℂ) (a : R) => w a :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

theorem cont_ev (a : R) : Continuous fun w : R →ₐ[F] ℂ => w a :=
  (continuous_apply a).comp emb.continuous

theorem tendsto_iff {α : Type} {l : Filter α} {w : α → R →ₐ[F] ℂ} {o : R →ₐ[F] ℂ} :
    Filter.Tendsto w l (nhds o) ↔ ∀ a, Filter.Tendsto (fun t => w t a) l (nhds (o a)) :=
  emb.tendsto_nhds_iff.trans tendsto_pi_nhds

end Five.ComplexPointConvergence
