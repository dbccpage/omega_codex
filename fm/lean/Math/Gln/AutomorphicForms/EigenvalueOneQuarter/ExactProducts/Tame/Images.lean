import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.Defs

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {K V ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]
  {L : V → Loc K}

theorem near_img {C r : ℝ} {A : LatticeTuple L κ} (hA : A ∈ Near L C fun _ => r) {t : Matrix ρ κ (𝓞 K)}
    (ht : t.mulVec.Surjective) :
    (fun v => img (t.map (L v).σ) (A v)) ∈ Near L C fun j => t.rowNorm j * r := by
  refine map_mem_closure (f := fun (A : LatticeTuple L κ) v => img (t.map (L v).σ) (A v)) ?_ hA ?_
  · exact continuous_pi fun v =>
      (LipschitzWith.mk_one (dist_img_le (t.map (L v).σ))).continuous.comp (continuous_apply v)
  · rintro A ⟨w, h, hr, eq⟩
    have onto (e y) : ∃ x, w.eqn *ᵥ x = e ∧ (t * w.out) *ᵥ x = y := by
      obtain ⟨z, rfl⟩ := ht y
      obtain ⟨x, hx, rfl⟩ := w.onto e z
      exact ⟨x, hx, (mulVec_mulVec ..).symm⟩
    refine ⟨⟨w.label, w.eqn, t * w.out, onto⟩, h,
      fun j => (t.rowNorm_mul_le hr j).trans_eq (Finset.sum_mul ..).symm, fun v => ?_⟩
    refine Sub.ext fun y => ?_
    simp only [eq, mem_img (Matrix.mulVec_surjective_map (L v).σ ht), mem_lat, Matrix.map_mul,
      onTuples_mul]
    constructor
    · rintro ⟨_, ⟨x, hx, zero, rfl⟩, rfl⟩
      exact ⟨x, hx, zero, rfl⟩
    · rintro ⟨x, hx, zero, rfl⟩
      exact ⟨_, ⟨x, hx, zero, rfl⟩, rfl⟩

end ExactProducts
