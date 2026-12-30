import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.FixerNormalSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.ContinuousHomomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main

namespace AbsoluteGrothendieck.W71.Pn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem theta_apply_mem_gaussField_FF {g : ℕ} (G : GaussField₂ p g) (j : Fin g) : G.θ j ∈ G.FF := by
  rw [← SetLike.mem_coe, G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))

theorem solution_io_mem_FF {g : ℕ} (G : GaussField₂ p g) (a : ℂ_[p]) : G.io a ∈ G.FF := by
  rw [← SetLike.mem_coe, G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inl ((G.memIffMemRangeEmbedding _).2 ⟨a, rfl⟩)))

theorem point_beta_mem_FF₃ {X : Ctx p} {M : Mod X} (z : Pt M) (a : M.B) : z.β a ∈ z.G.FF :=
  Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ (theta_apply_mem_gaussField_FF z.G j) (solution_io_mem_FF z.G _)

theorem beta_eq_coboundary_of_eta_annihilated {X : Ctx p} {M : Mod X} (z : Pt M) (κ : z.G.De → M.B) (u : Fin M.h → z.G.CC)
    (σ : z.G.De)
    (hE : ∀ i, z.G.zp (κ σ i) - ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) = σ.1 (u i) - u i)
    (h0 : ∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy κ i k) = 0) :
    z.β (κ σ) = σ.1 (∑ j, z.G.θ j * z.G.frm (z.c j) u) - ∑ j, z.G.θ j * z.G.frm (z.c j) u := by
  have hfix : ∀ a ∈ z.G.FF, σ.1 a = a := σ.2.2
  simp only [map_sum, map_mul, GaussField₂.frm, hfix _ (theta_apply_mem_gaussField_FF z.G _), hfix _ (solution_io_mem_FF z.G _)]
  have e1 : ∀ i, σ.1 (u i) = z.G.zp (κ σ i) - ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) + u i :=
    fun i => by rw [hE i]; ring
  simp only [e1]
  have key : ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) *
      ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) = 0 := by
    have : ∀ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) =
        ∑ k, z.G.θ k * z.G.zp (z.G.κ k σ) * (z.G.θ j * ∑ i, z.G.io (z.c j i) * z.G.hy κ i k) := by
      intro j
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum]
    have := h0 k
    simp only [GaussField₂.frm] at this
    rw [this, mul_zero]
  have hβ : z.β (κ σ) = ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * z.G.zp (κ σ i) := by
    unfold Pt.β form
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    rfl
  rw [hβ]
  have hR : ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * (z.G.zp (κ σ i) -
        ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) + u i) -
      ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * u i =
      ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * z.G.zp (κ σ i) -
      ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hR, key, sub_zero]

end
end AbsoluteGrothendieck.W71.Pn
