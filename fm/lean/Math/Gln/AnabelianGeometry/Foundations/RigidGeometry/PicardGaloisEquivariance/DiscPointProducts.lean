import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.DensityStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Twist
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DivisionOffDiscs.ExpansionMembership
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section Dc
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F}
  {C : PolarGapLaurentChart D ℂ_[l] K}

theorem exists_approx_norm_sub_le_and_norm_le (b : ConstantFieldWithResidueMap l Ω κ) (δ : ℝ) (hδ : 0 < δ) (c : ℂ_[l]) :
    ∃ w : Ω, ‖b.j w - c‖ ≤ δ ∧ ‖b.j w‖ ≤ ‖c‖ ∧ (c = 0 → b.j w = 0) := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc, hδ.le], by simp, fun _ => map_zero _⟩
  · have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
    obtain ⟨w, hw⟩ := Q.exists_embedding_norm_sub_lt b c (min δ ‖c‖) (lt_min hδ hc')
    refine ⟨w, hw.le.trans (min_le_left _ _), ?_, fun h => absurd h hc⟩
    have h1 : ‖b.j w - c‖ < ‖c‖ := hw.trans_le (min_le_right _ _)
    have h2 := IsUltrametricDist.norm_add_le_max (b.j w - c) c
    rw [sub_add_cancel] at h2
    exact h2.trans (max_le h1.le le_rfl)

theorem isUnit_prod_pt_and_exists_io_eq_cl {ι : Type} (hN1 : N1) (X : ModelInDiscsAtInfinity M τ C) (s : Finset ι) (j : ι → Fin (r + 1)) (y : ι → ℂ_[l])
    (hy : ∀ i ∈ s, ‖y i‖ < 1 ∧ ∃ w, b.j w = y i) :
    IsUnit (∏ i ∈ s, C.pt (j i) (y i)) ∧ ∃ x, ∃ h : x ∈ M.SameDiscClasses, X.io ⟨x, h⟩ = C.toCe.cl (∏ i ∈ s, C.pt (j i) (y i)) := by
  have hN := hN1 K C.toCe
  have hcl : ∀ u v : K, IsUnit u → IsUnit v → C.toCe.cl (u * v) = C.toCe.cl u + C.toCe.cl v :=
    fun u v hu hv => (hN.2.1 u v hu hv).1
  have hcl1 : C.toCe.cl (1 : K) = 0 := by
    have h := hcl 1 1 isUnit_one isUnit_one
    rw [mul_one] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hc := X.cls.2
  refine Finset.prod_induction _ (fun u => IsUnit u ∧ ∃ x, ∃ h : x ∈ M.SameDiscClasses, X.io ⟨x, h⟩ = C.toCe.cl u) ?_ ?_ ?_
  · rintro u v ⟨hu, x, hx, ex⟩ ⟨hv, x', hx', ex'⟩
    refine ⟨hu.mul hv, x + x', add_mem hx hx', ?_⟩
    rw [show (⟨x + x', add_mem hx hx'⟩ : M.SameDiscClasses) = ⟨x, hx⟩ + ⟨x', hx'⟩ from rfl, map_add, ex, ex', hcl _ _ hu hv]
  · exact ⟨isUnit_one, 0, zero_mem _, by rw [show (⟨0, zero_mem _⟩ : M.SameDiscClasses) = 0 from rfl, map_zero, hcl1]⟩
  · intro i hi
    obtain ⟨hy1, w, hw⟩ := hy i hi
    have hw1 : ‖b.j w‖ < 1 := by rw [hw]; exact hy1
    obtain ⟨v, -, hv, -⟩ := hN.1 _ (laurent_point_isOneUnit_of_norm_lt_one C.toLr (j i) (y i) hy1)
    have hmem : df (X.Q (j i) w) (X.Q (j i) 0) ∈ M.SameDiscClasses := hc ▸ AddSubgroup.subset_closure ⟨j i, w, hw1, rfl⟩
    refine ⟨isUnit_iff_exists_inv.2 ⟨v, hv⟩, _, hmem, ?_⟩
    rw [(X.pt (j i) w hw1).2.2.2 hmem, hw]
end Dc
end PadicSections.G.LocalCurveModels
