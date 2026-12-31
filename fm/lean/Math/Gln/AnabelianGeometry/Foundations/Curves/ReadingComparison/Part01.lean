import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXsD
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C)
def discClassSum (s : Fin (r + 1) × Ω →₀ ℤ) : Pic Ω F := s.sum fun q m => m • df (X.Q q.1 q.2) (X.Q q.1 0)
theorem comparison_d_gen (j : Fin (r + 1)) (z : Ω) (hz : ‖b.j z‖ < 1) : df (X.Q j z) (X.Q j 0) ∈ M.SameDiscClasses := by
  rw [X.cls.2]; exact AddSubgroup.subset_closure ⟨j, z, hz, rfl⟩
theorem discClassSum_mem (s : Fin (r + 1) × Ω →₀ ℤ) (hs : ∀ q ∈ s.support, ‖b.j q.2‖ < 1) : discClassSum X s ∈ M.SameDiscClasses :=
  AddSubgroup.sum_mem _ fun q hq => AddSubgroup.zsmul_mem _ (comparison_d_gen X q.1 q.2 (hs q hq)) _
theorem comparison_d_rep (y : Pic Ω F) (hy : y ∈ M.SameDiscClasses) : ∃ s : Fin (r + 1) × Ω →₀ ℤ, (∀ q ∈ s.support, ‖b.j q.2‖ < 1) ∧ y = discClassSum X s := by
  rw [X.cls.2] at hy
  induction hy using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, z, hz, rfl⟩ := hx
    refine ⟨Finsupp.single (j, z) 1, fun q hq => ?_, ?_⟩
    · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hq
      split_ifs at hq with h
      · rw [← h]; exact hz
      · exact absurd rfl hq
    · rw [discClassSum, Finsupp.sum_single_index (by simp), one_smul]
  | zero => exact ⟨0, by simp, by simp [discClassSum]⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨s', hs', rfl⟩ := hy
    refine ⟨s + s', fun q hq => ?_, ?_⟩
    · rcases Finset.mem_union.mp (Finsupp.support_add hq) with h | h
      · exact hs q h
      · exact hs' q h
    · rw [discClassSum, discClassSum, discClassSum, Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_smul _ _ _)]
  | neg x _ hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    refine ⟨-s, fun q hq => hs q (by rwa [Finsupp.support_neg] at hq), ?_⟩
    rw [discClassSum, discClassSum]
    simp only [Finsupp.sum, Finsupp.support_neg, Finsupp.neg_apply, neg_smul, Finset.sum_neg_distrib]
theorem io_discClassSum_eq_dv (s : Fin (r + 1) × Ω →₀ ℤ) (hs : ∀ q ∈ s.support, ‖b.j q.2‖ < 1) :
    X.io ⟨discClassSum X s, discClassSum_mem X s hs⟩ = S.dv (s.mapDomain fun q => (q.1, b.j q.2)) := by
  have e : (⟨discClassSum X s, discClassSum_mem X s hs⟩ : M.SameDiscClasses) =
      ∑ q ∈ s.support.attach, s q.1 • (⟨df (X.Q q.1.1 q.1.2) (X.Q q.1.1 0), comparison_d_gen X _ _ (hs q.1 q.2)⟩ : M.SameDiscClasses) := by
    apply Subtype.ext
    simp only [AddSubgroup.val_finsetSum, AddSubgroup.coe_zsmul]
    rw [Finset.sum_attach s.support (fun q => s q • df (X.Q q.1 q.2) (X.Q q.1 0))]
    rfl
  rw [e, map_sum]
  simp only [map_zsmul]
  have key := Finsupp.sum_mapDomain_index (f := fun q : Fin (r + 1) × Ω => (q.1, b.j q.2)) (s := s)
    (h := fun q m => m • S.C.toCe.cl (S.C.pt q.1 q.2)) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  rw [Sv.dv]
  erw [key]
  rw [Finsupp.sum, ← Finset.sum_attach s.support]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [(X.pt q.1.1 q.1.2 (hs q.1 q.2)).2.2.2]
end PXsD
end PadicSections.G.LocalCurveModels
