import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.Uniqueness
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.PointClass
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section U5Dv
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {Ω κ : Type} [Field Ω] [Field κ]

theorem exists_algebraic_norm_sub_lt₂ (b : ConstantFieldWithResidueMap l Ω κ) (z : ℂ_[l]) {δ : ℝ} (hδ : 0 < δ) : ∃ w : Ω, ‖z - b.j w‖ < δ := by
  obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl l)).exists_dist_lt z hδ
  have halg : IsAlgebraic ℚ_[l] ((y : ℂ_[l])) := by
    rw [PadicComplex.coe_eq]; exact (Algebra.IsAlgebraic.isAlgebraic y).algebraMap
  obtain ⟨w, hw⟩ := (b.ok.2.2.2 _).2 halg
  exact ⟨w, by rw [hw, ← dist_eq_norm]; exact hy⟩

theorem pointClass_sub_mem_of_norm_sub_le (hN1 : N1) (S : Sv P r) (j : Fin (r + 1)) {z w : ℂ_[l]} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) {δ : ℝ}
    (hzw : ‖z - w‖ ≤ δ) : S.C.toCe.cl (S.C.pt j z) - S.C.toCe.cl (S.C.pt j w) ∈ S.C.toCe.G δ := by
  have hu := principalUnit_point_of_norm_lt_one S.C.toLr j hw
  obtain ⟨v, hv1, huv, -, -⟩ := (hN1 S.K S.C.toCe).1 _ hu
  have hvle : ∀ d m, ‖S.C.co v d m‖ ≤ 1 := fun d m => by
    have e : S.C.co v d m = S.C.co 1 d m + S.C.co (v - 1) d m := by rw [map_sub]; simp
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [laurentCoeff_one₂]; split_ifs <;> simp
    · exact (norm_laurentCoeff_le₂ S.C.toLr _ d m).trans (hv1.trans hu.le)
  set x := S.C.pt j z * v with hx
  have hdiff : x - 1 = (S.C.pt j z - S.C.pt j w) * v := by rw [hx, sub_mul, huv]
  have hco : ∀ d n, S.C.co (S.C.pt j z - S.C.pt j w) d n = if d = j ∧ n = -1 then w - z else 0 := by
    intro d n
    simp only [Lr.pt, map_sub, Pi.sub_apply, sub_sub_sub_cancel_left]
    rw [laurentCoeff_of_single_neg_one, laurentCoeff_of_single_neg_one]
    by_cases hd : d = j <;> by_cases hn : n = -1 <;> simp [hd, hn]
  have hxle : ‖x - 1‖ ≤ ‖z - w‖ := by
    rw [hdiff]
    refine norm_le_of_laurentCoeff_le S.C.toLr (norm_nonneg _) (fun d n => ?_)
    rw [co_mul_fin S.C.toLr v d {-1} (fun i hi => by rw [hco, if_neg (fun h => Finset.notMem_singleton.1 hi h.2)]) n]
    simp only [Finset.sum_singleton, hco]
    split_ifs with h
    · rw [norm_mul, norm_sub_rev]
      exact mul_le_of_le_one_right (norm_nonneg _) (hvle _ _)
    · simp
  have hzw1 : ‖z - w‖ < 1 := lt_of_le_of_lt (by
    have := IsUltrametricDist.norm_add_le_max z (-w); rwa [← sub_eq_add_neg, norm_neg] at this) (max_lt hz hw)
  have hxU : U1 x := lt_of_le_of_lt hxle hzw1
  have hxu : x * S.C.pt j w = S.C.pt j z := by rw [hx, mul_assoc, mul_comm v, huv, mul_one]
  have h1 := congrArg S.C.toCe.cl hxu
  rw [unitClass_mul S.C.toCe (principalUnit_isUnit S.C.toCe hxU) (principalUnit_isUnit S.C.toCe hu)] at h1
  rw [← h1, add_sub_cancel_right]
  exact AddSubgroup.subset_closure ⟨x, ⟨hxU, hxle.trans hzw⟩, rfl⟩

end U5Dv

section U5Dv2
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {Ω κ : Type} [Field Ω] [Field κ]

theorem exists_algebraic_divisor_sub_mem (hW1 : W1) (hN1 : N1) (S : Sv P r) (b : ConstantFieldWithResidueMap l Ω κ) {g : S.C.toCe.Q} (hg : g ∈ S.C.toCe.G 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ sd : Fin (r + 1) × Ω →₀ ℤ, (∀ q ∈ sd.support, ‖b.j q.2‖ < 1) ∧
      g - sd.sum (fun q m => m • S.C.toCe.cl (S.C.pt q.1 (b.j q.2))) ∈ S.C.toCe.G δ := by
  obtain ⟨s0, hs0, hg0⟩ := exists_dv_eq_of_mem_G_one hW1 hN1 g hg
  have hε : 0 < min δ 1 := lt_min hδ one_pos
  choose W hW using fun z : ℂ_[l] => exists_algebraic_norm_sub_lt₂ b z hε
  have hWn : ∀ z : ℂ_[l], ‖z‖ < 1 → ‖b.j (W z)‖ < 1 := fun z hz => by
    have h1 := IsUltrametricDist.norm_add_le_max z (b.j (W z) - z)
    rw [add_sub_cancel, norm_sub_rev] at h1
    exact lt_of_le_of_lt h1 (max_lt hz (lt_of_lt_of_le (hW z) (min_le_right _ _)))
  refine ⟨s0.mapDomain (fun q => (q.1, W q.2)), fun q hq => ?_, ?_⟩
  · obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
    exact hWn _ (hs0 q0 hq0)
  · have hz0 : ∀ q : Fin (r + 1) × Ω, (0 : ℤ) • S.C.toCe.cl (S.C.pt q.1 (b.j q.2)) = 0 := fun q => zero_smul ℤ _
    have ha0 : ∀ (q : Fin (r + 1) × Ω) (m1 m2 : ℤ), (m1 + m2) • S.C.toCe.cl (S.C.pt q.1 (b.j q.2)) =
        m1 • S.C.toCe.cl (S.C.pt q.1 (b.j q.2)) + m2 • S.C.toCe.cl (S.C.pt q.1 (b.j q.2)) :=
      fun q m1 m2 => add_smul m1 m2 _
    rw [Finsupp.sum_mapDomain_index hz0 ha0, ← hg0, Sv.dv,
      Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
    refine AddSubgroup.sum_mem _ (fun q hq => ?_)
    rw [← zsmul_sub]
    refine AddSubgroup.zsmul_mem _ (pointClass_sub_mem_of_norm_sub_le hN1 S q.1 (hs0 q hq) (hWn _ (hs0 q hq)) ?_) _
    exact (hW q.2).le.trans (min_le_left _ _)

end U5Dv2
end PadicSections.G.LocalCurveModels
