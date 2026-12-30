import Gln.ArtinConjecture.GaloisFields.LieTheory.ExteriorWeightSpace.TwoRhoAtRegularElement
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ExteriorPowerWeights
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam exteriorPower

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (e : Fin D.β ≃ PositiveRootIndex₂ D j) (t : T0 D)

theorem beta_pos : 0 < D.β := by
  unfold Datum.β
  have h1 : 0 < Fintype.card (NumberField.InfinitePlace D.K) := Fintype.card_pos
  have h7 : 7 ≤ D.N := B.h7
  have h2 : 0 < D.N * (D.N - 1) / 2 := by
    apply Nat.div_pos _ (by norm_num)
    have h8 : 6 ≤ D.N - 1 := by omega
    calc 2 ≤ 7 * 6 := by norm_num
      _ ≤ D.N * (D.N - 1) := Nat.mul_le_mul h7 h8
  exact Nat.mul_pos h1 h2

theorem kappa_ne : (∏ m, positiveRootWeight D j (fun _ => d0 D) (e m)) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun m _ => mul_ne_zero (d0_ne D _) (inv_ne_zero (d0_ne D _))

set_option maxHeartbeats 800000 in
theorem S_le : S D j e t ≤ Submodule.span ℂ {w0 D j e t} ⊔
    ⨆ μ, ⨆ (_ : μ ≠ ∏ m, positiveRootWeight D j (fun _ => d0 D) (e m)), Module.End.eigenspace (ExteriorPairMap D.β (adL D (k0 D))) μ := by
  apply Submodule.span_le.2
  rintro _ ⟨L, rfl⟩
  by_cases hL : L = []
  · subst hL; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  · apply Submodule.mem_sup_right
    have hμ : (L.map (loweringWeight D j (fun _ => d0 D))).prod * (∏ m, positiveRootWeight D j (fun _ => d0 D) (e m)) ≠
        ∏ m, positiveRootWeight D j (fun _ => d0 D) (e m) := by
      intro h
      apply prod_loweringWeight_ne D j L hL
      have hk := kappa_ne D j e
      calc (L.map (loweringWeight D j (fun _ => d0 D))).prod
          = (L.map (loweringWeight D j (fun _ => d0 D))).prod * (∏ m, positiveRootWeight D j (fun _ => d0 D) (e m)) /
              (∏ m, positiveRootWeight D j (fun _ => d0 D) (e m)) := by field_simp
        _ = 1 := by rw [h, div_self hk]
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hμ
      (Module.End.mem_eigenspace_iff.2 (W_DT_mono D j e t (k0 D) _ (isConjInvariantDiagonal_regularElement D) L)))

set_option maxHeartbeats 800000 in
theorem wt_main (v : WW D) (hv : v ∈ S D j e t)
    (hw : ExteriorPairMap D.β (adL D (k0 D)) v = (∏ m, positiveRootWeight D j (fun _ => d0 D) (e m)) • v) :
    ∃ c : ℂ, v = c • w0 D j e t := by
  obtain ⟨y0, hy0, y1, hy1, rfl⟩ := Submodule.mem_sup.1 (S_le D j e t hv)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy0
  refine ⟨c, ?_⟩
  have h0 := exteriorPairMap_highestVector_of_diagonal D j e t (k0 D) _ (isConjInvariantDiagonal_regularElement D)
  have hy1e : y1 ∈ Module.End.eigenspace (ExteriorPairMap D.β (adL D (k0 D))) (∏ m, positiveRootWeight D j (fun _ => d0 D) (e m)) := by
    rw [Module.End.mem_eigenspace_iff]
    rw [LinearMap.map_add, LinearMap.map_smul, h0, smul_add, smul_comm] at hw
    exact add_left_cancel hw
  have hd := iSupIndep_def.1 (Module.End.eigenspaces_iSupIndep (ExteriorPairMap D.β (adL D (k0 D))))
    (∏ m, positiveRootWeight D j (fun _ => d0 D) (e m))
  have hz : y1 = 0 := Submodule.disjoint_def.1 hd y1 hy1e hy1
  rw [hz, add_zero]

end ArtinGaloisProofs.ExteriorPowerWeights
