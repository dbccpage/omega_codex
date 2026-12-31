import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Clusters.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ClosedGroupSteps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.L0 (val onZ Hol FunAuxiliaryStatement)
noncomputable section

theorem sc_ker {K : Type} [Field K] {R : ℕ} (S : Set (Fin R → K)) : ∃ L : Matrix (Fin R) (Fin R) K,
    ∀ (CC : Type) [Field CC] (io : K →+* CC) (v : Fin R → CC), (L.map io).mulVec v = 0 ↔
      v ∈ Submodule.span CC ((fun (u : Fin R → K) (r : Fin R) => io (u r)) '' S) := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Submodule.span K S).subtype
    (Submodule.ker_subtype _)
  set Q : Matrix (Fin R) (Fin R) K := LinearMap.toMatrix' ((Submodule.span K S).subtype ∘ₗ g) with hQ
  have hQv : ∀ u, Q.mulVec u = (g u : Fin R → K) := fun u => by
    rw [hQ, LinearMap.toMatrix'_mulVec]; rfl
  refine ⟨1 - Q, fun CC _ io v => ?_⟩
  have hm : (1 - Q).map io = 1 - Q.map io := by
    rw [Matrix.map_sub _ (map_sub io), Matrix.map_one _ (map_zero io) (map_one io)]
  have hmap : ∀ u : Fin R → K, (Q.map io).mulVec (fun r => io (u r)) = fun r => io (Q.mulVec u r) := fun u => by
    funext r
    simp [Matrix.mulVec, dotProduct]
  rw [hm, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  constructor
  · intro hv
    have hin : ∀ u ∈ Submodule.span K S, (fun r => io (u r)) ∈
        Submodule.span CC ((fun (u : Fin R → K) (r : Fin R) => io (u r)) '' S) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu => exact Submodule.subset_span ⟨u, hu, rfl⟩
      | zero =>
        simp only [Pi.zero_apply, map_zero]
        exact Submodule.zero_mem _
      | add u w _ _ h1 h2 =>
        simp only [Pi.add_apply, map_add]
        exact Submodule.add_mem _ h1 h2
      | smul c u _ h1 =>
        simp only [Pi.smul_apply, smul_eq_mul, map_mul]
        exact Submodule.smul_mem _ (io c) h1
    have e : (Q.map io).mulVec v = ∑ j, v j • fun r => io (Q.mulVec (Pi.single j 1) r) := by
      funext r
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm, Pi.single_apply]
    rw [hv, e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hin _ (by rw [hQv]; exact (g _).2))
  · intro hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨u, hu, rfl⟩ := hu
      have h1 := congrArg Subtype.val (LinearMap.congr_fun hg ⟨u, Submodule.subset_span hu⟩)
      rw [hmap, hQv]
      exact congrArg (fun (t : Fin R → K) (r : Fin R) => io (t r)) h1.symm
    | zero => rw [Matrix.mulVec_zero]
    | add u w _ _ h1 h2 => rw [Matrix.mulVec_add, ← h1, ← h2]
    | smul c u _ h1 => rw [Matrix.mulVec_smul, ← h1]

variable (p : ℕ) [Fact p.Prime]

theorem cusp_values_eq_matrix_kernel_of_classes (hF : FunAuxiliaryStatement p) (hC : Up.L0.ClassesOfPoint p) : ExistsCuspKernelMatrix₂ p := by
  intro X M
  obtain ⟨L, hL⟩ := sc_ker ((fun (y : X.P.F) (r : Fin M.FreeModuleRank) =>
    GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff (M.D y r))) '' (Up.L0.Rad X.P.x : Set X.P.F))
  have hK : KernelSpannedByCuspValues₂ p M L := fun CC _ io v => by rw [hL, Set.image_image]
  refine ⟨L, hK, fun z x => ?_⟩
  have hlin := (hC X.P M.up z.up).2.2.1
  have hv : ∀ g, val z.β 1 (onZ z.G.io z.β g) = z.G.io (GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff g)) := fun g => by
    rw [← AbsoluteGrothendieck.W71.Ch.onZ_const (io := z.G.io) (β := z.β) g]
    exact (hF z.G.CC z.G.io M.h z.β z.G.io_norm hlin).2.2.2.2.1 _ (Up.W72.Fox.holomorphic_restriction_iwasawa p hF z.up hlin g)
  unfold Pt.ConstantCoeffKernelModCusps ClosedEigensectionsKilledAtZero
  congr 1
  ext w
  refine and_congr_right fun _ => ?_
  rw [hK z.G.CC z.G.io]
  unfold Pt.Cv
  simp only [hv]
  rfl

theorem cusp_values_eq_matrix_kernel : ExistsCuspKernelMatrix₂ p := cusp_values_eq_matrix_kernel_of_classes p (AbsoluteGrothendieck.W71.discFunctionProperties_holds₃ p) (Up.markedGroups_classesOfPoint p)

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ClosedGroupSteps
