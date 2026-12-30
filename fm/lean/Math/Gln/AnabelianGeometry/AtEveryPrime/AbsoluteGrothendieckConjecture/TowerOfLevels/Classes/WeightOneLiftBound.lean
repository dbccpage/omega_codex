import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.WeightOneLiftBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.ClassesAtPoint02

namespace AbsoluteGrothendieck.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

theorem cl_hom_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (i : Fin M.h) : IsHom p M.V fun y => M.ab y i := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.ex
  exact hP.2.2.1 i

theorem cl_coord_mem_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (i : Fin M.h) :
    (fun v : M.V => GaussFieldAbelConverse.zc p (M.ab v i)) ∈ ContinuousPadicComplexHoms p M.V := by
  show isContinuousHomToCp p M.V _
  refine ⟨zc_continuous.comp (continuousOn_iff_continuous_domRestrict.mp (cl_hom_atEveryPrime M i).1), fun u v => ?_⟩
  simp only [Subgroup.coe_mul, (cl_hom_atEveryPrime M i).2 _ u.2 _ v.2, map_add]

def cl_co_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (i : Fin M.h) : ContinuousPadicComplexHoms p M.V := ⟨_, cl_coord_mem_atEveryPrime M i⟩

theorem cl_co_sum_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (c : Fin M.h → ℂ_[p]) (v : M.V) :
    ((∑ i, c i • cl_co_atEveryPrime M i : ContinuousPadicComplexHoms p M.V) : M.V → ℂ_[p]) v = form c (M.ab v) := by
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, form]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem cl_ev_co_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {g : ℕ} (G : GaussField₂ p g) (L : Matrix (Fin M.h) (Fin (M.d + 1)) ℂ_[p])
    (hL : ∀ (η : Fin M.h → G.CC), (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight 0 c → G.frm c η = 0) →
      ∀ i, η i = ∑ j, G.io (L i j) * G.frm (z.c j) η)
    (y : Fin (M.d + 1) → G.CC) (𝒴 : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] G.CC) (hE : IsEvAtEveryPrime z y 𝒴) (i : Fin M.h) :
    𝒴 (cl_co_atEveryPrime M i) = ∑ j, G.io (L i j) * y j := by
  have hs : ∀ c : Fin M.h → ℂ_[p], G.frm c (fun i => 𝒴 (cl_co_atEveryPrime M i)) = 𝒴 (∑ i, c i • cl_co_atEveryPrime M i) := by
    intro c
    simp only [GaussField₂.frm, map_sum, map_smul, Algebra.smul_def]
    rfl
  have h1 := hL (fun i => 𝒴 (cl_co_atEveryPrime M i)) (fun c hc => by
    rw [hs]
    refine hE.1 _ ?_
    have : ((∑ i, c i • cl_co_atEveryPrime M i : ContinuousPadicComplexHoms p M.V) : M.V → ℂ_[p]) = fun v : M.V => form c (M.ab v) := funext (cl_co_sum_atEveryPrime M c)
    rw [this]; exact hc) i
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs, hE.2 j _ (cl_co_sum_atEveryPrime M (z.c j))]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem level_embedding_comp_scalar_inclusion_atEveryPrime : ∀ (l : ℕ) (c : ℂ_[p]), Φ.φ0 l ((Φ.z 0).G.io c) = (Φ.z l).G.io c
  | 0, _ => rfl
  | l + 1, c => by
    show (Φ.s l).φ (Φ.φ0 l ((Φ.z 0).G.io c)) = _
    rw [level_embedding_comp_scalar_inclusion_atEveryPrime l c, (Φ.s l).mapCompEmbedding]

theorem norm_weight_one_lift_le_atEveryPrime (hI : InAtEveryPrime p) (hD : WeightZeroOneDecompositionAtEveryPrime p) (l : ℕ) (x' : Φ.I (l + 1)) (a : Φ.J 0)
    (y : Φ.J (l + 1) → Φ.C 0) (𝒴 : ContinuousPadicComplexHoms p (Φ.V (l + 1)) →ₗ[ℂ_[p]] Φ.C 0) (hA : Φ.PointTendsToClass (l + 1) x' y)
    (hy : y (Φ.ι0 (l + 1) a) = 1) (hE : IsEvAtEveryPrime (Φ.z (l + 1)) y 𝒴) (i : Fin (Φ.M (l + 1)).h)
    (φ : ContinuousPadicComplexHoms p (Φ.V (l + 1))) (hφ : ∀ v : Φ.V (l + 1), (φ : Φ.V (l + 1) → ℂ_[p]) v = GaussFieldAbelConverse.zc p ((Φ.M (l + 1)).ab v i))
    (b : Φ.J 0) :
    ‖Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero (l + 1) x') a b * 𝒴 φ‖ ≤ (p : ℝ) ^ ((Φ.k l : ℝ) + cHAtEveryPrime (Φ.M l)) := by
  obtain ⟨-, -, L, hL⟩ := hD.1 X (Φ.M (l + 1)) (Φ.z (l + 1)) (Φ.full (l + 1))
  have hφc : φ = cl_co_atEveryPrime _ i := Subtype.ext (funext hφ)
  have h𝒴 : 𝒴 φ = ∑ j, (Φ.z 0).G.io (L i j) * y j := by
    rw [hφc]; exact cl_ev_co_atEveryPrime _ _ L (hL _ _) y 𝒴 hE i
  have hlim : Tendsto (fun t => ∑ j, (Φ.z (l + 1)).G.io (L i j) * Φ.Y (l + 1) x' t j b) NonprincipalUltrafilter
      (𝓝 (Φ.φ0 (l + 1) (Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero (l + 1) x') a b * 𝒴 φ))) := by
    have e : Φ.φ0 (l + 1) (Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero (l + 1) x') a b * 𝒴 φ) =
        ∑ j, (Φ.z (l + 1)).G.io (L i j) * Φ.φ0 (l + 1) (Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero (l + 1) x') a b * y j) := by
      rw [h𝒴, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, map_mul, level_embedding_comp_scalar_inclusion_atEveryPrime]; ring
    rw [e]
    exact tendsto_finsetSum _ fun j _ => (cl_atlim_atEveryPrime Φ (l + 1) x' a y hA hy j b).const_mul _
  have hev : ∀ᶠ t in NonprincipalUltrafilter, ‖∑ j, (Φ.z (l + 1)).G.io (L i j) * Φ.Y (l + 1) x' t j b‖ ≤
      (p : ℝ) ^ ((Φ.k l : ℝ) + cHAtEveryPrime (Φ.M l)) := by
    refine (cl_repCl_atEveryPrime Φ (l + 1)).mono fun t h => ?_
    have h1 := hL _ (Φ.z (l + 1)).G (fun i => (Φ.zt t (l + 1)).eta (Φ.rep (l + 1) x' t) i (Φ.ι0 (l + 1) b))
      (fun c hc => (hI.cl X _ (Φ.zt t (l + 1))).2.2.2.2.2.2.2.2 _ (h x') |>.2.2.1 c hc _) i
    have h2 := Φ.hi t l _ (h x') i (Φ.ι0 l b)
    have h3 : ∑ j, (Φ.z (l + 1)).G.io (L i j) * Φ.Y (l + 1) x' t j b =
        (Φ.zt t (l + 1)).eta (Φ.rep (l + 1) x' t) i (Φ.ι0 (l + 1) b) := h1.symm
    rw [h3]
    exact h2
  have h4 := le_of_tendsto hlim.norm hev
  rwa [cl_φ0_norm_atEveryPrime] at h4

end

end AbsoluteGrothendieck.LevelTower.Cl
