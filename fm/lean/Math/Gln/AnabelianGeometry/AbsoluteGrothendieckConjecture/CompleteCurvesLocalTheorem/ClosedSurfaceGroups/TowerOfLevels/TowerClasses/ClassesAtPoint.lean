import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.TowerClasses.UltrafilterLimits

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

theorem cl_atlim (l : ℕ) (x : Φ.I l) (a : Φ.J 0) (y : Φ.J l → Φ.C 0) (hA : Φ.PointTendsTo₃ l x y)
    (hy : y (Φ.ι0 l a) = 1) (j : Φ.J l) (b : Φ.J 0) :
    Tendsto (fun t => Φ.Y l x t j b) NonprincipalUltrafilter (𝓝 (Φ.φ0 l (Φ.LevelZeroEtaCoordinate (Φ.ancestorZero l x) a b * y j))) := by
  have h1 := hA b j (Φ.ι0 l a)
  rw [hy, map_one] at h1
  have h2 := (cl_lim Φ l x a b).mul_const (Φ.φ0 l (y j))
  have h3 := h1.add h2
  rw [zero_add, ← map_mul] at h3
  refine h3.congr fun t => ?_
  ring

theorem E_ancestorZero_eq_mul (l : ℕ) (x : Φ.I l) (a : Φ.J 0) (y : Φ.J l → Φ.C 0) (hA : Φ.PointTendsTo₃ l x y)
    (hy : y (Φ.ι0 l a) = 1) (j b : Φ.J 0) :
    Φ.LevelZeroEtaCoordinate (Φ.ancestorZero l x) j b = Φ.LevelZeroEtaCoordinate (Φ.ancestorZero l x) a b * y (Φ.ι0 l j) :=
  (Φ.φ0 l).injective (tendsto_nhds_unique (cl_lim Φ l x j b) (cl_atlim Φ l x a y hA hy (Φ.ι0 l j) b))

theorem cl_E_R1 (hI : In p) (x : Φ.I 0) : ∃ (r : Φ.C 0) (F : Φ.J 0 → Φ.C 0), r ≠ 0 ∧ F ≠ 0 ∧
    ∀ j k, Φ.LevelZeroEtaCoordinate x j k = r * F j * F k := by
  obtain ⟨⟨r, yv, hr, he⟩, -⟩ := hI.r1 X (Φ.M 0) (Φ.z 0) (Φ.full 0) Φ.lev0 _ (towerClassLimits_base_class Φ x)
  have hE : ∀ j k, Φ.LevelZeroEtaCoordinate x j k = r * (Φ.z 0).G.frm ((Φ.z 0).c j) yv * (Φ.z 0).G.frm ((Φ.z 0).c k) yv := by
    intro j k
    show (Φ.z 0).G.frm ((Φ.z 0).c j) (fun i => (Φ.z 0).eta (Φ.x0 x) i k) = _
    simp only [he]
    exact cl_frm_smul _ _ _ _ _
  refine ⟨r, _, hr, ?_, hE⟩
  intro h0
  apply eta_base_class_ne_zero Φ x
  funext i k
  rw [he]
  have : (Φ.z 0).G.frm ((Φ.z 0).c k) yv = 0 := congrFun h0 k
  rw [this, mul_zero]; rfl

theorem cl_Eaa (hI : In p) (l : ℕ) (x : Φ.I l) (a : Φ.J 0) (y : Φ.J l → Φ.C 0) (hA : Φ.PointTendsTo₃ l x y)
    (hy : y (Φ.ι0 l a) = 1) : Φ.LevelZeroEtaCoordinate (Φ.ancestorZero l x) a a ≠ 0 := by
  intro h0
  obtain ⟨r, F, hr, hF, hE⟩ := cl_E_R1 Φ hI (Φ.ancestorZero l x)
  have hFa : F a = 0 := by
    rw [hE] at h0
    have : r * (F a * F a) = 0 := by rw [← h0]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hr
    · exact mul_self_eq_zero.mp h
  apply hF
  funext j
  have h1 := E_ancestorZero_eq_mul Φ l x a y hA hy j j
  rw [hE, hE a j, hFa] at h1
  simp only [mul_zero, zero_mul] at h1
  have : r * (F j * F j) = 0 := by rw [← h1]; ring
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hr
  · exact mul_self_eq_zero.mp h

theorem cl_atuniq (hI : In p) (l : ℕ) (x : Φ.I l) (a : Φ.J 0) (y : Φ.J l → Φ.C 0) (hA : Φ.PointTendsTo₃ l x y)
    (hy : y (Φ.ι0 l a) = 1) (y' : Φ.J l → Φ.C 0) (hA' : Φ.PointTendsTo₃ l x y') (hy' : y' (Φ.ι0 l a) = 1) : y' = y := by
  funext j
  have h1 := (Φ.φ0 l).injective (tendsto_nhds_unique (cl_atlim Φ l x a y hA hy j a) (cl_atlim Φ l x a y' hA' hy' j a))
  exact (mul_left_cancel₀ (cl_Eaa Φ hI l x a y hA hy) h1).symm

theorem at_ancestorZero_of_at (l : ℕ) (x : Φ.I l) (a : Φ.J 0) (y : Φ.J l → Φ.C 0) (hA : Φ.PointTendsTo₃ l x y)
    (hy : y (Φ.ι0 l a) = 1) : Φ.PointTendsTo₃ 0 (Φ.ancestorZero l x) fun j => y (Φ.ι0 l j) := by
  intro b j j'
  simp only [tower_Y_level_zero, show Φ.φ0 0 = RingHom.id _ from rfl, RingHom.id_apply]
  have : Φ.LevelZeroEtaCoordinate (Φ.ancestorZero l x) j b * y (Φ.ι0 l j') - Φ.LevelZeroEtaCoordinate (Φ.ancestorZero l x) j' b * y (Φ.ι0 l j) = 0 := by
    rw [E_ancestorZero_eq_mul Φ l x a y hA hy j b, E_ancestorZero_eq_mul Φ l x a y hA hy j' b]; ring
  rw [this]
  exact tendsto_const_nhds

theorem cl_atpar (l : ℕ) (x' : Φ.I (l + 1)) (y' : Φ.J (l + 1) → Φ.C 0) (hA : Φ.PointTendsTo₃ (l + 1) x' y') :
    Φ.PointTendsTo₃ l (Φ.par l x') fun j => y' ((Φ.s l).ι j) := by
  intro b j j'
  have e : ∀ w, Φ.φ0 (l + 1) w = (Φ.s l).φ (Φ.φ0 l w) := fun _ => rfl
  have h1 := hA b ((Φ.s l).ι j) ((Φ.s l).ι j')
  have h2 := (cl_step Φ l x' j b).mul_const (Φ.φ0 (l + 1) (y' ((Φ.s l).ι j')))
  have h3 := (cl_step Φ l x' j' b).mul_const (Φ.φ0 (l + 1) (y' ((Φ.s l).ι j)))
  have h4 := (h1.sub h2).add h3
  have h5 : (0 : Φ.C (l + 1)) - 0 * Φ.φ0 (l + 1) (y' ((Φ.s l).ι j')) + 0 * Φ.φ0 (l + 1) (y' ((Φ.s l).ι j)) = 0 := by
    ring
  rw [h5] at h4
  rw [tendsto_zero_iff_norm_tendsto_zero] at h4 ⊢
  refine h4.congr fun t => ?_
  rw [← (Φ.s l).φ_norm]
  congr 1
  simp only [e, map_sub, map_mul]
  ring

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

theorem cl_hom {X : Ctx p} (M : Mod X) (i : Fin M.h) : IsHom p M.V fun y => M.ab y i := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := (exists_pair_foxDerivationMatrix₂ M)
  exact hP.2.2.1 i

theorem cl_coord_mem {X : Ctx p} (M : Mod X) (i : Fin M.h) :
    (fun v : M.V => GaussFieldAbelConverse.zc p (M.ab v i)) ∈ ContinuousPadicComplexHoms p M.V := by
  show isContinuousHomToCp p M.V _
  refine ⟨zc_continuous.comp (continuousOn_iff_continuous_domRestrict.mp (cl_hom M i).1), fun u v => ?_⟩
  simp only [Subgroup.coe_mul, (cl_hom M i).2 _ u.2 _ v.2, map_add]

def cl_co {X : Ctx p} (M : Mod X) (i : Fin M.h) : ContinuousPadicComplexHoms p M.V := ⟨_, cl_coord_mem M i⟩

theorem cl_co_sum {X : Ctx p} (M : Mod X) (c : Fin M.h → ℂ_[p]) (v : M.V) :
    ((∑ i, c i • cl_co M i : ContinuousPadicComplexHoms p M.V) : M.V → ℂ_[p]) v = form c (M.ab v) := by
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, form]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem cl_ev_co {X : Ctx p} {M : Mod X} (z : Pt M) {g : ℕ} (G : GaussField₂ p g) (L : Matrix (Fin M.h) (Fin (M.d + 1)) ℂ_[p])
    (hL : ∀ (η : Fin M.h → G.CC), (∀ c : Fin M.h → ℂ_[p], M.ClosedFormHasWeight 0 c → G.frm c η = 0) →
      ∀ i, η i = ∑ j, G.io (L i j) * G.frm (z.c j) η)
    (y : Fin (M.d + 1) → G.CC) (𝒴 : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] G.CC) (hE : IsEv z y 𝒴) (i : Fin M.h) :
    𝒴 (cl_co M i) = ∑ j, G.io (L i j) * y j := by
  have hs : ∀ c : Fin M.h → ℂ_[p], G.frm c (fun i => 𝒴 (cl_co M i)) = 𝒴 (∑ i, c i • cl_co M i) := by
    intro c
    simp only [GF.frm, map_sum, map_smul, Algebra.smul_def]
    rfl
  have h1 := hL (fun i => 𝒴 (cl_co M i)) (fun c hc => by
    rw [hs]
    refine hE.1 _ ?_
    have : ((∑ i, c i • cl_co M i : ContinuousPadicComplexHoms p M.V) : M.V → ℂ_[p]) = fun v : M.V => form c (M.ab v) := funext (cl_co_sum M c)
    rw [this]; exact hc) i
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs, hE.2 j _ (cl_co_sum M (z.c j))]

variable {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

theorem tower_embedding_const : ∀ (l : ℕ) (c : ℂ_[p]), Φ.φ0 l ((Φ.z 0).G.io c) = (Φ.z l).G.io c
  | 0, _ => rfl
  | l + 1, c => by
    show (Φ.s l).φ (Φ.φ0 l ((Φ.z 0).G.io c)) = _
    rw [tower_embedding_const l c, (Φ.s l).mapCompEmbedding]

theorem norm_E_ancestorZero_mul_le (hI : In p) (hD : WeightZeroOneDecomposition p) (l : ℕ) (x' : Φ.I (l + 1)) (a : Φ.J 0)
    (y : Φ.J (l + 1) → Φ.C 0) (𝒴 : ContinuousPadicComplexHoms p (Φ.V (l + 1)) →ₗ[ℂ_[p]] Φ.C 0) (hA : Φ.PointTendsTo₃ (l + 1) x' y)
    (hy : y (Φ.ι0 (l + 1) a) = 1) (hE : IsEv (Φ.z (l + 1)) y 𝒴) (i : Fin (Φ.M (l + 1)).h)
    (φ : ContinuousPadicComplexHoms p (Φ.V (l + 1))) (hφ : ∀ v : Φ.V (l + 1), (φ : Φ.V (l + 1) → ℂ_[p]) v = GaussFieldAbelConverse.zc p ((Φ.M (l + 1)).ab v i))
    (b : Φ.J 0) :
    ‖Φ.LevelZeroEtaCoordinate (Φ.ancestorZero (l + 1) x') a b * 𝒴 φ‖ ≤ (p : ℝ) ^ ((Φ.k l : ℝ) + cH (Φ.M l)) := by
  obtain ⟨-, -, L, hL⟩ := hD.1 X (Φ.M (l + 1)) (Φ.z (l + 1)) (Φ.full (l + 1))
  have hφc : φ = cl_co _ i := Subtype.ext (funext hφ)
  have h𝒴 : 𝒴 φ = ∑ j, (Φ.z 0).G.io (L i j) * y j := by
    rw [hφc]; exact cl_ev_co _ _ L (hL _ _) y 𝒴 hE i
  have hlim : Tendsto (fun t => ∑ j, (Φ.z (l + 1)).G.io (L i j) * Φ.Y (l + 1) x' t j b) NonprincipalUltrafilter
      (𝓝 (Φ.φ0 (l + 1) (Φ.LevelZeroEtaCoordinate (Φ.ancestorZero (l + 1) x') a b * 𝒴 φ))) := by
    have e : Φ.φ0 (l + 1) (Φ.LevelZeroEtaCoordinate (Φ.ancestorZero (l + 1) x') a b * 𝒴 φ) =
        ∑ j, (Φ.z (l + 1)).G.io (L i j) * Φ.φ0 (l + 1) (Φ.LevelZeroEtaCoordinate (Φ.ancestorZero (l + 1) x') a b * y j) := by
      rw [h𝒴, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, map_mul, tower_embedding_const]; ring
    rw [e]
    exact tendsto_finsetSum _ fun j _ => (cl_atlim Φ (l + 1) x' a y hA hy j b).const_mul _
  have hev : ∀ᶠ t in NonprincipalUltrafilter, ‖∑ j, (Φ.z (l + 1)).G.io (L i j) * Φ.Y (l + 1) x' t j b‖ ≤
      (p : ℝ) ^ ((Φ.k l : ℝ) + cH (Φ.M l)) := by
    refine (cl_repCl Φ (l + 1)).mono fun t h => ?_
    have h1 := hL _ (Φ.z (l + 1)).G (fun i => (Φ.zt t (l + 1)).eta (Φ.rep (l + 1) x' t) i (Φ.ι0 (l + 1) b))
      (fun c hc => (hI.cl X _ (Φ.zt t (l + 1))).2.2.2.2.2.2.2.2 _ (h x') |>.2.2.1 c hc _) i
    have h2 := Φ.hi t l _ (h x') i (Φ.ι0 l b)
    have h3 : ∑ j, (Φ.z (l + 1)).G.io (L i j) * Φ.Y (l + 1) x' t j b =
        (Φ.zt t (l + 1)).eta (Φ.rep (l + 1) x' t) i (Φ.ι0 (l + 1) b) := h1.symm
    rw [h3]
    exact h2
  have h4 := le_of_tendsto hlim.norm hev
  rwa [cl_φ0_norm] at h4

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cl_B0 (hI : In p) (hD : WeightZeroOneDecomposition p) : AncestorLimitsBaseLevel p := by
  intro X A Φ
  refine ⟨fun l x => ⟨fun a b => cl_lim Φ l x a b, cl_bdd Φ l x, fun a y hA hy =>
      ⟨cl_Eaa Φ hI l x a y hA hy, fun j b => cl_atlim Φ l x a y hA hy j b,
        fun y' hA' hy' => cl_atuniq Φ hI l x a y hA hy y' hA' hy', at_ancestorZero_of_at Φ l x a y hA hy⟩,
      tower_multiplicity_pos Φ l x, (cl_repCl Φ l).mono fun t h => h x, fun b => sum_multiplicity_children_eq₂ Φ hI.cl l x b⟩,
    fun l => cl_sum Φ hI.cl l,
    fun l x' => ⟨fun j b => cl_step Φ l x' j b, fun y' h => cl_atpar Φ l x' y' h,
      fun a y 𝒴 hA hy hE i φ hφ b => norm_E_ancestorZero_mul_le Φ hI hD l x' a y 𝒴 hA hy hE i φ hφ b⟩,
    cl_x0_inj Φ, reps_image_base_classes Φ, fun t => tower_point_level_zero Φ t,
    fun x => ⟨cl_m0 Φ x, fun t j b => tower_Y_level_zero Φ x t j b, fun y hy => tower_at_zero_iff Φ x y hy, fun a => tower_visible_zero_iff Φ x a⟩⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
end
