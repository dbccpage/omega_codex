import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.ProcyclicStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.DiagonalCoordinateBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.ClusterShift
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.IndexLowerBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.FormNormBound


section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Ee
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Dc AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Nl AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem form_baseIndex_eq_level_zero_atEveryPrime (a : Φ.J 0) : ∀ l, ∀ v ∈ Φ.V l,
    form ((Φ.z l).c (Φ.ι0 l a)) ((Φ.M l).ab v) = form ((Φ.z 0).c a) ((Φ.M 0).ab v)
  | 0, _, _ => rfl
  | l + 1, v, hv => by
    rw [← form_baseIndex_eq_level_zero_atEveryPrime a l v (stepChain_levelGroup_succ_le_atEveryPrime _ l hv), (Φ.s l).hπ v hv]
    exact (Φ.s l).hc _ _

theorem norm_coeff_baseIndex_le₂_atEveryPrime (a : Φ.J 0) (l : ℕ) (i : Fin (Φ.M l).h) : ‖(Φ.z l).c (Φ.ι0 l a) i‖ ≤ ‖(Φ.z 0).c‖ := by
  obtain ⟨v, hv, e⟩ := genusZero_exists_mem_ab_eq_atEveryPrime (Φ.M l) (Pi.single i 1)
  rw [← form_single_one₇ ((Φ.z l).c _), ← e, form_baseIndex_eq_level_zero_atEveryPrime Φ a l v hv]
  exact (norm_form_le_norm_coeff _ _).trans (norm_le_pi_norm _ a)

theorem weight_one_lift_conj_invariant₄_atEveryPrime (hI : InAtEveryPrime p) (l : ℕ) (y : Φ.J l → Φ.C 0) (𝒴 : ContinuousPadicComplexHoms p (Φ.V l) →ₗ[ℂ_[p]] Φ.C 0) (h : IsEvAtEveryPrime (Φ.z l) y 𝒴)
    (s : X.F) (hs : s ∈ Φ.V 0) (hy : Φ.nF l s y = y) (φ φ' : ContinuousPadicComplexHoms p (Φ.V l))
    (hφ : ∀ u u' : Φ.V l, (u' : X.F) = s * u * s⁻¹ → (φ' : Φ.V l → ℂ_[p]) u = (φ : Φ.V l → ℂ_[p]) u') :
    𝒴 φ' = 𝒴 φ := by
  have hN := Φ.N_eq l _ ((inl_mem_baseGroup_iff₂_atEveryPrime _ s).2 hs)
  simp only [conjAction_inl_atEveryPrime, galoisPart_inl₄_atEveryPrime, chi_one_eq_one, one_mul, padicAbsGalois_one_smul] at hN
  have hc : ∀ u ∈ Φ.V l, s * u * s⁻¹ ∈ Φ.V l := fun u hu => (hN u hu).1
  obtain ⟨la, hla⟩ := ((weightZeroOneDecomposition_of_inputs₂_atEveryPrime hI).1 X _ (Φ.z l) (Φ.full l)).1 φ φ.2
  have hsp : ∀ ψ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ (Φ.V l) 0),
      (fun u : Φ.V l => ψ ⟨s * u * s⁻¹, hc u u.2⟩) ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ (Φ.V l) 0) := fun ψ hψ => by
    induction hψ using Submodule.span_induction with
    | mem ψ hψ => exact Submodule.subset_span (conj_mem_weight_space_atEveryPrime X (Φ.M l).ex.1 s hc hψ)
    | zero => exact Submodule.zero_mem _
    | add f g _ _ a b => exact Submodule.add_mem _ a b
    | smul r f _ a => exact Submodule.smul_mem _ r a
  rw [Bp.weight_one_lift_apply_eq_atEveryPrime h φ la hla, Bp.weight_one_lift_apply_eq_atEveryPrime h φ' (la ᵥ* Φ.N l (CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl s)) ?_]
  · conv_rhs => rw [← hy]
    simp only [ap, ScAtEveryPrime.nF, ScAtEveryPrime.nv, vecMul, mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
      Matrix.map_apply, mul_assoc]
    exact Finset.sum_comm
  · convert hsp _ hla using 2 with u
    rw [hφ u ⟨_, hc u u.2⟩ rfl]
    simp only [(hN u u.2).2]
    simp only [vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

theorem relIndex_stabiliser_le_pow_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) :
    ∃ c : (M0 : L0.ModAtEveryPrime X) → PtAtEveryPrime M0 → L0.ModAtEveryPrime X → ℝ, ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0) (l : ℕ), ∀ y ∈ Φ.VisiblePointLimits₂ a (l + 1),
      ((Φ.V (l + 1)).relIndex (levelPointStabiliser₃AtEveryPrime Φ hNL (l + 1) y l) : ℝ) ≤
        (p : ℝ) ^ (2 * (Φ.k l : ℝ) + c (Φ.M 0) (Φ.z 0) (Φ.M l)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  choose c hc using fun M : L0.ModAtEveryPrime X => norm_eval_form_le_div_relIndex_atEveryPrime hI M
  choose s hs using fun (M0 : L0.ModAtEveryPrime X) (z0 : PtAtEveryPrime M0) => Bp.norm_eta_diagonal_lower_bound_atEveryPrime hI z0
  choose t ht using fun (M0 : L0.ModAtEveryPrime X) (z0 : PtAtEveryPrime M0) =>
    ((tendsto_rpow_atTop_of_base_gt_one _ hp1).eventually_ge_atTop ‖z0.c‖).exists
  refine ⟨fun M0 z0 M => t M0 z0 + c M + cHAtEveryPrime M + s M0 z0, fun Φ a l y ⟨hy1, x, _, hx⟩ => ?_⟩
  obtain ⟨𝒴, hY, -⟩ := ((weightZeroOneDecomposition_of_inputs₂_atEveryPrime hI).1 X _ (Φ.z (l + 1)) (Φ.full _)).2.1 (Φ.C 0) y
  have hE := (((hB0 X A Φ).1 (l + 1) x).2.2.1 a y hx hy1).1
  have hE2 : (p : ℝ) ^ (-s _ (Φ.z 0)) ≤ ‖Φ.EtaCoordinateLevelZero (Φ.ancestorZero (l + 1) x) a a‖ := hs _ (Φ.z 0) _ (Cl.level_zero_rep_levelClasses_atEveryPrime Φ _) a hE
  have key := hc (Φ.M l) (Φ.full l) (Φ.k l) (Φ.M (l + 1)) (Φ.full _) (Φ.s l).hV (levelPointStabiliser₃AtEveryPrime Φ hNL (l + 1) y l)
    (levelGroup_le_levelPointStabiliser_atEveryPrime Φ hNL (Nat.le_succ l) y) (levelPointStabiliser_le₃_atEveryPrime Φ hNL _ _ _) _ (Φ.z 0).G 𝒴 hY.1
    (fun u hu φ φ' h => weight_one_lift_conj_invariant₄_atEveryPrime Φ hI (l + 1) y 𝒴 hY u (levelGroup_le_zero_atEveryPrime Φ hNL l hu.1) hu.2 φ φ' h)
    ((p : ℝ) ^ ((Φ.k l : ℝ) + cHAtEveryPrime (Φ.M l) + s _ (Φ.z 0))) (by positivity) (fun i φ hφ => by
      have h1 := ((hB0 X A Φ).2.2.1 l x).2.2 a y 𝒴 hx hy1 hY i φ hφ a
      rw [norm_mul] at h1
      have h2 := (mul_le_mul_of_nonneg_right hE2 (norm_nonneg (𝒴 φ))).trans h1
      rw [Real.rpow_neg hp0.le, inv_mul_le_iff₀ (by positivity)] at h2
      rwa [Real.rpow_add hp0, mul_comm])
    ((Φ.z l).c (Φ.ι0 l a)) ((p : ℝ) ^ t _ (Φ.z 0)) (by positivity) (fun i => (norm_coeff_baseIndex_le₂_atEveryPrime Φ a l i).trans (ht _ _))
    ⟨_, ((Φ.z (l + 1)).c_wt (Φ.ι0 (l + 1) a)).choose_spec.2.2.1⟩ fun v =>
      (form_baseIndex_eq_level_zero_atEveryPrime Φ a (l + 1) v v.2).trans (form_baseIndex_eq_level_zero_atEveryPrime Φ a l v (stepChain_levelGroup_succ_le_atEveryPrime _ l v.2)).symm
  rw [hY.2 (Φ.ι0 (l + 1) a) _ fun _ => rfl, hy1, norm_one, ← mul_div_assoc, ← Real.rpow_add hp0,
    ← Real.rpow_add hp0] at key
  rcases (Nat.cast_nonneg (α := ℝ) ((Φ.V (l + 1)).relIndex (levelPointStabiliser₃AtEveryPrime Φ hNL (l + 1) y l))).eq_or_lt with h | h
  · rw [← h]; positivity
  · rw [one_le_div h] at key
    exact key.trans_eq (congrArg _ (by ring))

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Ee

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Ee
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Dc AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Nl AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn

theorem limitSubgroupInProcyclic_of_cocycle_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hF : ApproximantFamilyExistsAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) : Cn.limitSubgroupInProcyclicAtEveryPrime p hNL := by
  intro X A _
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc⟩ := relIndex_stabiliser_le_pow_atEveryPrime hI hNL hB0 X A
  refine ⟨fun M0 z0 M => 4 * M.V.relIndex M0.V + ⌈c M0 z0 M⌉₊ + 1, fun Φ hB a y hy => ?_⟩
  by_contra hn
  obtain ⟨c', i, h⟩ := pow_le_relIndex_levelGroup_succ_atEveryPrime hI hNL hF Φ _ (isClosed_chainStabiliser₄_atEveryPrime Φ hNL y) hn fun v hv => ((mem_chainStabiliser₃_atEveryPrime Φ hNL y v).1 hv).1
  obtain ⟨l, hl1, hl2⟩ : ∃ l, i ≤ l ∧ 3 * c' ≤ l := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have h1 : 4 * (Φ.V l).relIndex (Φ.V 0) + ⌈c (Φ.M 0) (Φ.z 0) (Φ.M l)⌉₊ + 1 ≤ Φ.k l := hB l
  have h2 : l ≤ (Φ.V l).relIndex (Φ.V 0) := (hNL X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h3 := h l hl1 (levelPointStabiliser₃AtEveryPrime Φ hNL (l + 1) (y (l + 1)) l) (fun h0 => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      ((relIndex_levelGroup_succ_atEveryPrime Φ.toScAtEveryPrime l).symm.trans (Subgroup.relIndex_eq_zero_of_le_right (levelPointStabiliser_le₃_atEveryPrime Φ hNL _ _ _) h0)))
    (fun v hv hv' => ⟨hv', ((mem_chainStabiliser₃_atEveryPrime Φ hNL y v).1 hv).2 _⟩) (Φ.k l - c' - (Φ.V l).relIndex (Φ.V 0)) (by omega)
  have h4 := hc Φ a l _ (hy (l + 1)).1
  have h5 := (Nat.cast_le (α := ℝ).2 h3).trans h4
  rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff hp1] at h5
  have h6 := h5.trans (add_le_add_right (Nat.le_ceil _) _)
  have h7 : 3 * (Φ.k l - c' - (Φ.V l).relIndex (Φ.V 0)) ≤ 2 * Φ.k l + ⌈c (Φ.M 0) (Φ.z 0) (Φ.M l)⌉₊ := by
    exact_mod_cast h6
  omega

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Ee

end
