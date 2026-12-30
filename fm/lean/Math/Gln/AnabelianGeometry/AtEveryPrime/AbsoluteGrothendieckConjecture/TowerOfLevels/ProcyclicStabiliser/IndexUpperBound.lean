import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ProcyclicStabiliser.IndexUpperBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.CoordinateLowerBound.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.CongruentCosets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ProcyclicStabiliser.FormBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ProcyclicStabiliser.ConjugationWeight


namespace AbsoluteGrothendieck.LevelTower.Ee
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Cn
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem form_base_index_level_eq_atEveryPrime (a : Φ.J 0) : ∀ l, ∀ v ∈ Φ.V l,
    form ((Φ.z l).c (Φ.ι0 l a)) ((Φ.M l).ab v) = form ((Φ.z 0).c a) ((Φ.M 0).ab v)
  | 0, _, _ => rfl
  | l + 1, v, hv => by
    rw [← form_base_index_level_eq_atEveryPrime a l v (levelSubgroup_succ_le₄_atEveryPrime _ l hv), (Φ.s l).hπ v hv]
    exact (Φ.s l).hc _ _

theorem norm_level_coeff_le_base_atEveryPrime (a : Φ.J 0) (l : ℕ) (i : Fin (Φ.M l).h) : ‖(Φ.z l).c (Φ.ι0 l a) i‖ ≤ ‖(Φ.z 0).c‖ := by
  obtain ⟨v, hv, e⟩ := genusZero_exists_mem_ab_eq_atEveryPrime (Φ.M l) (Pi.single i 1)
  rw [← form_single_one₇ ((Φ.z l).c _), ← e, form_base_index_level_eq_atEveryPrime Φ a l v hv]
  exact (norm_form_le_norm_coeff _ _).trans (norm_le_pi_norm _ a)

theorem weight_one_lift_conj_invariant₆_atEveryPrime (hI : InAtEveryPrime p) (l : ℕ) (y : Φ.J l → Φ.C 0) (𝒴 : ContinuousPadicComplexHoms p (Φ.V l) →ₗ[ℂ_[p]] Φ.C 0) (h : IsEvAtEveryPrime (Φ.z l) y 𝒴)
    (s : X.F) (hs : s ∈ Φ.V 0) (hy : Φ.nF l s y = y) (φ φ' : ContinuousPadicComplexHoms p (Φ.V l))
    (hφ : ∀ u u' : Φ.V l, (u' : X.F) = s * u * s⁻¹ → (φ' : Φ.V l → ℂ_[p]) u = (φ : Φ.V l → ℂ_[p]) u') :
    𝒴 φ' = 𝒴 φ := by
  have hN := Φ.N_eq l _ ((inl_mem_E0_iff_mem_levelSubgroup_zero₂_atEveryPrime _ s).2 hs)
  simp only [cj_inl_eq_conj₂_atEveryPrime, gl_inl_eq_one₃_atEveryPrime, chi_one_eq_one, one_mul, padicAbsGalois_one_smul] at hN
  have hc : ∀ u ∈ Φ.V l, s * u * s⁻¹ ∈ Φ.V l := fun u hu => (hN u hu).1
  obtain ⟨la, hla⟩ := ((weightZeroOneDecomposition_holds₁₁_atEveryPrime hI).1 X _ (Φ.z l) (Φ.full l)).1 φ φ.2
  have hsp : ∀ ψ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ (Φ.V l) 0),
      (fun u : Φ.V l => ψ ⟨s * u * s⁻¹, hc u u.2⟩) ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ (Φ.V l) 0) := fun ψ hψ => by
    induction hψ using Submodule.span_induction with
    | mem ψ hψ => exact Submodule.subset_span (conj_mem_weight_space_atEveryPrime X (Φ.M l).ex.1 s hc hψ)
    | zero => exact Submodule.zero_mem _
    | add f g _ _ a b => exact Submodule.add_mem _ a b
    | smul r f _ a => exact Submodule.smul_mem _ r a
  rw [Bp.weight_one_lift_apply_eq_atEveryPrime h φ la hla, Bp.weight_one_lift_apply_eq_atEveryPrime h φ' (la ᵥ* Φ.N l (SemidirectProduct.inl s)) ?_]
  · conv_rhs => rw [← hy]
    simp only [ap, ScAtEveryPrime.nF, ScAtEveryPrime.nv, vecMul, mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
      Matrix.map_apply, mul_assoc]
    exact Finset.sum_comm
  · convert hsp _ hla using 2 with u
    rw [hφ u ⟨_, hc u u.2⟩ rfl]
    simp only [(hN u u.2).2]
    simp only [vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

theorem stabiliser_relIndex_upper_bound_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) :
    ∃ c : (M0 : L0.ModAtEveryPrime X) → PtAtEveryPrime M0 → L0.ModAtEveryPrime X → ℝ, ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0) (l : ℕ), ∀ y ∈ Φ.LimitsOfVisiblePoints a (l + 1),
      ((Φ.V (l + 1)).relIndex (pointStabiliserAtEveryPrime Φ hNL (l + 1) y l) : ℝ) ≤
        (p : ℝ) ^ (2 * (Φ.k l : ℝ) + c (Φ.M 0) (Φ.z 0) (Φ.M l)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  choose c hc using fun M : L0.ModAtEveryPrime X => norm_functional_form_le_div_relIndex_atEveryPrime hI M
  choose s hs using fun (M0 : L0.ModAtEveryPrime X) (z0 : PtAtEveryPrime M0) => Bp.eta_diagonal_norm_lower_bound_atEveryPrime hI z0
  choose t ht using fun (M0 : L0.ModAtEveryPrime X) (z0 : PtAtEveryPrime M0) =>
    ((tendsto_rpow_atTop_of_base_gt_one _ hp1).eventually_ge_atTop ‖z0.c‖).exists
  refine ⟨fun M0 z0 M => t M0 z0 + c M + cHAtEveryPrime M + s M0 z0, fun Φ a l y ⟨hy1, x, _, hx⟩ => ?_⟩
  obtain ⟨𝒴, hY, -⟩ := ((weightZeroOneDecomposition_holds₁₁_atEveryPrime hI).1 X _ (Φ.z (l + 1)) (Φ.full _)).2.1 (Φ.C 0) y
  have hE := (((hB0 X A Φ).1 (l + 1) x).2.2.1 a y hx hy1).1
  have hE2 : (p : ℝ) ^ (-s _ (Φ.z 0)) ≤ ‖Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero (l + 1) x) a a‖ := hs _ (Φ.z 0) _ (Cl.levelClassesAtPoint_level_zero_atEveryPrime Φ _) a hE
  have key := hc (Φ.M l) (Φ.full l) (Φ.k l) (Φ.M (l + 1)) (Φ.full _) (Φ.s l).hV (pointStabiliserAtEveryPrime Φ hNL (l + 1) y l)
    (level_le_pointStabiliser_atEveryPrime Φ hNL (Nat.le_succ l) y) (pointStabiliser_le_level_atEveryPrime Φ hNL _ _ _) _ (Φ.z 0).G 𝒴 hY.1
    (fun u hu φ φ' h => weight_one_lift_conj_invariant₆_atEveryPrime Φ hI (l + 1) y 𝒴 hY u (level_subgroup_le_zero_atEveryPrime Φ hNL l hu.1) hu.2 φ φ' h)
    ((p : ℝ) ^ ((Φ.k l : ℝ) + cHAtEveryPrime (Φ.M l) + s _ (Φ.z 0))) (by positivity) (fun i φ hφ => by
      have h1 := ((hB0 X A Φ).2.2.1 l x).2.2 a y 𝒴 hx hy1 hY i φ hφ a
      rw [norm_mul] at h1
      have h2 := (mul_le_mul_of_nonneg_right hE2 (norm_nonneg (𝒴 φ))).trans h1
      rw [Real.rpow_neg hp0.le, inv_mul_le_iff₀ (by positivity)] at h2
      rwa [Real.rpow_add hp0, mul_comm])
    ((Φ.z l).c (Φ.ι0 l a)) ((p : ℝ) ^ t _ (Φ.z 0)) (by positivity) (fun i => (norm_level_coeff_le_base_atEveryPrime Φ a l i).trans (ht _ _))
    ⟨_, ((Φ.z (l + 1)).c_wt (Φ.ι0 (l + 1) a)).choose_spec.2.2.1⟩ fun v =>
      (form_base_index_level_eq_atEveryPrime Φ a (l + 1) v v.2).trans (form_base_index_level_eq_atEveryPrime Φ a l v (levelSubgroup_succ_le₄_atEveryPrime _ l v.2)).symm
  rw [hY.2 (Φ.ι0 (l + 1) a) _ fun _ => rfl, hy1, norm_one, ← mul_div_assoc, ← Real.rpow_add hp0,
    ← Real.rpow_add hp0] at key
  rcases (Nat.cast_nonneg (α := ℝ) ((Φ.V (l + 1)).relIndex (pointStabiliserAtEveryPrime Φ hNL (l + 1) y l))).eq_or_lt with h | h
  · rw [← h]; positivity
  · rw [one_le_div h] at key
    exact key.trans_eq (congrArg _ (by ring))

end

end AbsoluteGrothendieck.LevelTower.Ee
