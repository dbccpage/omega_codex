import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.DiagonalCoordinateBound.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.LevelZero
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Ramification.FormBoundStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Equivariance.PeriodEquivariance


namespace AbsoluteGrothendieck.W77.DiagonalCoordinateBound₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.W77.FormDecomposition AbsoluteGrothendieck.W77.NormBoundLevels AbsoluteGrothendieck.W77.ClassesAtPoint
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem diagonal_coordinate_norm_lower_bound_atEveryPrime (hI : InAtEveryPrime p) {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) :
    ∃ s : ℝ, ∀ x, z.Cl x → ∀ a, z.E x a a ≠ 0 → (p : ℝ) ^ (-s) ≤ ‖z.E x a a‖ := by
  obtain ⟨XX, hX⟩ := (hI.cl X M z).2.2.2.1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h1 : ∀ u : XX × Fin (M.d + 1), ∀ᶠ s : ℝ in atTop, z.E u.1 u.2 u.2 ≠ 0 → (p : ℝ) ^ (-s) ≤ ‖z.E u.1 u.2 u.2‖ :=
    fun u => by
      by_cases h : z.E u.1 u.2 u.2 = 0
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact (((tendsto_rpow_atBot_of_base_gt_one _ hp1).comp tendsto_neg_atTop_atBot).eventually
          (ge_mem_nhds (norm_pos_iff.2 h))).mono fun _ h _ => h
  obtain ⟨s, hs⟩ := (eventually_all.2 h1).exists
  refine ⟨s, fun x hx a => ?_⟩
  obtain ⟨u, hu, e⟩ := hX.2.2 x hx
  have := hs (⟨u, hu⟩, a)
  simpa only [PtAtEveryPrime.E, (((hI.cl X M z).2.2.2.2.2.2.1 u).2.2.2.1 x e).2] using this

theorem eval_eq_of_sub_mem_span_weight_zero_atEveryPrime {M : L0.ModAtEveryPrime X} {z : PtAtEveryPrime M} {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {y : Fin (M.d + 1) → Ω}
    {𝒴 : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] Ω} (h : IsEvAtEveryPrime z y 𝒴) (φ : ContinuousPadicComplexHoms p M.V) (la : Fin (M.d + 1) → ℂ_[p])
    (hφ : (fun v : M.V => (φ : M.V → ℂ_[p]) v - ∑ j, la j * form (z.c j) (M.ab v)) ∈
      Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)) : 𝒴 φ = ap p la y := by
  have hsub : ∀ k, Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V k) ≤ ContinuousPadicComplexHoms p M.V := fun k =>
    Submodule.span_le.2 fun φ ⟨_, _, _, h⟩ => h.1
  have z0 : ∀ ψ (hψ : ψ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)), 𝒴 ⟨ψ, hsub 0 hψ⟩ = 0 := fun ψ hψ => by
    induction hψ using Submodule.span_induction with
    | mem ψ hψ => exact h.1 _ hψ
    | zero => exact map_zero 𝒴
    | add f g hf hg a b => exact (map_add 𝒴 ⟨f, hsub 0 hf⟩ ⟨g, hsub 0 hg⟩).trans (by rw [a, b, add_zero])
    | smul s f hf a => exact (map_smul 𝒴 s ⟨f, hsub 0 hf⟩).trans (by rw [a, smul_zero])
  let f : Fin (M.d + 1) → ContinuousPadicComplexHoms p M.V := fun j =>
    ⟨fun v => form (z.c j) (M.ab v), hsub 1 (Submodule.subset_span (z.c_wt j))⟩
  have e : φ = ⟨_, hsub 0 hφ⟩ + ∑ j, la j • f j := Subtype.ext (funext fun v => by simp [f])
  conv_lhs => rw [e, map_add, z0 _ hφ, zero_add, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, h.2 j (f j) fun _ => rfl, Algebra.smul_def]

theorem diagonal_coordinate_bound_atEveryPrime (hI : InAtEveryPrime p) (hyy : LimitPointPropertiesAtEveryPrime p) (hqw : TowerStabiliserGroupAtEveryPrime p) : TowerRamification.curvePointFormBoundAtEveryPrime p := by
  classical
  intro X A hG
  choose cx hcx using hI.x2
  choose s hs using fun (M0 : L0.ModAtEveryPrime X) (z0 : PtAtEveryPrime M0) => diagonal_coordinate_norm_lower_bound_atEveryPrime hI z0
  refine ⟨fun M0 z0 M => cx M.R + s M0 z0, fun Φ a T f τ hT hτ hP l lam la hlam hla => ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := (hyy X A hG Φ a (l + 1)).2 _ (hτ.2.2 (l + 1)).1
  have hap : ∀ {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] (j : Φ.J (l + 1)) (w : Φ.J (l + 1) → Ω),
      ap p (Pi.single j 1) w = w j := fun j w => by simp [ap, Pi.single_apply, apply_ite]
  obtain ⟨j0, hj0⟩ := h1.2.2.2.1
  have hgen := (hI.gen (Φ.C 0) _ _ h1.2.1.le ⟨Φ.ι0 _ j0, Φ.ι0 _ a, fun c hc => hj0 (by
    rw [(hτ.2.2 (l + 1)).1.1, div_one] at hc
    exact ((Φ.z 0).G.memIffMemRangeEmbedding _).2 ⟨c, hc.symm⟩)⟩).2.2
  have := hI.pl (Φ.C 0) _ _ (fun j => τ (f (l + 1) j)) (Φ.z 0).G (fun j => Pi.single (Φ.ι0 (l + 1) j) 1) la
    ((p : ℝ) ^ ((Φ.k l : ℝ) + (cx (Φ.M l).R + s (Φ.M 0) (Φ.z 0)))) h1.2.2.1
    (fun y hy h0 => h1.2.2.2.2.2.2 y ((hgen ℂ_[p] y).1.1 hy) fun j => (hap _ _).symm.trans (h0 j)) fun y hy h0 => ?_
  · simpa only [hap] using this
  simp only [hap] at h0 ⊢
  by_cases hy0 : y = 0
  · simp [hy0, ap]
  obtain ⟨τ', c, hτ', hc⟩ := (hqw X A hG Φ a T f τ hT hτ).2.2.2 (l + 1) y hy hy0 h0
  obtain ⟨-, ⟨q, hq⟩, hW, -⟩ := hqw X A hG Φ a T f τ' hT hτ'
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := hW q hq l
  obtain ⟨W', v1, v2, -, v4, v5⟩ := hW q hq (l + 1)
  obtain ⟨-, x, hx, hPP⟩ := hP τ' q hτ' hq
  obtain ⟨𝒴, hY, -⟩ := (weightZeroOneDecomposition_of_in₂_atEveryPrime hI).1 X _ (Φ.z (l + 1)) (Φ.full _) |>.2.1 (Φ.C 0) fun j => τ' (f (l + 1) j)
  have e1 := (hPP (l + 1)).2 𝒴 hY lam ⟨_, PeriodEquivariance.zc_comp_mem_HC₂_atEveryPrime hlam⟩ hlam (fun _ => rfl) a
  rw [eval_eq_of_sub_mem_span_weight_zero_atEveryPrime hY _ la hla] at e1
  have b1 := hcx (Φ.M l).R _ _ _ 1 (Φ.k l) (Φ.z 0).G (Φ.z 0).G (Function.Embedding.refl _) (RingHom.id _) id W W' W'
    (fun δ => (Φ.M l).ab (q δ)) (fun δ => ![lam (q δ)]) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    w2 w3.le (w5 _ _ (isHom_ab_coord₉_atEveryPrime _)) (fun σ h σ' h' => by
      rw [w4 σ h σ' h', ab_mul₂_atEveryPrime _ ((w1 σ).1 h).2 ((w1 σ').1 h').2])
    (fun σ => by rw [v1, id, w1, (Φ.s l).hV, and_assoc]) le_rfl v2
    (by rw [Subgroup.relIndex_self]; exact (one_le_two.trans ((hI.ex.2.2.2 X).2.2 _).1))
    (v5 1 (fun v => ![lam v]) fun i => by simpa using hlam) (fun σ h σ' h' => by
      rw [v4 σ h σ' h', hlam.2 _ ((v1 σ).1 h).2 _ ((v1 σ').1 h').2]
      simp) 0 a
  have b2 : ‖(Φ.z 0).G.hy (fun δ => ![lam (q δ)]) 0 a‖ ≤ _ := b1
  rw [e1, norm_mul, norm_neg] at b2
  have b3 := hs _ (Φ.z 0) _ (classesAtPoint_level_zero_atEveryPrime Φ x) a hx
  have b4 : ‖ap p la fun j => τ' (f (l + 1) j)‖ ≤ (p : ℝ) ^ ((Φ.k l : ℝ) + (cx (Φ.M l).R + s (Φ.M 0) (Φ.z 0))) := by
    have b5 := (mul_le_mul_of_nonneg_right b3 (norm_nonneg _)).trans b2
    rw [← le_div_iff₀' (Real.rpow_pos_of_pos hp0 _), ← Real.rpow_sub hp0] at b5
    refine b5.trans_eq (congrArg _ ?_)
    ring
  have e2 : ap p la y = c * ap p la fun j => τ' (f (l + 1) j) := by
    simp only [ap, hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have b6 := norm_le_pi_norm (fun j => y (Φ.ι0 (l + 1) j)) a
  have e3 : τ' (f (l + 1) (Φ.ι0 (l + 1) a)) = 1 := (hτ'.2.2 (l + 1)).1.1
  simp only [hc (Φ.ι0 (l + 1) a), e3, mul_one] at b6
  rw [e2, norm_mul, mul_comm]
  exact mul_le_mul b4 b6 (norm_nonneg _) (by positivity)

end

end AbsoluteGrothendieck.W77.DiagonalCoordinateBound₂
