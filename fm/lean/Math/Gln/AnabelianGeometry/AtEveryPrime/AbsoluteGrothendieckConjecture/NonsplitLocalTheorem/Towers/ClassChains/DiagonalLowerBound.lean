import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.DiagonalLowerBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.LevelZero
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.Decomposition
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.RamifiedPlacesFinite


section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Bp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Dc AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Nl AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cl
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem norm_E_diag_lower_bound_atEveryPrime (hI : InAtEveryPrime p) {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) :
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

theorem levelCurveFormBound_of_limitPoint_atEveryPrime (hI : InAtEveryPrime p) (hyy : LimitPointPropertiesAtEveryPrime p) (hqw : TowerStabiliserGroupAtEveryPrime p) : Rm.LevelCurveFormBound₂AtEveryPrime p := by
  classical
  intro X A hG
  choose cx hcx using hI.x2
  choose s hs using fun (M0 : L0.ModAtEveryPrime X) (z0 : PtAtEveryPrime M0) => norm_E_diag_lower_bound_atEveryPrime hI z0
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
  obtain ⟨𝒴, hY, -⟩ := (weightZeroOneDecomposition_of_In_atEveryPrime hI).1 X _ (Φ.z (l + 1)) (Φ.full _) |>.2.1 (Φ.C 0) fun j => τ' (f (l + 1) j)
  have e1 := (hPP (l + 1)).2 𝒴 hY lam ⟨_, Xx.zc_comp_isHom_mem_HC_atEveryPrime hlam⟩ hlam (fun _ => rfl) a
  rw [weight_one_lift_apply_eq_atEveryPrime hY _ la hla] at e1
  have b1 := hcx (Φ.M l).R _ _ _ 1 (Φ.k l) (Φ.z 0).G (Φ.z 0).G (Function.Embedding.refl _) (RingHom.id _) id W W' W'
    (fun δ => (Φ.M l).ab (q δ)) (fun δ => ![lam (q δ)]) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    w2 w3.le (w5 _ _ (genusZero_isHom_ab_coord_atEveryPrime _)) (fun σ h σ' h' => by
      rw [w4 σ h σ' h', mod_ab_mul_of_mem_atEveryPrime _ ((w1 σ).1 h).2 ((w1 σ').1 h').2])
    (fun σ => by rw [v1, id, w1, (Φ.s l).hV, and_assoc]) le_rfl v2
    (by rw [Subgroup.relIndex_self]; exact (one_le_two.trans ((hI.ex.2.2.2 X).2.2 _).1))
    (v5 1 (fun v => ![lam v]) fun i => by simpa using hlam) (fun σ h σ' h' => by
      rw [v4 σ h σ' h', hlam.2 _ ((v1 σ).1 h).2 _ ((v1 σ').1 h').2]
      simp) 0 a
  have b2 : ‖(Φ.z 0).G.hy (fun δ => ![lam (q δ)]) 0 a‖ ≤ _ := b1
  rw [e1, norm_mul, norm_neg] at b2
  have b3 := hs _ (Φ.z 0) _ (levelClasses_x0_atEveryPrime Φ x) a hx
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

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Bp

end
