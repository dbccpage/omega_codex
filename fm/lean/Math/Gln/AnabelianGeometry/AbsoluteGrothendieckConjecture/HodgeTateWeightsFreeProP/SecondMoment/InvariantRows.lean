import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.InertiaAction

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Claim AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B Filter Topology Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem norm_le_vectorSupNorm {R : ℕ} (y : Fin R → ℂ_[p]) (i : Fin R) : ‖y i‖ ≤ vectorSupNorm p y := by
  unfold vectorSupNorm
  exact le_ciSup (f := fun i => ‖y i‖) (Finite.bddAbove_range _) i

theorem vnorm_le_sum {R : ℕ} (y : Fin R → ℂ_[p]) : vectorSupNorm p y ≤ ∑ i, ‖y i‖ := by
  unfold vectorSupNorm
  exact Real.iSup_le (fun i => Finset.single_le_sum (fun j _ => norm_nonneg (y j))
    (Finset.mem_univ i)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem vnorm_nonneg {R : ℕ} (y : Fin R → ℂ_[p]) : 0 ≤ vectorSupNorm p y := by
  unfold vectorSupNorm
  exact Real.iSup_nonneg fun i => norm_nonneg _

theorem vnorm_tendsto {R : ℕ} {α : Type} {l : Filter α} {X : α → Fin R → ℂ_[p]}
    {w : Fin R → ℂ_[p]} (h : Tendsto X l (𝓝 w)) :
    Tendsto (fun σ => vectorSupNorm p (fun i => X σ i - w i)) l (𝓝 0) := by
  have h2 : Tendsto (fun σ => ∑ i, ‖X σ i - w i‖) l (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin R))
      (fun i _ => tendsto_iff_norm_sub_tendsto_zero.1 ((tendsto_pi_nhds.1 h) i))
    simpa using this
  exact squeeze_zero (fun σ => vnorm_nonneg p _) (fun σ => vnorm_le_sum p _) h2

theorem norm_dotProduct_le_sum_mul_vectorSupNorm {R : ℕ} (e y : Fin R → ℂ_[p]) :
    ‖e ⬝ᵥ y‖ ≤ (∑ i, ‖e i‖) * vectorSupNorm p y := by
  unfold dotProduct
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_vectorSupNorm p y i) (norm_nonneg _)

theorem hasSenDerivAt_mulVec_of_equivariant {R R' : ℕ} {H H' : Subgroup (padicInertiaSubgroup p)}
    (hH' : IsOpen (H' : Set (padicInertiaSubgroup p)))
    {V : padicInertiaSubgroup p → Fin R → Fin R → ℂ_[p]} {V' : padicInertiaSubgroup p → Fin R' → Fin R' → ℂ_[p]}
    (L : Matrix (Fin R') (Fin R) ℂ_[p])
    (hL : ∀ σ ∈ H ⊓ H', ∀ v : Fin R → ℂ_[p],
      L *ᵥ semilinearMatrixAction p V σ v = semilinearMatrixAction p V' σ (L *ᵥ v))
    {v w : Fin R → ℂ_[p]} (hD : hasSenDerivAt p H V v w) :
    hasSenDerivAt p (H ⊓ H') V' (L *ᵥ v) (L *ᵥ w) := by
  obtain ⟨-, Hv, hHvo, hHvH, hfix, hlim⟩ := hD
  refine ⟨c0_fin _, Hv ⊓ H', hHvo.inter hH', inf_le_inf_right _ hHvH, ?_, ?_⟩
  · intro σ hσ h1
    rw [← hL σ ⟨hHvH hσ.1, hσ.2⟩, hfix σ hσ.1 h1]
  · set S' : Set (padicInertiaSubgroup p) := {σ | σ ∈ Hv ⊓ H' ∧ inertiaCyclotomicChar p σ ≠ 1}
    have t1 : Tendsto (fun σ => fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ v i - v i))
        (𝓝[S'] 1) (𝓝 w) :=
      tendsto_of_vnorm (hlim.mono_left (nhdsWithin_mono _ fun σ h => ⟨h.1.1, h.2⟩))
    have hc : Continuous fun y : Fin R → ℂ_[p] => L *ᵥ y :=
      continuous_const.matrix_mulVec continuous_id
    have t2 := (hc.tendsto w).comp t1
    refine (vnorm_tendsto p t2).congr' ?_
    refine eventually_nhdsWithin_of_forall fun σ hσ => ?_
    simp only [Function.comp]
    congr 1
    funext i
    congr 1
    set c := (cyclotomicCharCp p σ - 1)⁻¹
    have e : (fun i => c * (semilinearMatrixAction p V σ v i - v i)) = c • (semilinearMatrixAction p V σ v - v) := by
      funext i; simp [smul_eq_mul]
    rw [e, Matrix.mulVec_smul, Matrix.mulVec_sub, hL σ ⟨hHvH hσ.1.1, hσ.1.2⟩]
    simp [smul_eq_mul]

theorem eq_zero_of_dotProduct_hasSenDerivAt_eq_zero {R : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {V : padicInertiaSubgroup p → Fin R → Fin R → ℂ_[p]}
    {Th : Fin R → Fin R → ℂ_[p]} (hDer : isSenDerivMatrix p H V Th) (r : Fin R → ℂ_[p])
    (hr : ∀ u w, hasSenDerivAt p H V u w → r ⬝ᵥ u = 0) : r = 0 := by
  classical
  funext j
  set M := ∑ i, ‖r i‖ with hMdef
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have key : ∀ ε : ℝ, 0 < ε → ‖r j‖ ≤ M * ε := by
    intro ε hε
    obtain ⟨m, a, u, hu, hlt⟩ := hDer.2 (Pi.single j 1) (c0_fin _) ε hε
    have h0 : r ⬝ᵥ (∑ l, a l • u l) = 0 := by
      rw [dotProduct_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      obtain ⟨w, hw⟩ := (hu l).2
      rw [dotProduct_smul, hr _ _ hw, smul_zero]
    have h1 : r j = r ⬝ᵥ (Pi.single j 1 - ∑ l, a l • u l) := by
      rw [dotProduct_sub, h0, sub_zero, dotProduct_single, mul_one]
    rw [h1]
    exact (norm_dotProduct_le_sum_mul_vectorSupNorm p r _).trans (mul_le_mul_of_nonneg_left hlt.le hM)
  have h0 : ‖r j‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have h3 := key (‖r j‖ / (M + 1)) (by positivity)
    have h2 : M * (‖r j‖ / (M + 1)) < ‖r j‖ := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  simpa using norm_le_zero_iff.1 h0

theorem pairing_semilinearMatrixAction_of_invariant {R : ℕ} {V : padicInertiaSubgroup p → Fin R → Fin R → ℂ_[p]} (σ : padicInertiaSubgroup p)
    (e : Fin R → ℂ_[p]) (he1 : Matrix.vecMul e (Matrix.of (V σ)) = e) (he2 : ∀ j, σ • e j = e j)
    (v : Fin R → ℂ_[p]) : e ⬝ᵥ semilinearMatrixAction p V σ v = σ • (e ⬝ᵥ v) := by
  rw [semilinearMatrixAction_eq_mulVec, dotProduct_mulVec, he1]
  unfold dotProduct
  rw [padicInertia_smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [padicInertia_smul_mul, he2 j]

theorem row_fixed (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) {R : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    {V : padicInertiaSubgroup p → Fin R → Fin R → ℂ_[p]} (e : Fin R → ℂ_[p])
    (he : ∀ σ ∈ H, Matrix.vecMul e (Matrix.of (V σ)) = e ∧ ∀ j, σ • e j = e j)
    {v w : Fin R → ℂ_[p]} (hD : hasSenDerivAt p H V v w) : e ⬝ᵥ w = 0 := by
  obtain ⟨-, Hv, hHvo, hHvH, hfix, hlim⟩ := hD
  have hpair : ∀ σ ∈ Hv, e ⬝ᵥ semilinearMatrixAction p V σ v = σ • (e ⬝ᵥ v) := fun σ hσ =>
    pairing_semilinearMatrixAction_of_invariant p σ e (he σ (hHvH hσ)).1 (he σ (hHvH hσ)).2 v
  refine hD0 Hv (e ⬝ᵥ v) (e ⬝ᵥ w) hHvo ?_ ?_
  · intro σ hσ h1
    rw [← hpair σ hσ, hfix σ hσ (Units.val_eq_one.mp h1)]
  · have hset : {σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1} = {σ | σ ∈ Hv ∧ inertiaCyclotomicChar p σ ≠ 1} := by
      ext σ
      simp only [Set.mem_ofPred_eq, inertiaCyclotomicCharVal_ne_one_iff]
    rw [hset]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using hlim.const_mul (∑ i, ‖e i‖))
    refine eventually_nhdsWithin_of_forall fun σ hσ => ?_
    rw [iota_chi, ← hpair σ hσ.1]
    refine le_of_eq_of_le ?_ (norm_dotProduct_le_sum_mul_vectorSupNorm p e _)
    congr 1
    simp only [dotProduct]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
