import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.ConnectionBound.Multiplication
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.ConnectionBound.ConnectionSections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.CharacterTwist

namespace AbsoluteGrothendieck.SenModuleBundle.Bd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenModuleBundle.IdempotentImage AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel
  AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Finset

noncomputable section

open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

section Snorm

variable (S : W4Base p Cp G)

theorem snorm_sub {n : ℕ} {x y : S.Ainf} (hx : x ∈ S.A n ⊤) (hy : y ∈ S.A n ⊤) :
    S.snorm (x - y) ≤ max (S.snorm x) (S.snorm y) := by
  rw [sub_eq_add_neg]
  have h := snorm_add_le S (A_le_R0 S n hx) (A_le_R0 S n (neg_mem hy))
  rwa [snorm_neg] at h

theorem gauss_C_eq_norm₂ (c : Cp) : S.gauss (C c) = ‖c‖ :=
  (tateGaussNormBasic_thm (C' := Cp) (g := S.g) S.rad (aedeca_rad_pos S)).2.2.1 c

theorem snorm_monoC (c : Cp) : S.snorm (S.mono 0 (C c)) ≤ ‖c‖ := by
  have h := snorm_sum_mono_le S {0} (fun _ => C c) (fun _ _ => C_mem_restricted_top S c)
    (norm_nonneg c) (fun _ _ => (gauss_C_eq_norm₂ S c).le)
  simpa using h

end Snorm

variable {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L)

section Jt

variable {n : ℕ} (hn : L.n0 ≤ n)
include hn

theorem jt_map_zero₂ : Y.jt n 0 = 0 := by
  have h := Y.jt_C n hn 0
  rw [map_zero] at h
  rw [h]
  exact groupRingMonomial_zero S 0

theorem jt_map_neg {f : S.PS} (hf : f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    Y.jt n (-f) = -Y.jt n f := by
  have h := Y.jt_add n hn f hf (-f) (neg_mem hf)
  rw [add_neg_cancel, jt_map_zero₂ Y hn] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem jt_map_sub {f g : S.PS} (hf : f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n))
    (hg : g ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) : Y.jt n (f - g) = Y.jt n f - Y.jt n g := by
  rw [sub_eq_add_neg, Y.jt_add n hn f hf (-g) (neg_mem hg), jt_map_neg Y hn hg, ← sub_eq_add_neg]

theorem jt_map_sum₂ {ι : Type*} (s : Finset ι) (g : ι → S.PS)
    (hg : ∀ i ∈ s, g i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    Y.jt n (∑ i ∈ s, g i) = ∑ i ∈ s, Y.jt n (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact jt_map_zero₂ Y hn
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, Y.jt_add n hn _ (hg a (mem_insert_self a s)) _
      (sum_mem fun i hi => hg i (mem_insert_of_mem hi)), ih (fun i hi => hg i (mem_insert_of_mem hi))]

theorem gauss_le_snorm {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (hrk : r ≤ Y.rk n) {f : S.PS}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (hf' : f ∈ tateAlgebraEqualRadius Cp S.g (Y.rk n)) :
    polyradiusGaussNorm (fun _ : Fin S.g => r) f ≤ S.snorm (Y.jt n f) := by
  have h1 := (tateRestrictionBound_thm (C' := Cp) (g := S.g) (fun _ => Y.rk n) (fun _ => r)
    (fun _ => pos_of_mem_admissibleNormRadii₃ hr) (fun _ => hrk)).2 f hf'
  refine h1.trans ?_
  have h2 := Y.k_norm n hn (Y.jt n f) (Y.levelRestriction_mem₂ n hn f hf)
  rwa [Y.k_levelRestriction n hn f hf] at h2

end Jt

variable {Y} (D : senModuleData S L Y)

def maxOnePowExponent : ℝ := max 1 ((p : ℝ) ^ D.c)

def connectionBoundBeta : ℝ := maxOnePowExponent D / ‖S.vr‖

def connectionBoundLambdaOne : ℝ := max D.C0 (connectionBoundBeta D)

theorem maxOnePowExponent_ge : 1 ≤ maxOnePowExponent D := le_max_left _ _

theorem norm_vr_pos : 0 < ‖S.vr‖ := norm_pos_iff.2 S.baseElementNeZero

theorem connectionBoundBeta_pos : 0 < connectionBoundBeta D :=
  div_pos (lt_of_lt_of_le one_pos (maxOnePowExponent_ge D)) (norm_vr_pos (S := S))

theorem connectionBoundLambdaOne_pos : 0 < connectionBoundLambdaOne D := lt_of_lt_of_le (connectionBoundBeta_pos D) (le_max_right _ _)

theorem prime_cast_pow_pos (n : ℕ) : (0 : ℝ) < (p : ℝ) ^ n :=
  pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n

theorem oneSubT_le {n : ℕ} (hn1 : D.n1 ≤ n) (i l : Fin D.R) :
    S.snorm (Y.jt n ((1 - D.T) i l)) ≤ (p : ℝ) ^ n * maxOnePowExponent D := by
  have hn : L.n0 ≤ n := D.n1_le.trans hn1
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  set δ : Cp := if i = l then 1 else 0 with hδ
  have h1 : (1 : Matrix (Fin D.R) (Fin D.R) S.PS) i l = C δ := by
    rw [Matrix.one_apply, hδ]; split_ifs <;> simp
  have hCm : (C δ : S.PS) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := MvPowerSeries.isRestricted_C _ _
  have hTm := D.T_mem (Y.rho n) (Y.rho_mem n) i l
  rw [Matrix.sub_apply, h1, jt_map_sub Y hn hCm hTm]
  refine (snorm_sub S (Y.levelRestriction_mem₂ n hn _ hCm) (Y.levelRestriction_mem₂ n hn _ hTm)).trans (max_le ?_ ?_)
  · rw [Y.jt_C n hn]
    refine (snorm_monoC S δ).trans ?_
    have hδ1 : ‖δ‖ ≤ 1 := by rw [hδ]; split_ifs <;> simp
    calc ‖δ‖ ≤ 1 := hδ1
      _ ≤ (p : ℝ) ^ n := one_le_pow₀ hp1
      _ = (p : ℝ) ^ n * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (maxOnePowExponent_ge D) (prime_cast_pow_pos n).le
  · refine (D.T_bound n hn1 i l).trans ?_
    rw [Real.rpow_add hp, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (prime_cast_pow_pos n).le

def firstHalfSupNorm (n : ℕ) (w : Fin (D.R + D.R) → S.PS) : ℝ := ⨆ i, S.snorm (Y.jt n (firstHalfCoords w i))

theorem firstHalfSupNorm_nonneg (n : ℕ) (w : Fin (D.R + D.R) → S.PS) : 0 ≤ firstHalfSupNorm D n w :=
  Real.iSup_nonneg fun _ => snorm_nonneg S _

theorem snorm_le_firstHalfSupNorm (n : ℕ) (w : Fin (D.R + D.R) → S.PS) (i : Fin D.R) :
    S.snorm (Y.jt n (firstHalfCoords w i)) ≤ firstHalfSupNorm D n w :=
  le_ciSup (f := fun i => S.snorm (Y.jt n (firstHalfCoords w i))) (Set.finite_range _).bddAbove i

theorem snorm_lastHalfCoords_le (hW : W4Norm S) {n : ℕ} (hn1 : D.n1 ≤ n) {w : Fin (D.R + D.R) → S.PS}
    (hw : ∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n))
    (hs : Y.sF • lastHalfCoords w = (1 - D.T) *ᵥ firstHalfCoords w) (i : Fin D.R) :
    S.snorm (Y.jt n (lastHalfCoords w i)) ≤ connectionBoundBeta D * firstHalfSupNorm D n w := by
  have hn : L.n0 ≤ n := D.n1_le.trans hn1
  have hM0 := firstHalfSupNorm_nonneg D n w
  have hpn := prime_cast_pow_pos (p := p) n
  set φ : S.PS := C (((p : Cp) ^ n)⁻¹) * X 0 with hφ
  have hφm : φ ∈ S.PolydiscTateAlgebra ⊤ := mul_mem (C_mem_restricted_top S _) (X_zero_mem_OP_top₂ S)
  have hgφ : S.gauss φ = (p : ℝ) ^ n * ‖S.vr‖ := by
    rw [hφ, gauss_C_mul₂, gauss_X0, norm_inv, norm_pow, S.norm_p, inv_pow, inv_inv]
  have hbm : lastHalfCoords w i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := hw _
  have htm : ∀ l, firstHalfCoords w l ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := fun l => hw _
  have hsF := Y.leafCoord_mem (Y.rho n) (Y.rho_mem n)
  have key : S.mono 0 φ * Y.jt n (lastHalfCoords w i) =
      ∑ l, Y.jt n ((1 - D.T) i l) * Y.jt n (firstHalfCoords w l) := by
    rw [← Y.levelRestriction_leafCoord n hn, ← Y.jt_mul n hn _ hsF _ hbm]
    have h1 : Y.sF * lastHalfCoords w i = ∑ l, (1 - D.T) i l * firstHalfCoords w l := by
      have := congrFun hs i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [this]; rfl
    have hmem : ∀ l, (1 - D.T) i l ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := fun l => by
      rw [Matrix.sub_apply]
      exact sub_mem (one_matrix_apply_mem_subring _ i l) (D.T_mem _ (Y.rho_mem n) i l)
    rw [h1, jt_map_sum₂ Y hn _ _ (fun l _ => mul_mem (hmem l) (htm l))]
    exact sum_congr rfl fun l _ => Y.jt_mul n hn _ (hmem l) _ (htm l)
  have hsum : S.snorm (∑ l, Y.jt n ((1 - D.T) i l) * Y.jt n (firstHalfCoords w l)) ≤
      ((p : ℝ) ^ n * maxOnePowExponent D) * firstHalfSupNorm D n w := by
    have hmem : ∀ l, (1 - D.T) i l ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := fun l => by
      rw [Matrix.sub_apply]
      exact sub_mem (one_matrix_apply_mem_subring _ i l) (D.T_mem _ (Y.rho_mem n) i l)
    refine (hasRestrictedRepresentative_sum_and_snorm_le S _ _ (fun l _ => hasRep_of_mem S
      (mul_mem (Y.levelRestriction_mem₂ n hn _ (hmem l)) (Y.levelRestriction_mem₂ n hn _ (htm l))))
      (mul_nonneg (mul_nonneg hpn.le (zero_le_one.trans (maxOnePowExponent_ge D))) hM0) fun l _ => ?_).2
    refine (snorm_mul_le S (A_le_R0 S n (Y.levelRestriction_mem₂ n hn _ (hmem l)))
      (A_le_R0 S n (Y.levelRestriction_mem₂ n hn _ (htm l)))).trans ?_
    exact mul_le_mul (oneSubT_le D hn1 i l) (snorm_le_firstHalfSupNorm D n w l)
      (snorm_nonneg S _) (mul_nonneg hpn.le (zero_le_one.trans (maxOnePowExponent_ge D)))
  have hge := snorm_ge S hW hφm (A_le_R0 S n (Y.levelRestriction_mem₂ n hn _ hbm))
  rw [key, hgφ] at hge
  have h3 : (p : ℝ) ^ n * (S.snorm (Y.jt n (lastHalfCoords w i)) * ‖S.vr‖) ≤
      (p : ℝ) ^ n * (maxOnePowExponent D * firstHalfSupNorm D n w) := by
    have := hge.trans hsum
    linarith [this]
  have h4 := le_of_mul_le_mul_left h3 hpn
  rw [connectionBoundBeta, div_mul_eq_mul_div, le_div_iff₀ (norm_vr_pos (S := S))]
  exact h4

theorem snorm_ds_firstHalfCoords_sub_lastHalfCoords_le (hW : W4Norm S) {n : ℕ} (hn1 : D.n1 ≤ n) {w : Fin (D.R + D.R) → S.PS}
    (hw : ∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n))
    (hs : Y.sF • lastHalfCoords w = (1 - D.T) *ᵥ firstHalfCoords w) (i : Fin D.R) :
    S.snorm (Y.jt n (Y.ds (firstHalfCoords w i) - lastHalfCoords w i)) ≤ connectionBoundLambdaOne D * firstHalfSupNorm D n w := by
  have hn : L.n0 ≤ n := D.n1_le.trans hn1
  have hM0 := firstHalfSupNorm_nonneg D n w
  have htm : firstHalfCoords w i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := hw _
  have hbm : lastHalfCoords w i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := hw _
  have hdm := (gaussNorm_ds_le Y (Y.rho_mem n) htm).1
  rw [jt_map_sub Y hn hdm hbm]
  refine (snorm_sub S (Y.levelRestriction_mem₂ n hn _ hdm) (Y.levelRestriction_mem₂ n hn _ hbm)).trans (max_le ?_ ?_)
  · rw [Y.levelRestriction_leafDeriv n hn _ htm]
    refine (D.dA_snorm_le n hn1 _ (Y.levelRestriction_mem₂ n hn _ htm)).trans ?_
    have hs0 := snorm_nonneg S (Y.jt n (firstHalfCoords w i))
    calc D.C0 * S.snorm (Y.jt n (firstHalfCoords w i))
        ≤ max D.C0 0 * S.snorm (Y.jt n (firstHalfCoords w i)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
      _ ≤ max D.C0 0 * firstHalfSupNorm D n w :=
          mul_le_mul_of_nonneg_left (snorm_le_firstHalfSupNorm D n w i) (le_max_right _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (max_le (le_max_left _ _) (connectionBoundLambdaOne_pos D).le) hM0
  · exact (snorm_lastHalfCoords_le D hW hn1 hw hs i).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hM0)

end

end AbsoluteGrothendieck.SenModuleBundle.Bd
