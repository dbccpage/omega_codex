import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Pairing.LinearCoefficientVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main

namespace AbsoluteGrothendieck.W83.Pr
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology Matrix PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem constantCoeff_es₂ {K : Type} [NontriviallyNormedField K] [CharZero K] (y : K) : constantCoeff (es y) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [es, coeff_rescale]

theorem genusBound_pairing_holds (h : In p) (hW1 : W1_Cut p) : KernelOrthogonalToCuspSpan p := by
  classical
  intro X M z d x w hf hper hdis hw
  obtain ⟨E1, e1, e2, e3, e4⟩ := hW1 X M z hf
  obtain ⟨g, m, α, β, y, hM, hC, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p X.F X.g X.n X.α X.β X.x X.hyp.1.2.2.1 X.hyp.2.1
    M.V M.ex.1 ⟨0, X.hyp.2.1.1⟩
  obtain ⟨s, hs⟩ : ∃ s : ProPSurfaceGroupDuality.Gen g (m + 1) → X.F,
    s = Sum.elim (fun i => (α i : X.F)) (Sum.elim (fun i => (β i : X.F)) fun c => (y c : X.F)) := ⟨_, rfl⟩
  have hsV : ∀ t, s t ∈ M.V := by
    rintro (i | i | i) <;> simp [hs]
  let u : ProPSurfaceGroupDuality.Gen g (m + 1) → (z.G.CC⟦X⟧)ˣ := fun t => expSeriesUnit (z.β (M.ab (s t)))
  obtain ⟨hu, hsur, hker, pr, hp1, hp2⟩ := h.dual X M z g (m + 1) α β y s u hM hC hper hs fun _ => rfl
  have hcl := h.w.cl X M z
  choose hl hhl using fun i => hsur (w i)
  have hco : ∀ x x', ∀ w ∈ z.K x, ∀ w' ∈ z.K x', ∀ k k', Lift p z s k w → Lift p z s k' w' →
      coeff 1 (ProPSurfaceGroupDuality.bf u k fun t => rescale (-1) (k' t)) = pr x x' w w' := fun x x' w a w' a' k k' b b' => by
    rw [(hp1 x x' w a w' a').1 k k' b b', mul_assoc, coeff_C_mul, coeff_succ_X_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_es₂, mul_one]
  have hlin : ∀ la : Fin d → z.G.CC, Lift p z s (∑ i, (C (la i) : z.G.CC⟦X⟧) • hl i) (∑ i, la i • w i) :=
    fun la r => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hhl i r, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  let L : (Fin M.R → z.G.CC) →ₗ[z.G.CC] (Fin (M.d + 1) → z.G.CC) :=
    Matrix.mulVecLin (Matrix.of fun j r => ∑ i, z.G.io (z.c j i) * z.G.zp (M.ab (M.b r) i))
  have hL : ∀ v j, z.G.frm (z.c j) (fun i => ∑ r, v r * z.G.zp (M.ab (M.b r) i)) = L v j := fun v j => by
    simp only [L, GaussField₂.frm, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
  have hY : ∀ w, yC z w = L (W72.ev0 w) := fun w => funext fun j => hL _ j
  have hev : ∀ la : Fin d → z.G.CC, W72.ev0 (∑ i, la i • w i) = ∑ i, la i • W72.ev0 (w i) := fun la =>
    funext fun r => by simp [W72.ev0, Finset.sum_apply]
  have hE : ∀ la : Fin d → z.G.CC, W72.ev0 (∑ i, la i • w i) ∈ E1 := fun la =>
    hev la ▸ E1.sum_mem fun i _ => E1.smul_mem _ (e1 _ _ (hw i).2.1)
  have hLs : ∀ la : Fin d → z.G.CC, ∑ i, la i • yC z (w i) = L (W72.ev0 (∑ i, la i • w i)) := fun la => by
    simp only [hev, map_sum, map_smul, hY]
  have hinj : ∀ v ∈ E1, L v = 0 → v = 0 := fun v a b => e4 v a fun j => by rw [hL, b]; rfl
  let dv : Fin (m + 1) → Fin M.R → z.G.CC := fun e => W72.ev0 fun r => onZ z.G.io z.β (M.D (y e) r)
  have hdv : ∀ e, dv e ∈ E1 := fun e => by
    obtain ⟨c, t, ht⟩ := hC.1 e
    exact e2 _ (y e).2 ⟨c, t, (ht ▸ self_cyc _ : (y e : X.F) ∈ Cyc (t * X.x c * t⁻¹) ⊓ M.V).1⟩
  have hcu : cuS z ≤ (Submodule.span z.G.CC (Set.range dv)).map L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y0, a1, ⟨c, t, a2⟩, rfl⟩
    obtain ⟨e, v, hv, a3⟩ := hC.2 c t
    obtain ⟨a, ha⟩ := (padicPowers_holds₃ p X _ y0).1.mp (show y0 ∈ Cyc (v * y e * v⁻¹) by rw [← a3]; exact ⟨a2, a1⟩)
    obtain ⟨b1, b2⟩ := ab_mul_and_continuousOn M
    refine ⟨z.G.zp a • dv e, Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩), funext fun j => ?_⟩
    have a4 := (padicPowers_holds₃ p X _ y0).2.2 a M.V (fun v => form (z.c j) (M.ab v)) ha M.ex.1
      ((continuous_form₂ _).comp_continuousOn b2) (fun v hv v' hv' => by rw [b1 v hv v' hv', form_apply_add]) 1
      (by simpa using M.V.mul_mem (M.V.mul_mem hv (y e).2) (M.V.inv_mem hv)) a1
    rw [pow_one, b1 _ (M.V.mul_mem hv (y e).2) _ (M.V.inv_mem hv), b1 _ hv _ (y e).2, ab_inv₂ M hv,
      add_comm (M.ab v), add_neg_cancel_right, Nat.cast_one, one_mul] at a4
    rw [map_smul, Pi.smul_apply, ← hY, e3 _ (y e).2, a4, map_mul]
    rfl
  have hk0 := exists_eq_mul_constantCoeff_rho (fun t r => onZ z.G.io z.β (M.D (s t) r)) (ProPSurfaceGroupDuality.rho u) hsur hker
  have hu0 : ∀ t, constantCoeff (u t : z.G.CC⟦X⟧) = 1 := fun t => constantCoeff_es₂ _
  have hρ := (ProPSurfaceGroupDuality.leafBaseOverGaussField_holds.1 _ _ (constantCoeff (R := z.G.CC)) g (m + 1) u 1 hu hu0).1
  refine ⟨fun i => pr (x i) (x i) (w i) (w i), fun i h0 => (hw i).2.2 ((hp2 (x i)).1 _ (hw i).2.1 fun w' a => ?_),
    fun la μ h1 h2 => ?_⟩
  · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨w i, (hw i).2.1⟩ : z.K (x i))
      fun e => (hw i).2.2 (congrArg Subtype.val e)).mp (hw i).1 ⟨w', a⟩
    have c1 : c • w i = w' := congrArg Subtype.val hc
    have c2 := coeff_one_pairing_bilinear u (fun _ : Fin 1 => hl i) (fun _ : Fin 1 => hl i) (fun _ => 1) fun _ => c
    simp only [Fin.sum_univ_one, map_one, one_smul, one_mul] at c2
    rw [hco _ _ _ (hw i).2.1 _ (hw i).2.1 _ _ (hhl i) (hhl i), hco _ _ _ (hw i).2.1 _ a _ _ (hhl i) fun r => by
      rw [← c1, Pi.smul_apply, hhl i r, smul_eq_C_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm] at c2
    rw [c2, show pr (x i) (x i) (w i) (w i) = 0 from h0, mul_zero]
  · rw [hLs] at h1 h2
    obtain ⟨v, b1, b2⟩ := hcu h1
    obtain ⟨ν, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp b1
    have b3 := sub_eq_zero.mp (hinj _ (E1.sub_mem (hE la) (E1.sum_mem fun e _ => E1.smul_mem (ν e) (hdv e)))
      (by rw [map_sub, b2, sub_self]))
    obtain ⟨c, hc⟩ := hk0 (fun t => constantCoeff ((∑ i, (C (μ i) : z.G.CC⟦X⟧) • hl i) t)) fun r => by
      have b4 := congrFun (hinj _ (hE μ) h2) r
      rw [W72.ev0, hlin μ r] at b4
      simpa only [map_sum, map_mul, Pi.zero_apply] using b4
    obtain ⟨c', hc'⟩ := hk0 (fun t => constantCoeff ((∑ i, (C (la i) : z.G.CC⟦X⟧) • hl i) t) -
        Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) ν) t) fun r => by
      have b4 := congrFun b3 r
      rw [W72.ev0, hlin la r, map_sum] at b4
      simp only [sub_mul, Finset.sum_sub_distrib, ← map_mul, b4]
      simp [Fintype.sum_sum_type, hs, dv, W72.ev0, Finset.sum_apply]
    have b5 := coeff_one_pairing_eq_zero u hu hu0 (fun t => by
        change rescale (-1) (rescale _ _) = rescale _ _
        rw [rescale_rescale, mul_neg_one]) _ _ (by
        have b6 : dd z.β (fun r => M.ab (M.b r)) (∑ i, la i • w i) = 0 := by
          have b7 := fun i => (((hcl.2.2.2.2.2.2.1 (x i)).2.1 _).mp (hw i).2.1).2
          simp only [dd, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, smul_mul_assoc] at b7 ⊢
          rw [Finset.sum_comm]
          simp only [← Finset.smul_sum, b7, smul_zero, Finset.sum_const_zero]
        rw [← b6, dd]
        simp only [hlin la _, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_sum, mul_comm]
        exact congrArg _ (hcl.2.2.2.2.2.1 _ (hsV t)).symm)
      (fun i => by simpa [← congrFun hρ, show constantCoeff (ProPSurfaceGroupDuality.rho u (ProPSurfaceGroupDuality.ga i)) = 0 from
        (congrFun hρ _).symm.trans (rho_one_eq_zero.1 i)] using hc' (ProPSurfaceGroupDuality.ga i))
      (fun i => by simpa [show constantCoeff (ProPSurfaceGroupDuality.rho u (ProPSurfaceGroupDuality.gb i)) = 0 from
        (congrFun hρ _).symm.trans (rho_one_eq_zero.2 i)] using hc' (ProPSurfaceGroupDuality.gb i)) c hc
    rw [coeff_one_pairing_bilinear] at b5
    rw [← b5]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun k _ hk => by
      rw [hco _ _ _ (hw i).2.1 _ (hw k).2.1 _ _ (hhl i) (hhl k),
        (hp1 _ _ _ (hw i).2.1 _ (hw k).2.1).2 fun e => hk (hdis _ _ e).symm, mul_zero]) (by simp),
      hco _ _ _ (hw i).2.1 _ (hw i).2.1 _ _ (hhl i) (hhl i)]
    ring

end
end AbsoluteGrothendieck.W83.Pr
