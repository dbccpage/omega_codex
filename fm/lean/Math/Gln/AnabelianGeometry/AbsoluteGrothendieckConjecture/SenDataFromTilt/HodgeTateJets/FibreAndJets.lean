import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.OperatorEvaluation

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two
  MvPowerSeries Filter Topology Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem fromBlocks_mulVec_apply_inl {R : ℕ} (A B C D : Matrix (Fin R) (Fin R) ℂ_[p]) (y : Fin R ⊕ Fin R → ℂ_[p])
    (i : Fin R) : (Matrix.fromBlocks A B C D *ᵥ y) (Sum.inl i) =
      ∑ j, A i j * y (Sum.inl j) + ∑ j, B i j * y (Sum.inr j) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

theorem fromBlocks_mulVec_apply_inr {R : ℕ} (A B C D : Matrix (Fin R) (Fin R) ℂ_[p]) (y : Fin R ⊕ Fin R → ℂ_[p])
    (i : Fin R) : (Matrix.fromBlocks A B C D *ᵥ y) (Sum.inr i) =
      ∑ j, C i j * y (Sum.inl j) + ∑ j, D i j * y (Sum.inr j) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

def linearSeriesAt (a b x : ℂ_[p]) : MvPowerSeries (Fin 1) ℂ_[p] := C a + C b * (X 0 - C x)

theorem linearSeriesAt_mem {r : ℝ} (a b x : ℂ_[p]) : linearSeriesAt p a b x ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
  add_mem (MvPowerSeries.isRestricted_C _ _) (Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _)
    (sub_mem (X_mem_tateAlgebraEqualRadius₄ r) (MvPowerSeries.isRestricted_C _ _)))

theorem linearSeriesAt_ev {r : ℝ} {x : ℂ_[p]} (hx : ‖x‖ ≤ r) (a b : ℂ_[p]) :
    seriesEvalCp x (linearSeriesAt p a b x) = a := by
  unfold linearSeriesAt
  rw [seriesEvalCp_add hx (MvPowerSeries.isRestricted_C _ _) (Subring.mul_mem _
      (MvPowerSeries.isRestricted_C _ _) (sub_mem (X_mem_tateAlgebraEqualRadius₄ r) (MvPowerSeries.isRestricted_C _ _))),
    seriesEvalCp_C, seriesEvalCp_C_mul, seriesEvalCp_sub hx (X_mem_tateAlgebraEqualRadius₄ r) (MvPowerSeries.isRestricted_C _ _),
    seriesEvalCp_X, seriesEvalCp_C, sub_self, mul_zero, add_zero]

theorem linearSeriesAt_d (a b x : ℂ_[p]) :
    seriesEvalCp x (pderiv (R := ℂ_[p]) 0 (linearSeriesAt p a b x)) = b := by
  unfold linearSeriesAt
  rw [map_add, MvPowerSeries.pderiv_C, zero_add, AbsoluteGrothendieck.SenOperatorRankOne.A.pderiv_C_mul_oneVar, map_sub,
    MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_C, sub_zero, mul_one, seriesEvalCp_C]

theorem fromBlocks_add_one_mulVec_apply_inr {R : ℕ} (A B : Matrix (Fin R) (Fin R) ℂ_[p]) (y : Fin R ⊕ Fin R → ℂ_[p])
    (i : Fin R) : (Matrix.fromBlocks A 0 B (A + 1) *ᵥ y) (Sum.inr i) =
      y (Sum.inr i) + ∑ j, (A i j * y (Sum.inr j) + B i j * y (Sum.inl j)) := by
  rw [fromBlocks_mulVec_apply_inr]
  simp only [Matrix.add_apply, Matrix.one_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem torsionPointRelations_holds₂ : TwoRelationsAtTorsionPoint p := by
  intro hp3 R H0 H U T hD0 hGal hHo hHH0 hT n hPin χ hχ
  set ζ := torsionRootOfUnity p χ n with hζdef
  set r := torsionPointRadius p n with hrdef
  have hr0 : 0 < r := torsionPointRadius_pos n
  have hr1 : r < 1 := torsionPointRadius_lt_one n
  have hx : ‖ζ - 1‖ ≤ r := (torsionRootOfUnity_le hp3 n χ hχ).trans (levelRadius_le_rho n)
  have hζp : ζ ^ (p ^ (n + 1)) = 1 := (firstTwoTaylorCoeffs_holds p hp3 n χ hχ).1
  have hTr : ∀ i j, asOneVarSeries (T i j) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := fun i j =>
    mem_tateAlgebraEqualRadius_of_le hr0.le (rho_le_levelRadius_succ n) (hT _ ((multFormalGroupFunctions p hp3).rho_mem (n + 1)) i j)
  have hsF : asOneVarSeries (multFormalGroupFunctions p hp3).sF ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
    mem_tateAlgebraEqualRadius_of_le hr0.le (rho_le_levelRadius_succ n) ((multFormalGroupFunctions p hp3).leafCoord_mem _ ((multFormalGroupFunctions p hp3).rho_mem (n + 1)))
  have hsF0 : seriesEvalCp (ζ - 1) (asOneVarSeries (multFormalGroupFunctions p hp3).sF) = 0 := seriesEvalCp_sF_torsionRootOfUnity_eq_zero hp3 n χ hχ
  have hsF1 := one_add_mul_seriesEvalCp_pderiv_sF hp3 hr0 hx hsF
  obtain ⟨Hz, hHzo, _hHzH0, hHzΓ, ⟨g0, k0, hg0, hk0, hHT0⟩, g1, k1, hg1, hHT1⟩ :=
    hGal.2.2.2.2 (n + 1) ζ hζp
  have hvn : ∀ v : Fin R → (rankOneBaseCp p).PS, ∀ j,
      polyradiusGaussNorm (fun _ : Fin 1 => r) (asOneVarSeries (v j)) ≤ vectorGaussNorm r v :=
    fun v j => AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.polyradiusGaussNorm_le_vectorGaussNorm r v j
  have hvn0 : ∀ v : Fin R → (rankOneBaseCp p).PS, 0 ≤ vectorGaussNorm r v :=
    fun v => AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_nonneg r v
  have exists_place_above₆ : T.map (seriesEvalCp (ζ - 1)) * g0 = g0 * Matrix.diagonal (fun i => (k0 i : ℂ_[p])) :=
    equivariantQuotientSenRelation_holds p hp3 R (Fin R) r 1 H Hz U T (fun v i => seriesEvalCp (ζ - 1) (asOneVarSeries (v i)))
      (fun σ => senCocycleFibre p U ζ σ) (T.map (seriesEvalCp (ζ - 1))) g0 k0 hD0 hHzo
      (fun v v' hv hv' => funext fun i => seriesEvalCp_add hx (hv i) (hv' i))
      (fun a v _ => funext fun i => seriesEvalCp_C_mul (ζ - 1) a (asOneVarSeries (v i)))
      (fun v hv j => by
        rw [one_mul]; exact (norm_seriesEvalCp_le_polyradiusGaussNorm hx (hv j)).trans (hvn v j))
      (fun σ hσ v hv => ⟨fun i => senSemilinearAction_mem_tateAlgebraEqualRadius hp3 hr0.le hr1 U σ hv i,
        funext fun i => seriesEvalCp_senSemilinearAction hp3 hr0 hr1 hζp hx U σ (hHzΓ σ hσ) hv i⟩)
      (fun v hv => funext fun i => val_Th hp3 hr0 hx hsF hsF0 T hTr v hv i)
      (fun c => ⟨fun i => MvPowerSeries.C (c i), fun i => MvPowerSeries.isRestricted_C _ _,
        funext fun i => seriesEvalCp_C (ζ - 1) (c i)⟩)
      hg0 hHT0 (hPin)
  have hidem := idempotentOfDiagonalizable_holds ℂ_[p] R _ g0 k0 hg0 hk0 exists_place_above₆
  refine ⟨hidem, ?_⟩
  set T0 : Matrix (Fin R) (Fin R) ℂ_[p] := T.map (seriesEvalCp (ζ - 1)) with hT0
  set T1 : Matrix (Fin R) (Fin R) ℂ_[p] := T.map (fun f => seriesEvalCp (ζ - 1) (pderiv (R := ℂ_[p]) 0 f))
    with hT1
  have hpd := fun {f : MvPowerSeries (Fin 1) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) =>
    hodgeTateJet_pderiv_mem hr0 hf
  have hr1' : 1 ≤ r⁻¹ := one_le_inv_iff₀.2 ⟨hr0, hr1.le⟩
  have hjet : Matrix.fromBlocks T0 0 T1 (T0 + 1) * g1 =
      g1 * Matrix.diagonal (fun i => (k1 i : ℂ_[p])) :=
    equivariantQuotientSenRelation_holds p hp3 R (Fin R ⊕ Fin R) r r⁻¹ H Hz U T
      (fun v => Sum.elim (fun i => seriesEvalCp (ζ - 1) (asOneVarSeries (v i)))
        (fun i => seriesEvalCp (ζ - 1) (pderiv (R := ℂ_[p]) 0 (asOneVarSeries (v i)))))
      (fun σ => senCocycleJetMatrix p U ζ σ) (Matrix.fromBlocks T0 0 T1 (T0 + 1)) g1 k1 hD0 hHzo
      (fun v v' hv hv' => funext fun k => by
        rcases k with i | i
        · exact seriesEvalCp_add hx (hv i) (hv' i)
        · show seriesEvalCp (ζ - 1) (pderiv (R := ℂ_[p]) 0 (asOneVarSeries (v i) + asOneVarSeries (v' i))) = _
          rw [map_add]
          exact seriesEvalCp_add hx (hpd (hv i)).1 (hpd (hv' i)).1)
      (fun a v _ => funext fun k => by
        rcases k with i | i
        · exact seriesEvalCp_C_mul (ζ - 1) a (asOneVarSeries (v i))
        · show seriesEvalCp (ζ - 1) (pderiv (R := ℂ_[p]) 0
            ((C a : MvPowerSeries (Fin 1) ℂ_[p]) * asOneVarSeries (v i))) = _
          rw [AbsoluteGrothendieck.SenOperatorRankOne.A.pderiv_C_mul_oneVar]
          exact seriesEvalCp_C_mul (ζ - 1) a _)
      (fun v hv k => by
        rcases k with i | i
        · calc _ ≤ vectorGaussNorm r v := (norm_seriesEvalCp_le_polyradiusGaussNorm hx (hv i)).trans (hvn v i)
            _ ≤ r⁻¹ * vectorGaussNorm r v := le_mul_of_one_le_left (hvn0 v) hr1'
        · calc _ ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) (pderiv (R := ℂ_[p]) 0 (asOneVarSeries (v i))) :=
                norm_seriesEvalCp_le_polyradiusGaussNorm hx (hpd (hv i)).1
            _ ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) (asOneVarSeries (v i)) / r := (hpd (hv i)).2
            _ ≤ vectorGaussNorm r v / r := div_le_div_of_nonneg_right (hvn v i) hr0.le
            _ = r⁻¹ * vectorGaussNorm r v := by rw [div_eq_inv_mul])
      (fun σ hσ v hv => ⟨fun i => senSemilinearAction_mem_tateAlgebraEqualRadius hp3 hr0.le hr1 U σ hv i, funext fun k => by
        rcases k with i | i
        · refine (seriesEvalCp_senSemilinearAction hp3 hr0 hr1 hζp hx U σ (hHzΓ σ hσ) hv i).trans ?_
          show _ = (Matrix.fromBlocks (senCocycleFibre p U ζ σ) 0 (cocycleDerivFibre p (fun _ => U σ) ζ (inertiaCyclotomicCharVal p σ))
            ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) • senCocycleFibre p U ζ σ) *ᵥ _) (Sum.inl i)
          rw [fromBlocks_mulVec_apply_inl]
          simp
        · refine (seriesEvalCp_pderiv_senSemilinearAction hp3 hr0 hr1 hζp hx U σ (hHzΓ σ hσ) hv i).trans ?_
          show _ = (Matrix.fromBlocks (senCocycleFibre p U ζ σ) 0 (cocycleDerivFibre p (fun _ => U σ) ζ (inertiaCyclotomicCharVal p σ))
            ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) • senCocycleFibre p U ζ σ) *ᵥ _) (Sum.inr i)
          rw [fromBlocks_mulVec_apply_inr, ← Finset.sum_add_distrib]
          rfl⟩)
      (fun v hv => funext fun k => by
        rcases k with i | i
        · refine (val_Th hp3 hr0 hx hsF hsF0 T hTr v hv i).trans ?_
          rw [fromBlocks_mulVec_apply_inl]
          simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
          rfl
        · refine (der_Th hp3 hr0 hx hsF hsF0 hsF1 T hTr v hv i).trans ?_
          rw [fromBlocks_add_one_mulVec_apply_inr]
          rfl)
      (fun c => ⟨fun i => linearSeriesAt p (c (Sum.inl i)) (c (Sum.inr i)) (ζ - 1),
        fun i => linearSeriesAt_mem p _ _ _,
        funext fun k => by
          rcases k with i | i
          · exact linearSeriesAt_ev p hx _ _
          · exact linearSeriesAt_d p _ _ _⟩)
      hg1 hHT1 (hPin)
  exact offDiagBlockVanishes_holds ℂ_[p] R T0 T1 g1 k1 hg1 hidem hjet

end

end AbsoluteGrothendieck.SenDataFromTilt.J
