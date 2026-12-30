import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicZetaIntegral.ParabolicFormula

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

instance sFinite_parabolicMeasure {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [SigmaFinite μ] (i l : ℕ) : SFinite (PP μ i l) := by
  unfold PP; infer_instance

theorem main : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → St_fin1 → AllBlockMatrixIdentities → St_nu → St_lin → ZetaIntegrandIntegrable → ParabolicIwasawaIntegration → ZetaIntegralParabolicReduction := by
  intro _ fin1 blS nu _ zi parametricIntegralSmooth_holds K _ _ _ _ μ Kp Ts hL i l H _ j Θ hLG hfdΘ Ψ hΨ
  haveI : SigmaFinite μ := by haveI := hL.haar; infer_instance
  have hbl := blS K i l
  obtain ⟨ν, hν⟩ := nu K (i + l) (Kp (i + l)) (hL.cpt _).1
  obtain ⟨c0, hc0, hip⟩ := parametricIntegralSmooth_holds K μ Kp Ts hL i l ν hν
  replace hip : ((PP μ i l).prod ν).map (fun x => (of.symm (bm x.1.1 x.1.2.1 x.1.2.2 * x.2.val) : Mx (i + l) K)) =
      ENNReal.ofReal c0 • muM μ (i + l) (i + l) := hip
  haveI := hν.prob
  obtain ⟨r0, hr0⟩ := hLG
  obtain ⟨hexn, σn, hσn⟩ := zi K μ Kp Ts hL (i + l) r0
  obtain ⟨-, σi, hσi⟩ := zi K μ Kp Ts hL i r0
  obtain ⟨-, σl, hσl⟩ := zi K μ Kp Ts hL l r0
  have hfd1 : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun κ : Kp (i + l) => fun h : H => Θ (h * j κ.1))) := by
    have : (Set.range fun κ : Kp (i + l) => fun h : H => Θ (h * j κ.1)) =
        {F | ∃ κ ∈ Kp (i + l), F = fun g => Θ (g * j κ)} := by
      ext F; constructor
      · rintro ⟨κ, rfl⟩; exact ⟨κ.1, κ.2, rfl⟩
      · rintro ⟨κ, hκ, rfl⟩; exact ⟨⟨κ, hκ⟩, rfl⟩
    rw [this]; exact hfdΘ
  obtain ⟨N1, κs, cc, hκs, hΘe⟩ := fin_ext fin1 (Kp (i + l)) H (fun κ h => Θ (h * j κ)) (fun h => (hr0 h).1) hfd1
  obtain ⟨hfd2, hTs2⟩ := finiteDimensional_right_translates_and_mem hL (i + l) Ψ hΨ
  have hcΨ := (hL.dec _ Ψ hΨ).1
  have hcont2 : ∀ x : Mx (i + l) K, Continuous fun κ : GL (Fin (i + l)) K => Ψ (of.symm (of x * κ.val)) := by
    intro x
    have hv : Continuous (fun κ : GL (Fin (i + l)) K => κ.val) := Units.continuous_val
    exact hcΨ.comp (continuous_const.matrix_mul hv)
  obtain ⟨N2, κ's, ee, hκ's, hΨe⟩ := fin_ext fin1 (Kp (i + l)) (Mx (i + l) K)
    (fun κ x => Ψ (of.symm (of x * κ.val))) hcont2 hfd2
  set Ψq : Fin N2 → Mx (i + l) K → ℂ := fun q x => Ψ (of.symm (of x * (κ's q).val)) with hΨqdef
  have hΨq : ∀ q, Ψq q ∈ Ts (i + l) := fun q => hTs2 _ (hκ's q).1
  choose M AA DD hAD hblk using fun q => hL.blk i l (Ψq q) (hΨq q)
  set W : Fin N1 → Fin N2 → ℂ := fun r q => ∫ κ, cc r κ * ee q κ ∂ν with hWdef
  have hWi : ∀ r q, Integrable (fun κ => cc r κ * ee q κ) ν := fun r q =>
    int_nu (Kp (i + l)) (hL.cpt _).1 ν hν.ae _ ((hκs r).2.mul (hκ's q).2)
  let S := Σ rq : Fin N1 × Fin N2, Fin (M rq.2)
  let eS := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, fun k => ((c0⁻¹ : ℝ) : ℂ) * W (eS k).1.1 (eS k).1.2, fun k => AA (eS k).1.2 (eS k).2,
    fun k => DD (eS k).1.2 (eS k).2, fun k => κs (eS k).1.1, (((i + l : ℕ) : ℝ) + 1) / 2 + max σn (max σi σl),
    fun k => ⟨(hAD (eS k).1.2 (eS k).2).1, (hAD (eS k).1.2 (eS k).2).2, (hκs _).1⟩, ?_⟩
  intro s hs g hinv
  have hs' : max σn (max σi σl) < s.re - (((i + l : ℕ) : ℝ) + 1) / 2 := by linarith
  obtain ⟨B, hB⟩ := (hr0 g).2
  set Φr : Fin N1 → GL (Fin (i + l)) K → ℂ := fun r y => Θ (g * j (y * κs r)) with hΦrdef
  have hGr : ∀ r, IsContinuousModerateGrowth r0 (B * (((i + l : ℕ) : ℝ) + 1) ^ r0) (Φr r) := by
    intro r
    refine ⟨(hr0 g).1.comp (continuous_id.mul continuous_const), fun x C hC hx => ?_⟩
    have hk := ((hL.cpt _).2 _ (hκs r).1).1
    have hb := bn_mul_succ_mul x (κs r) (by linarith) zero_le_one hx hk
    have h1 : (1 : ℝ) ≤ (((i + l : ℕ) : ℝ) + 1) * C * 1 := by
      have : (0 : ℝ) ≤ ((i + l : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have := hB (x * κs r) _ h1 hb
    calc ‖Φr r x‖ ≤ B * ((((i + l : ℕ) : ℝ) + 1) * C * 1) ^ r0 := this
      _ = B * (((i + l : ℕ) : ℝ) + 1) ^ r0 * C ^ r0 := by rw [mul_one, mul_pow]; ring
  have hinvr : ∀ r (u : Blk (i + l) i → K) x, Φr r (uni u * x) = Φr r x := fun r u x => by
    simp only [hΦrdef, mul_assoc]; exact hinv u (x * κs r)
  have h5 := fun r q => step5 μ Kp Ts hL hbl ν hν c0 hip hexn r0 σn σi σl hσn hσi hσl (Φr r) _ (hGr r) (hinvr r)
    (Ψq q) (hΨq q) (M q) (AA q) (DD q) (hAD q) (hblk q) s hs'
  have hae : ∀ᵐ x ∂(PP μ i l).prod ν, x.2 ∈ Kp (i + l) := Measure.quasiMeasurePreserving_snd.ae hν.ae
  rw [localGodementJacquetZeta_eq_integral_zf, integral_eq_of_map_eq_smul (meas_phi i l) hc0 hip _ ((measurable_zf _ Ψ s (hexn _ (hr0 g).1) hcΨ.measurable).aestronglyMeasurable)]
  rw [integral_congr_ae (g := fun x => ∑ r, ∑ q, zf (Φr r) (Ψq q) s (blockTripleMatrix x.1) * (cc r x.2 * ee q x.2)) (by
    filter_upwards [hae] with x hx
    exact expand j Θ Ψ s g x.2 ((hL.cpt _).2 _ hx).2.1 κs (fun r => cc r x.2) (hΘe x.2 hx) κ's (fun q => ee q x.2)
      (hΨe x.2 hx) (blockTripleMatrix x.1))]
  rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun q _ => ((h5 r q).1.mul_prod (hWi r q)))]
  have e4 : ∀ r, ∫ x, ∑ q, zf (Φr r) (Ψq q) s (blockTripleMatrix x.1) * (cc r x.2 * ee q x.2) ∂(PP μ i l).prod ν =
      ∑ q, (∑ m, LocalGodementJacquetZeta μ (MonoidHom.id _) (DD q m) (fun d => LocalGodementJacquetZeta μ (MonoidHom.id _) (AA q m)
        (fun a => Θ (g * j (bl a d * κs r))) (s - l / 2) 1) (s + i / 2) 1) * W r q := by
    intro r
    rw [integral_finsetSum _ (fun q _ => ((h5 r q).1.mul_prod (hWi r q)))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_prod_mul (fun p => zf (Φr r) (Ψq q) s (blockTripleMatrix p)) (fun κ => cc r κ * ee q κ), (h5 r q).2]
  simp_rw [e4]
  rw [Fintype.sum_equiv eS _ (fun x : S => ((c0⁻¹ : ℝ) : ℂ) * W x.1.1 x.1.2 * LocalGodementJacquetZeta μ (MonoidHom.id _) (DD x.1.2 x.2)
    (fun d => LocalGodementJacquetZeta μ (MonoidHom.id _) (AA x.1.2 x.2) (fun a => Θ (g * j (bl a d * κs x.1.1))) (s - l / 2) 1) (s + i / 2) 1)
    (fun k => rfl), Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  ring

end GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
