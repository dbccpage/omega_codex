import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Admissibility.CuspForms
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.RayIntegrals.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.AdditiveCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.CuspForms
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalModelIwahori
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.CuspFormAdmissibility₂

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem valuation_lt_one_below_diagonal_of_mem_Kl (Bs : AdeleComponentProperties k) {t : v.adicCompletion k} (ht : ‖t‖ < 1) {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v n t)
    (a b : Fin n) (hab : b < a) : Valued.v (κ.val a b) < 1 := by
  have h := hκ.2 a b
  rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hab), sub_zero] at h
  by_contra hcon
  push Not at hcon
  rw [← map_one (Valued.v : Valuation (v.adicCompletion k) _)] at hcon
  have := ((Bs.nrm v 1).2.2 (κ.val a b)).1.2 hcon
  rw [norm_one] at this
  linarith

theorem main : AdelicAnalysis.St_bas → MirabolicExpansion.St_co1 → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.St_sh → WhittakerRays.St_expand → IwahoriForms.FunctionalInTranslateSpan → IwahoriForms.St_emb → GeneralLinearForms.LocalZetaFunction.IwahoriExponentsProperty → GeneralLinearForms.LocalZetaFunction.LevelSatakePreservedOffSet → GeneralLinearForms.LocalZetaFunction.ClassClosedUnderSpan →
    AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GeneralLinearForms.LocalZetaFunction.St_mod → GeneralLinearForms.LocalZetaFunction.ModulusWithGivenComponent → GeneralLinearForms.LocalZetaFunction.LevelIffLocalLevel → GeneralLinearForms.LocalZetaFunction.CongruenceSubgroupConjugate →
    GeneralLinearForms.LocalZetaFunction.LocallyConstantOfHasLevel → RecurrencesAndSeparation.CoefficientTranslationLinearity → GeneralLinearForms.LocalZetaFunction.ModelFromIwahoriExponents := by
  intro hbas h1 _ hsh _ hellS hemb hexq hemk _ hcmp hq1 _ _ _ _ _ hmodv hlevj hkcj _ _ k _ _ _ _ v c S d α a hv hUn hE hPar
  have hb := hbas k
  have hc := hcmp k d.n
  have hbox := GeneralLinearForms.Proofs₂.AdeleCompactBoxes.main hbas
  have hsa := GeneralLinearForms.Proofs₂.AdelicStrongApproximation.main hbas hbox
  have hmu := GeneralLinearForms.Proofs₂.AdeleHaarMeasure.main hbas hbox hsa
  have hp := GeneralLinearForms.Proofs₂.AdelicAdditiveCharacter₃.main hbas hsa
  have ha := GeneralLinearForms.Proofs₂.AdelicAverages.main hbas hbox hsa hmu
  have hcusp := GeneralLinearForms.Proofs₂.AdelicCuspForms.main hsa hmu ha
  have hdif := GeneralLinearForms.Proofs₂.AdelicFourierDifferent.main hq1 hbas hsa hp
  have hsep := GeneralLinearForms.Proofs₂.AdelicFourierSeparation.main hbas hsa hp hdif
  have hfour := GeneralLinearForms.Proofs₂.AdelicFourierSeries.main hbas hbox hsa hp hsep ha
  have hm : ReductionTheory.St_mat := GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main
  have hrep := GeneralLinearForms.Proofs₂.UnfoldingCosetRepresentatives.main hm
  have h2 := GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂.main hp ha hm h1
  have h3 := GeneralLinearForms.Proofs₂.MirabolicExpansionPart1.main hp ha hm h1 h2
  have h4 := GeneralLinearForms.Proofs₂.FourierCoefficientFourthPart.main hp hfour hm hrep h1 h2 h3
  obtain ⟨ψ₀, M, hCl0, hMd, hLev, hSat, hIw, hU⟩ := hexq k v S d α a hv hE hPar
  obtain ⟨ξ, hξs, F, hEll⟩ := hellS k v d α ψ₀ hCl0 hIw hU hE.1 hE.2.1
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists v
  have hq2 : 2 ≤ q v := (hq1 k).1 v
  have hϖ1 : ‖ϖ.val‖ < 1 := by
    rw [GeneralLinearForms.Proofs₂.TorusLaurentExpansion.nrm_unif hbas v hϖ]; exact inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨Mϖ, hMϖ, hMϖv⟩ := hmodv k v ϖ.val ϖ.ne_zero hϖ1.le
  have hle : ∀ u, ‖pv u (M * Mϖ).val‖ ≤ ‖pv u M.val‖ := fun u => by
    rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hMϖ.2.1 u)
  have hMd' : IsModulus₂ (S : Set (Pl k)) (M * Mϖ) :=
    ⟨by rw [Units.val_mul, map_mul, hMd.1, hMϖ.1, one_mul], fun u => (hle u).trans (hMd.2.1 u), fun u hu => by
      rw [Units.val_mul, map_mul, norm_mul, hMd.2.2 u hu,
        hMϖ.2.2 u (fun h => hu (by rw [Set.mem_singleton_iff.1 h]; exact Finset.mem_coe.2 hv)), one_mul]⟩
  have hLev' : Lev Set.univ (M * Mϖ) ψ₀ := fun y g hy =>
    hLev y g ⟨hy.1, hy.2.1, fun u => ⟨(hy.2.2 u).1, fun a b => ((hy.2.2 u).2 a b).trans (hle u)⟩⟩
  have htv : ‖pv v (M * Mϖ).val‖ < 1 := by
    rw [Units.val_mul, map_mul, norm_mul, hMϖv]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hMd.2.1 v)) hϖ1
  have hLvξ : Lev {v} (M * Mϖ) ξ := (hlevj k v d.n (M * Mϖ) ξ).2 fun κ hκ g => hEll.iw κ hκ.1 (valuation_lt_one_below_diagonal_of_mem_Kl hb htv hκ) g
  obtain ⟨hLevξ, hSatξ⟩ := hemk k v d.n S (M * Mϖ) a ψ₀ ξ hv hLev' hSat ⟨hξs, hLvξ⟩
  obtain ⟨hcf, -⟩ := hEll.cl
  have hne := hcf.ne
  have hinv : IsInvariantRationalUnipotentFromRow d.n ξ := fun γ g _ => hcf.inv γ g
  obtain ⟨C, hC⟩ := hcf.bdd
  have hW : co c 0 ξ ≠ 0 := (h4 k d.n c (BoundedContinuousFunction.ofNormedAddCommGroup ξ hcf.cont C hC) hUn.1 ((hcusp k d.n ξ).1 hcf)).2
    (fun h => hne (by have := congrArg (fun F : AdelicBoundedContinuous k d.n => (F : G k d.n → ℂ)) h; exact this))
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 hW
  obtain ⟨y, x, rfl, hy, hx⟩ := split hc S g0
  have h0 : ∀ u ∉ S, (0 : ℂ) ∉ a u := fun u hu => GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters.sat_ne hne (hSatξ u hu)
  obtain ⟨Sh, -, -, -, hfac⟩ := hsh k d.n c S a (fun _ => 0) hUn (fun u hu => ⟨by simpa using (hSatξ u hu).1, h0 u hu, by simp⟩)
  have hWy : co c 0 ξ y ≠ 0 := by
    intro h
    apply hg0
    rw [hfac 0 ξ hcf.cont hinv (fun u hu => by simpa [aZ] using hSatξ u hu) y x hy hx, h, zero_mul]
    rfl
  refine ⟨fun h => ξ (h * y), fun x => F (x * gv v y), ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨0, hcf.cont.comp (continuous_id.mul continuous_const), C, fun g => by simpa using hC (g * y)⟩, fun γ g _ => ?_, fun z => ?_,
      lev_tr hb hkcj S (M * Mϖ) hMd' ξ hLevξ y hy, fun u hu => ⟨sat_tr hc u y (hy u hu) ξ _ (hSatξ u hu), h0 u hu⟩, ?_⟩
    · show ξ (rat γ * g * y) = ξ (g * y)
      rw [mul_assoc]; exact hcf.inv γ _
    · obtain ⟨e, he⟩ := hcf.cen z
      exact ⟨e, fun g => by show ξ (blockScalarDiagonal d.n z * g * y) = e * ξ (g * y); rw [mul_assoc]; exact he _⟩
    · rw [(h1 k d.n c).rt 0 ξ y 1, one_mul]
      exact hWy
  · have e : chX v (fun _ => 1) α = IwahoriForms.chU v α := by funext i t; simp [chX]
    rw [e]
    intro y' t g hy'
    show F (y' * dg t * g * gv v y) = _ * F (g * gv v y)
    rw [mul_assoc]; exact hEll.ind y' t _ hy'
  · obtain ⟨t', ht0, -, ht3⟩ := hkcj k v d.n ϖ.val (gv v y)⁻¹ ϖ.ne_zero
    refine ⟨t', ht0, fun κ hκ g => ?_⟩
    show F (g * κ * gv v y) = F (g * gv v y)
    have e : g * κ * gv v y = g * gv v y * ((gv v y)⁻¹ * κ * (gv v y)⁻¹⁻¹) := by group
    rw [e]
    exact hEll.rt _ (ht3 κ hκ).1 (valuation_lt_one_below_diagonal_of_mem_Kl hb hϖ1 (ht3 κ hκ)) _
  · intro m hm0
    funext g
    have hy' : gv v ((finitePlaceEmbedding v (gv v y))⁻¹ * y) = 1 := by rw [map_mul, map_inv, (hc.jF v _).2.1, inv_mul_cancel]
    have h5 := hemb k v d α ξ F hEll (m.mapDomain (· * gv v y)) (fun g => by
      rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
      have := congrFun hm0 g
      simpa only [WhittakerRays.act, mul_assoc, Pi.zero_apply] using this) (g * ((finitePlaceEmbedding v (gv v y))⁻¹ * y))
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)] at h5
    show WhittakerRays.act (m.mapDomain (finitePlaceEmbedding v)) (fun h => ξ (h * y)) g = 0
    rw [GeneralLinearForms.Proofs₂.RayIntegralEvaluation.act_map, ← h5]
    refine Finsupp.sum_congr fun x _ => ?_
    congr 2
    have c1 := cj1 hc v x _ hy'
    have c2 := cj1 hc v (gv v y) _ hy'
    rw [map_mul]
    calc g * finitePlaceEmbedding v x * y = g * (finitePlaceEmbedding v x * (finitePlaceEmbedding v (gv v y) * ((finitePlaceEmbedding v (gv v y))⁻¹ * y))) := by rw [mul_inv_cancel_left, mul_assoc]
      _ = g * (finitePlaceEmbedding v x * ((finitePlaceEmbedding v (gv v y))⁻¹ * y) * finitePlaceEmbedding v (gv v y)) := by rw [c2]; simp only [mul_assoc]
      _ = _ := by rw [c1]; simp only [mul_assoc]

end GeneralLinearForms.Proofs₂.LocalModelIwahori
