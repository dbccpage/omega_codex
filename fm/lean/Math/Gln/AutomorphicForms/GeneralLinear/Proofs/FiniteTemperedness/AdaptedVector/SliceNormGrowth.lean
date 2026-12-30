import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.AdaptedVector.TermBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_good
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction

open GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.FactorisationAtPlaces

variable {k : Type} [Field k] [NumberField k] {n m : ℕ} {v : Pl k} [AdeleTopologyProperties k]

theorem grow (B : St_base) (h4 : MirabolicExpansion.CoefficientFourierRelation) (hfkl : LocalWhittakerFactorHasLevel) (hP : GlobalIntegralFactorisation₂) (hwh : ConverseTheoremPreliminaries.WhittakerReplacementInIntegral) (heM : ClassAdmissibility.St_eM) (hclA : ClassAdmissibility.ClassFiniteTranslateCombination) (hlev : LevelIffLocalLevel) (hssm : FiniteTemperedness.LevelVectorSumOfSimpleVectors) (hi : SymmetricFunctions.LocalIwasawaDecomposition₃)
    (hpc : PoincareParseval.AllPlaceFactorProperties) (hpcF : PoincareParseval.FinitePlaceFactorExists) (hn : PoincareParseval.UnipotentQuotientFiniteMeasure) (hten : PoincareParseval.TensorProductAdapted) (hcut : PoincareParseval.St_cut) (hPP : PoincareParseval.AdaptedWeightedL2Inequality)
    (h : 0 < m) {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k} (hl : LabelledPrincipalSeries.IsUniformiserAndLevel v ϖ t) {D : ℕ}
    {W : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (W1 : IsLocalWhittakerType v 1 W) (W2 : IsRightCongruenceInvariant t W) (W3 : Sp ϖ D W) (Δ : AuxiliaryPlaceData k) (hΔ : Δ.IsAdmissibleAuxiliaryPlaces) (u0 : Δ.u₀ ≠ v) (u1 : Δ.u₁ ≠ v) (u2 : Δ.u₂ ≠ v)
    {b : G k m → ℂ} (hb : IsAdapted₂ Δ b) (b1 : b 1 ≠ 0) (k₀ : ℤ) (N : ℕ) (C : ℝ) {r Q : ℝ} (hQ : 0 ≤ Q)
    (hE : ∀ φ hφ, InCuspidalClass ⟨m, h, φ, hφ⟩ φ → IwahoriForms.IwX Δ.u₁ Δ.t Δ.ξ φ → ∀ ψ w κ, InCuspidalClass ⟨m, h, φ, hφ⟩ ψ → WhittakerFactorsAtPlace₂ v (-1) ψ w κ → EventuallyRecurrentNoZeroInDisc r (AdaptedFunctions.cf v ϖ W w))
    (h42 : ∀ φ' hφ', ∀ w' ∈ LocalFunctionSpan v (-1) ⟨m, h, φ', hφ'⟩ t, EventuallyRecurrentNoZeroInDisc r (AdaptedFunctions.cf v ϖ W w') →
      ∀ j : ℕ, ‖AdaptedFunctions.cf v ϖ W w' (k₀ + j)‖ ^ 2 * Q ^ j ≤ C * ((j : ℝ) + 1) ^ (2 * N) * ∑ i ∈ Finset.range N, ‖AdaptedFunctions.cf v ϖ W w' (k₀ + i)‖ ^ 2)
    {h₀} (hW0 : W (up m.le_succ h₀) ≠ 0) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ j : ℕ, (AdaptedFunctions.cf v ϖ W (fun h => conj (W (up m.le_succ h))) (k₀ + j)).re * Q ^ j ≤ C' * ((j : ℝ) + 1) ^ (2 * N) := by
  obtain ⟨P, hs, hjπ, hAp⟩ := hpcF k v
  obtain ⟨hj, hπ⟩ := hjπ m
  have A := hpc k _ P m
  have q0 : 0 < q v := by linarith [q_gt v]
  have T := fun j => hten k _ P m Δ b (fj W j) (hAp _ u0) (hAp _ u1) (hAp _ u2) hb
  have Ad' : ∀ j, IsAdapted₂ Δ (P.placeTensor (fj W j) b) := fun j => (T j).1 ((lt_fj_of_lt B W2 j).cont B hl.2.1)
    (fun y g hy => by beta_reduce; rw [wh_fj_of_wh B W1 j y g hy, hs, map_one, one_mul]) (cn_fj_of_wh_of_sp B hi hl.1 W1 W3 j)
  have I := fun j => sq_int B hn (Ad' j).cont (Ad' j).ne (Ad' j).cn
  obtain ⟨z, z0, hz⟩ := nrm P hs hj hπ A B hP hn hl.1 hl.2.1 W1 W2 W3 hb.cont hb.ne I
  have z1 : z ≠ 0 := by
    obtain ⟨l, ⟨y, x, hy, hx, rfl⟩, -⟩ := hi k v m ϖ hl.1 h₀
    rw [mul_assoc, map_mul, W1 _ _ (uni_up B hy).1] at hW0
    refine fun e => pos B hn (Ad' (∑ i, l i)).cont (ne_nrm B (Ad' _).ne) (I _) (g₀ := P.j (dg (fun i => ϖ ^ l i) * x)) ?_ (by rw [hz, e, mul_zero])
    unfold AdelicFactorPlace.placeTensor
    rw [A.pj, A.off.2.2.1, fj_diagonal_mul_eq_ite B hl.1 W _ l hx, if_pos rfl]
    exact mul_ne_zero (right_ne_zero_of_mul hW0) b1
  have p : ∀ j, 0 ≤ ∫ g, ‖P.placeTensor (fj W j) b g‖ ^ 2 ∂qm k m 0 := fun j => integral_nonneg fun x => by positivity
  refine ⟨(∑ i : Fin N, ∫ g, ‖P.placeTensor (fj W (k₀ + (i : ℕ))) b g‖ ^ 2 ∂qm k m 0) * |C| / z, div_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => p _) (abs_nonneg _)) z0, fun j => ?_⟩
  have pQ : 0 ≤ Q ^ j := by positivity
  have pC : 0 ≤ |C| * ((j : ℝ) + 1) ^ (2 * N) := by positivity
  have K := hPP k m h Δ (Fin N) _ (fun i => P.placeTensor (fj W (k₀ + (i : ℕ))) b) (fun _ => ENNReal.ofReal (Q ^ j)) (fun _ _ => ENNReal.ofReal (|C| * ((j : ℝ) + 1) ^ (2 * N))) hΔ (Ad' (k₀ + j)) (fun i => Ad' _)
    measurable_const (fun _ => measurable_const) fun t' φ d₀ d ht' ⟨hφ, hCl, _⟩ hI hd₀ hd => ?_
  · beta_reduce at K
    rw [lintegral_enorm_sq_mul_const (I _) pQ, Finset.sum_congr rfl fun i _ => lintegral_enorm_sq_mul_const (I _) pC, ← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (p _) pC,
      ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => mul_nonneg (p _) pC), hz, ← Finset.sum_mul] at K
    rw [div_mul_eq_mul_div, le_div_iff₀ (lt_of_le_of_ne z0 z1.symm)]
    linarith
  refine dens hd₀.1 (fun i => (hd i).1) (((k₀ + j : ℤ) : ℝ) * Real.log (q v)) (fun i => ((k₀ + (i : ℕ) : ℤ) : ℝ) * Real.log (q v)) pQ pC fun ρ hρ => ?_
  obtain ⟨c1, c2, -⟩ := hcut k m Δ b t' hΔ ht' hb
  have cl : Continuous fun g : G k m => ρ (lnd (P.off g)) := hρ.comp ((B.om k m).lnd.1.comp A.cont.2.2)
  have e1 : ∀ j g, fj W j (gv v g) * (unipotentSaturationCutoff Δ.u₂ t' b (P.off g) * ρ (lnd (P.off g))) = unipotentSaturationCutoff Δ.u₂ t' (P.placeTensor (fj W j) b) g * ρ (lnd (P.off g)) := fun j g => by
    rw [(T j).2.1, AdelicFactorPlace.placeTensor, hπ, mul_assoc]
  obtain ⟨w, hw, hEw, hI⟩ := hyp B h4 hfkl hP hwh heM hclA hlev hssm (hj ▸ A.cont.1) hl W1 W2 W3 hCl (hE φ hφ hCl hI) (b := fun g => unipotentSaturationCutoff Δ.u₂ t' b (P.off g) * ρ (lnd (P.off g)))
    ((c1.comp A.cont.2.2).mul cl) (fun x g => by beta_reduce; rw [off_j P hj A]) (fun y g hy => by
      beta_reduce
      rw [logNormDet_off_unipotent_mul P A B y g hy]
      linear_combination ρ (lnd (P.off g)) * off_ne P hs hπ A B c2 y g hy) fun j => by
      obtain ⟨d1, d2, d3, -⟩ := hcut k m Δ _ t' hΔ ht' (Ad' j)
      simp only [e1]
      exact intg hn (d1.mul cl) (fun y g hy => by rw [norm_mul, norm_mul, ne_nrm B d2 y g hy, logNormDet_off_unipotent_mul P A B y g hy])
        (d3.imp fun Ω h => ⟨h.1, fun g hg => h.2 g (left_ne_zero_of_mul hg)⟩)
  have e2 : ∀ (j : ℤ) (e : ℝ → ℂ), Den (fun g => unipotentSaturationCutoff Δ.u₂ t' (P.placeTensor (fj W j) b) g * φ g) e → ∫ x, e x * ρ (x + j * Real.log (q v)) = AdaptedFunctions.cf v ϖ W w j := fun j e he => by
    rw [he.2 (fun x => ρ (x + j * Real.log (q v))) (hρ.comp (continuous_id.add continuous_const)), ← hI j]
    congr 1; funext g
    beta_reduce
    rw [(T j).2.1, AdelicFactorPlace.placeTensor, hπ]
    by_cases hg : ‖(gv v g).val.det‖ = q v ^ (-j)
    · rw [lnd_add_mul_log_eq_lnd_off P hj hπ A B g j hg]; ring
    · rw [fj, if_neg hg]; simp
  rw [e2 _ _ hd₀, Finset.sum_congr rfl fun i _ => congrArg (‖·‖ ^ 2) (e2 _ _ (hd i))]
  refine (h42 φ hφ w hw hEw j).trans ?_
  rw [Finset.sum_range]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (Finset.sum_nonneg fun _ _ => by positivity)

end GeneralLinearForms.Proofs₂.FiniteTemperedness_good
