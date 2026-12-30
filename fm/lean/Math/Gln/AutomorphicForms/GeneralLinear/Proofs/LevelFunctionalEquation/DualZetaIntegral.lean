import Gln.AutomorphicForms.GeneralLinear.Proofs.LevelFunctionalEquation.ConstantZetaIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelRankinSelbergEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
open GeneralLinearForms.Proofs₂.ConverseTheoremData
open GeneralLinearForms.Proofs₂.ConverseTestMeasure (cS_spec)
open GeneralLinearForms.Proofs₂.ZetaIntegralFiniteParts (localComponent_longWeyl_mul_transposeInv invariant_comp_transposeInv)
open GeneralLinearForms.Proofs₂.TestFunctionConstruction (localComponent_upperBlock)
open GeneralLinearForms.Proofs₂.SphericalHeckeTranslates (transposeInv_mul₆ transposeInv_transposeInv₇)

theorem dualZeta_bd {S : Finset (Pl k)} {b₁ κ'' : G k m → ℂ} {zb : ℂ → ℂ} (hZ : LevelCuts.IsNonnegativeFiniteZetaSum S b₁ κ'' zb) {Bd : ℝ}
    (hs : ∀ h, IsTrivialOffPlaces S h → b₁ h ≠ 0 → lnd h ≤ Bd) (e₀ : ℂ) :
    (∃ C : ℝ, ∀ s : ℂ, 1 ≤ s.re → ‖e₀ * zb s‖ ≤ C * Real.exp (Bd * s.re)) ∧ IsFiniteExponentialSum (fun s => e₀ * zb s) := by
  obtain ⟨N', c, y, hc, hz, -⟩ := hZ
  refine ⟨⟨‖e₀‖ * (∑ j, ‖(c j : ℂ) * b₁ (y j) * κ'' (y j)‖) * Real.exp (-Bd / 2), fun s hs1 => ?_⟩,
    N', fun j => e₀ * ((c j : ℂ) * b₁ (y j) * κ'' (y j)) * cexp (-(lnd (y j) / 2)), fun j => lnd (y j), fun s => ?_⟩
  · have key : ∀ j, ‖(c j : ℂ) * b₁ (y j) * κ'' (y j) * cexp ((s - 1 / 2) * lnd (y j))‖ ≤
        ‖(c j : ℂ) * b₁ (y j) * κ'' (y j)‖ * (Real.exp (-Bd / 2) * Real.exp (Bd * s.re)) := fun j => by
      rw [norm_mul, Complex.norm_exp]
      by_cases h0 : b₁ (y j) = 0
      · simp [h0]
      · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [← Real.exp_add, Real.exp_le_exp]
        have e : ((s - 1 / 2) * (lnd (y j) : ℂ)).re = (s.re - 1 / 2) * lnd (y j) := by simp
        rw [e]
        have := hs _ (hc j).2 h0
        nlinarith
    rw [hz, norm_mul]
    calc ‖e₀‖ * ‖∑ j, (c j : ℂ) * b₁ (y j) * κ'' (y j) * cexp ((s - 1 / 2) * lnd (y j))‖
        ≤ ‖e₀‖ * ∑ j, ‖(c j : ℂ) * b₁ (y j) * κ'' (y j)‖ * (Real.exp (-Bd / 2) * Real.exp (Bd * s.re)) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => key j)) (norm_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  · show e₀ * zb s = _
    rw [hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : cexp ((s - 1 / 2) * lnd (y j)) = cexp (-(lnd (y j) / 2)) * cexp (lnd (y j) * s) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [this]; ring

theorem dualZeta_functionalEquation [IsTotallyReal k] [AdeleTopologyProperties k] (hb : ConverseTheoremPreliminaries.St_base) (hW : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules) (hcoL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (hd : GammaMultiplicativity.WhittakerOfDualFunction) (hgS : ArchimedeanConverse.GaugeUnderDiagonalSigns) (hgF : ArchimedeanConverse.WhittakerRestrictionGauge₂)
    (hfeB : ArchimedeanConverse.GlobalFunctionalEquationSuccRank) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (hA : ∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) {S : Finset (Pl k)} {M₁ : (Ad k)ˣ} {a : Sys k}
    {β : (k →+* ℂ) → List CharacterEntry} {κ sh : G k (m + 1) → ℂ} {μ : G k (m + 1) →₀ ℂ} {u₀ : Pl k} (hUS : WhittakerRays.IsUnramifiedCharacterOff (1 : k) S) (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces S y)
    (hsh : IsSphericalWhittakerOff 1 S a sh) (hfac : ∀ y x, IsTrivialOffPlaces S y → EisensteinSums.IsTrivialAtInfinityAndOn S x → κ (y * x) = κ y * sh x)
    (wa : IsWhittakerTypeWeight S 1 (fun h : G k m => act μ (fun g => κ (EisensteinSums.cS S g)) (uh (EisensteinSums.cS S h))))
    (wb : IsWhittakerTypeWeight S (-1) (fun h : G k m => act μ (fun g => κ (EisensteinSums.cS S g)) (wl (m + 1) * transposeInverse₃ (uh (EisensteinSums.cS S h)))))
    (hΘ : ∀ Θ : G k (m + 1) → ℂ, Continuous Θ → IsInvariantRationalUnipotentFromRow (m + 1) Θ → Lev Set.univ M₁ Θ →
      ColumnMeansVanishOn 1 {g | IsUnipotentFromRow m (gv u₀ g)} (act μ Θ) ∧ ColumnMeansVanishOn 1 {g | IsUnipotentFromRow m (gv u₀ g)} (act μ Θ ∘ transposeInverse₃)) (h0 : 0 < m) (φ : G k m → ℂ) (hφ : IsCuspForm φ) (M' : (Ad k)ˣ) (b : Sys k)
    (κ' : G k m → ℂ) :
    FEg A ⟨m, h0, φ, hφ⟩ S M' b κ' sh (fun h : G k m => act μ (fun g => κ (EisensteinSums.cS S g)) (uh (EisensteinSums.cS S h)))
      (fun h : G k m => act μ (fun g => κ (EisensteinSums.cS S g)) (wl (m + 1) * transposeInverse₃ (uh (EisensteinSums.cS S h)))) {w | ∃ Θ, IsFactorisableAutomorphic A S M₁ a β κ w Θ} := by
  have C := hb.cmp k (m + 1)
  intro w hw v W' hv
  obtain ⟨Θ, ⟨r, hMG⟩, hInv, -, -, -, -, hLevΘ, hFct, -, hWC⟩ := hw
  have K := coK hb A hA S μ hμ Θ κ sh w hFct hfac hsh.dep (hcoL k (m + 1) 1 0 μ Θ hMG.1)
  have gg := hgF k m S a sh w _ _ hUS hsh (fun τ => (hWC τ).1.1) wa wb
  have e1 : (fun h : G k m => co (1 : k) 0 (act μ Θ) (uh h)) = rs (ArchimedeanConverse.WhittakerProduct₂ w sh) (fun h => act μ (fun g => κ (EisensteinSums.cS S g)) (uh (EisensteinSums.cS S h))) :=
    funext fun h => by rw [K, cS_up hb]; rfl
  have e2 : (fun h : G k m => du (co (1 : k) 0 (act μ Θ)) (uh h)) =
      rs (du (ArchimedeanConverse.WhittakerProduct₂ w sh)) (fun h => act μ (fun g => κ (EisensteinSums.cS S g)) (wl (m + 1) * transposeInverse₃ (uh (EisensteinSums.cS S h)))) :=
    funext fun h => by
      show co (1 : k) 0 (act μ Θ) (wl (m + 1) * transposeInverse₃ (uh h)) = ArchimedeanConverse.WhittakerProduct₂ w sh (wl (m + 1) * transposeInverse₃ (uh h)) * _
      rw [K]
      congr 1
      exact act_eq C S μ κ fun v hv => by
        rw [(cS_spec C S _).2, if_pos hv, localComponent_longWeyl_mul_transposeInv hW, localComponent_longWeyl_mul_transposeInv hW, localComponent_upperBlock hb.mat, localComponent_upperBlock hb.mat, (cS_spec (hb.cmp k m) S h).2, if_pos hv]
  have cΦ := act_cont μ Θ hMG.1
  have iΦ := act_inv μ Θ _ hInv
  have Gd1 : GammaMultiplicativity.Gd u₀ 1 (act μ Θ) := ⟨cΦ, iΦ, (hΘ Θ hMG.1 hInv hLevΘ).1, by
    have : GammaMultiplicativity.wH 1 (act μ Θ) = _ := e1
    rw [this]; exact gg.1⟩
  have Gd2 : GammaMultiplicativity.Gd u₀ 1 (act μ Θ ∘ transposeInverse₃) := ⟨cΦ.comp (hb.unimodular₂ k (m + 1)).2.1,
    invariant_comp_transposeInv hW _ fun γ g => iΦ γ g ((hb.mat _ (m + 1)).z0 γ).2.2.2.2.1, (hΘ Θ hMG.1 hInv hLevΘ).2, by
    have e3 : GammaMultiplicativity.wH 1 (act μ Θ ∘ transposeInverse₃) = fun h => 1 * rs (du (ArchimedeanConverse.WhittakerProduct₂ w sh)) (fun h => act μ (fun g => κ (EisensteinSums.cS S g)) (wl (m + 1) * transposeInverse₃ (uh (EisensteinSums.cS S h))))
        (dg (sv (Ad k) m) * h) := funext fun h => by
      show co (1 : k) 0 (act μ Θ ∘ transposeInverse₃) (uh h) = _
      rw [(hd k (m + 1) 1 _ cΦ iΦ (uh h)).1, (hd k (m + 1) 1 _ cΦ iΦ _).2, one_mul, ← e2]
      show _ = co (1 : k) 0 (act μ Θ) (wl (m + 1) * transposeInverse₃ (uh (dg (sv (Ad k) m) * h)))
      congr 1
      rw [map_mul, transposeInv_mul₆, ← mul_assoc, ← mul_assoc, sgn hb.mat]
    rw [e3]
    exact hgS k m _ (sv (Ad k) m) 1 (fun i => neg_one_pow_eq_or _ _) gg.2.2.1⟩
  obtain ⟨hc, -, -⟩ := hv.1
  obtain ⟨E, σ, hE, hs⟩ := hfeB k m (act μ Θ) v u₀ Gd1 Gd2 hc.cont hc.bdd (fun γ g _ => hc.inv γ g)
  rw [e1, e2] at hs
  exact ⟨E, σ, hE, hs⟩

end GeneralLinearForms.Proofs₂.LevelRankinSelbergEquation
