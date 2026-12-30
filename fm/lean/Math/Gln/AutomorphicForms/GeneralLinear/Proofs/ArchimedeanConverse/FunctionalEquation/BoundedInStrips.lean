import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.FunctionalEquation.DiagonalSigns

open NumberField IsDedekindDomain RamanujanSelberg Complex MeasureTheory Matrix Filter
open scoped Classical ENNReal Matrix.Norms.Operator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.GammaGlobalFunctionalEquation

namespace GeneralLinearForms.Proofs₂.FunctionalEquationBoundedInStrips

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem up_cont (m : ℕ) : Continuous (up m.le_succ : G k m → G k (m + 1)) := by
  apply Continuous.units_map
  exact continuous_const.add ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_mul continuous_const)

theorem conv (hb : St_base) (hd : WhittakerOfDualFunction) (m : ℕ) (Φ' : G k (m + 1) → ℂ) (w : G k m → ℂ) (cΦ : Continuous Φ') (iΦ : IsInvariantRationalUnipotentFromRow (m + 1) Φ')
    (cw : Continuous w) (iw : IsInvariantRationalUnipotentFromRow m w) (u : ℂ) :
    ∫ h, co (-1) 0 Φ' (up m.le_succ h) * co 1 0 w h * exp (u * lnd h) ∂qm k m 0 =
      ∫ h, co 1 0 Φ' (up m.le_succ h) * co (-1) 0 w h * exp (u * lnd h) ∂qm k m 0 := by
  have hC := GeneralLinearForms.Proofs₂.FourierCoefficientContinuity.main hb.psi hb.avg hb.mat hb.co1
  have hT := GeneralLinearForms.Proofs₂.EulerFactorisationTranslation.main hb.mat hb.om hb.trans (GeneralLinearForms.Proofs₂.AdelicUnipotentModulus.main hb.sa hb.mat hb.qm hb.om hb.uni)
  have C1 := hC k (m + 1) 1 Φ' (m + 1) cΦ iΦ 0 (Nat.zero_le _)
  have C2 := hC k m (-1) w m cw iw 0 (Nat.zero_le _)
  have e : ∀ h, co (-1) 0 Φ' (up m.le_succ h) * co 1 0 w h =
      (fun h => co 1 0 Φ' (up m.le_succ h) * co (-1) 0 w h) (dg (fun i : Fin m => (-1) ^ (m + i.val)) * h) := by
    intro h
    have a1 := ((hd k (m + 1) 1 Φ' cΦ iΦ) (up m.le_succ h)).2
    have a2 := ((hd k m (-1) w cw iw) h).2
    rw [neg_neg] at a2
    rw [a1, a2, id1 hb.mat, id2 hb.mat, mul_assoc, mul_assoc, co_cen hb.mat _ _ _ _ iΦ, co_cen hb.mat _ _ _ _ iw, ← map_mul]
  simp_rw [e]
  have p0 : psi (0 : Ad k) = 1 := by
    have := (hb.psi k).2.2.2.1 0
    rwa [map_zero] at this
  have hz : IsInvariantUnipotentTrivialColumns 0 (fun h : G k m => co 1 0 Φ' (up m.le_succ h) * co (-1) 0 w h) := by
    intro y g hy
    have hu : Uni y := ((hb.mat (Ad k) m).z0 y).2.1.mpr hy
    have h1 : IsUnipotentTrivialColumns₂ 1 y := ((hb.mat (Ad k) m).z0 y).2.2.1.mp hu
    show co 1 0 Φ' (up m.le_succ (y * g)) * co (-1) 0 w (y * g) = co 1 0 Φ' (up m.le_succ g) * co (-1) 0 w g
    rw [map_mul, C1.2.2.1 _ _ (((hb.mat (Ad k) (m + 1)).up m m.le_succ y).2.2.1 1 h1), C2.2.2.1 _ _ h1,
      ((hb.mat (Ad k) (m + 1)).up m m.le_succ y).2.2.2.1 0]
    have : psi (algebraMap k (Ad k) 1 * SymmetricFunctions.sup 0 y) * psi (algebraMap k (Ad k) (-1) * SymmetricFunctions.sup 0 y) = 1 := by
      rw [← (hb.psi k).1, ← add_mul, ← map_add]; simp [p0]
    linear_combination (co 1 0 Φ' (up m.le_succ g) * co (-1) 0 w g) * this
  have hm : Measurable (fun h : G k m => co 1 0 Φ' (up m.le_succ h) * co (-1) 0 w h) := ((C1.1.comp (up_cont m)).mul C2.1).measurable
  refine (hT k m (fun h : G k m => co 1 0 Φ' (up m.le_succ h) * co (-1) 0 w h) (fun i : Fin m => (-1) ^ (m + i.val)) u hm hz).2.trans ?_
  have l0 : ∀ i : Fin m, ln ((-1 : (Ad k)ˣ) ^ (m + i.val)) = 0 := fun i => by rw [← um, (hb.ln k).rat]
  have l1 : lnd (dg (fun i : Fin m => (-1) ^ (m + i.val)) : G k m) = 0 := by rw [diagonal_signs_eq_rat hb.mat]; exact (hb.om k m).lnd.2.2 _
  simp [l0, l1]

theorem main : ConverseTheoremPreliminaries.St_base → ReductionTheory.St_right → ReductionTheory.ReductionTheoryDef5 → GammaMultiplicativity.GlobalIntegralUnfoldingFarRight → GammaMultiplicativity.St_lap → GammaMultiplicativity.WhittakerOfDualFunction → GlobalFunctionalEquationSuccRank := by
  intro hb hright hunim hfeR hlap hd k _ _ _ m Φ v u₁ hG hG' cv hbd iv
  obtain ⟨C, hC⟩ := hbd
  have hti : Continuous (transposeInverse₃ : G k m → G k m) := (hunim k m).2.1
  have iw : IsInvariantRationalUnipotentFromRow m (v ∘ transposeInverse₃) := by
    intro γ g _
    show v (transposeInverse₃ (rat γ * g)) = v (transposeInverse₃ g)
    rw [transposeInv_mul_distrib]
    have : transposeInverse₃ (rat γ : G k m) = rat (transposeInverse₃ γ) := (map_transposeInv_comm _ γ).symm
    rw [this]
    exact iv _ _ (((hb.mat k m).z0 _).2.2.2.2.1)
  obtain ⟨E, σ, hBS, hE⟩ := exists_functional_equation_bounded_strips hb.om hb.ln hb.mat hunim hright hb.trans hlap hfeR k m 1 Φ v 1 0 u₁ one_ne_zero hG hG'
    ⟨cv, C, fun g => by simpa using hC g⟩ ⟨cv.comp hti, C, fun g => by simpa using hC (transposeInverse₃ g)⟩ iv
    ⟨continuous_const, fun z => by simp, fun x => by simp⟩
  have t1 : GammaMultiplicativity.tw v (1 : (Ad k)ˣ →* ℂ) = v := by funext h; simp [GammaMultiplicativity.tw]
  have t2 : GammaMultiplicativity.tw (v ∘ transposeInverse₃) (ci (1 : (Ad k)ˣ →* ℂ)) = v ∘ transposeInverse₃ := by funext h; simp [GammaMultiplicativity.tw, ci]
  refine ⟨E, σ, hBS, fun s hs => ⟨?_, ?_⟩⟩
  · rw [(hE s hs).1]; unfold UnfoldedPairIntegral; rw [t1]; rfl
  · rw [(hE s hs).2]; unfold UnfoldedPairIntegral; rw [t2]
    show ∫ h, co 1 0 (Φ ∘ transposeInverse₃) (up m.le_succ h) * co (-1) 0 (v ∘ transposeInverse₃) h * exp ((s - 1 / 2) * lnd h) ∂qm k m 0 =
      ∫ h, co 1 0 Φ (wl (m + 1) * transposeInverse₃ (up m.le_succ h)) * co 1 0 (v ∘ transposeInverse₃) h * exp ((s - 1 / 2) * lnd h) ∂qm k m 0
    rw [← conv hb hd m _ _ hG'.cont hG'.inv (cv.comp hti) iw]
    congr 1; funext h
    have := ((hd k (m + 1) (-1) Φ hG.cont hG.inv) (up m.le_succ h)).1
    rw [neg_neg] at this
    rw [this]

end GeneralLinearForms.Proofs₂.FunctionalEquationBoundedInStrips
