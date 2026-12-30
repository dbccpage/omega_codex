import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.DualCoefficients.LastColumn

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.DualFourierCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ GeneralLinearForms.Proofs₂.FourierCoefficientContinuity GeneralLinearForms.Proofs₂.MatrixBlockEmbedding

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}

theorem keyK (hp : St_psi) (ha : St_avg) (hm : St_mat) (hw : InverseTransposeLongWeylRules) (c : k) (m0 : 0 < m) {φ : G k (m + 1) → ℂ} (cφ : Continuous φ) (iφ : IsInvariantRationalUnipotentFromRow 0 φ) (a : G k m) :
    avg (fun X : Blk (m + 1) 1 → Ad k => φ (th (uni X * ((wb m 1)⁻¹ * bl a 1 * wb m 1) * 1)) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (m + 1))))) =
      step (-c) m φ (up m.le_succ (th a)) := by
  have cF : Continuous fun X : Blk (m + 1) 1 → Ad k => φ (th (uni X * ((wb m 1)⁻¹ * bl a 1 * wb m 1) * 1)) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (m + 1)))) :=
    (cφ.comp (th_cont.comp ((uni_cont.mul continuous_const).mul continuous_const))).mul
      (continuous_conj.comp ((hp k).2.2.1.comp (continuous_const.mul ((sup_cont 0).comp uni_cont))))
  rw [avg_re ha (eB m) _ cF]
  have L := lin' ha (ColumnStepIntegrand (-c) m φ (up m.le_succ (th a))) (Hs_cont hp _ _ cφ _) (Hs_per hp hm _ _ iφ _) _ (dg fun _ => -1)
  refine Eq.trans ?_ L
  congr 1
  funext x
  have ev : ((dg fun _ : Fin m => (-1 : kˣ)).val.map (algebraMap k (Ad k))) *ᵥ x = -x := by
    funext a
    simp [dg, Matrix.diagonal_map, Matrix.mulVec_diagonal]
  have s1 := ((hw (Ad k) (m + 1)).2.2.2.1 _ (uni_uni (x ∘ eB m))).2
  rw [show wl (m + 1) * transposeInverse₃ (uni (x ∘ eB m) : G k (m + 1)) * wl (m + 1) = RankinSelbergDefinitions.col m (-x) from th_uni x,
    ((hm (Ad k) (m + 1)).col m (-x) 0).2.2 0, if_pos ⟨m0, m.lt_succ_self⟩] at s1
  rw [ev]
  unfold ColumnStepIntegrand
  rw [mul_one, th_mul hw, th_uni, show ((wb m 1)⁻¹ * bl a 1 * wb m 1 : G k (m + 1)) = nuA a from rfl, th_nuA hw, s1, map_neg, neg_mul_neg]

theorem S (hp : St_psi) (ha : St_avg) (hm : St_mat) (h1 : St_co1) (hw : InverseTransposeLongWeylRules) (hN : UnipotentFixedCoefficientProperties) (hord : EisensteinSums.St_ord) :
    ∀ (m : ℕ) (c : k) (φ : G k m → ℂ), Continuous φ → IsInvariantRationalUnipotentFromRow 0 φ → co c 0 (fun y => φ (th y)) 1 = co (-c) 0 φ 1 := by
  intro m
  induction m with
  | zero => intro c φ _ _; rw [(h1 k 0 c).top 0 _ (by omega), (h1 k 0 (-c)).top 0 _ (by omega), th_one hw]
  | succ m ih =>
    intro c φ cφ iφ
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · rw [(h1 k 1 c).top 0 _ (by omega), (h1 k 1 (-c)).top 0 _ (by omega), th_one hw]
    have iθ : IsInvariantRationalUnipotentFromRow 0 fun y : G k (m + 1) => φ (th y) := fun γ g hγ => by
      show φ (th (rat γ * g)) = φ (th g)
      have e : th (rat γ : G k (m + 1)) = rat (th γ) := by
        obtain ⟨w1, w2⟩ := (hw k (m + 1)).2.2.2.2.2 (Ad k) (algebraMap k (Ad k))
        unfold th rat
        rw [map_mul, map_mul, w1, w2]
      rw [th_mul hw, e]
      exact iφ _ _ (((hm k (m + 1)).z0 _).1.1 ((hw k (m + 1)).2.2.2.1 γ (((hm k (m + 1)).z0 γ).1.2 hγ)).1)
    rw [hord k m 1 c (fun y => φ (th y)) 1 (cφ.comp th_cont) iθ, (h1 k 1 c).top 0 _ (by omega)]
    simp only [keyK hp ha hm hw c m0 cφ iφ]
    have s := (h1 k (m + 1) (-c)).step m φ m0 (by omega)
    rw [(h1 k (m + 1) (-c)).top m φ le_rfl] at s
    obtain ⟨c2, q2, -⟩ := hN k (m + 1) (-c) φ cφ iφ (m - 1)
    rw [s] at c2 q2
    rw [ih c (fun d => step (-c) m φ (up m.le_succ d)) (c2.comp up_cont) (fun γ g hγ => by
      show step (-c) m φ (up m.le_succ (rat γ * g)) = _
      rw [map_mul, show up m.le_succ (rat γ : G k m) = rat (up m.le_succ γ) from (((hm k (m + 1)).map (Ad k) (algebraMap k (Ad k))).2.1 m m.le_succ γ).symm]
      exact q2 _ _ ((((hm k (m + 1)).up m m.le_succ γ).2.1 0 (Nat.zero_le m)).2 hγ))]
    have := lastc h1 (-c) φ (m - 1) 0 (by omega) 1
    rw [map_one] at this
    exact this.symm

theorem main : AdelicAnalysis.St_cmp → AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.UnipotentFixedCoefficientProperties → EisensteinSums.St_ord → WhittakerOfDualFunction := by
  intro _ _ hp ha hm h1 hw _ hN hord k _ _ _ n c Φ cΦ iΦ g
  refine ⟨?_, (dlt hp ha hm h1 hN c cΦ iΦ n 0 (zero_add n) g).symm⟩
  have i0 : IsInvariantRationalUnipotentFromRow 0 Φ := rationalInvariant_of_le (Nat.zero_le n) iΦ
  obtain ⟨w1, -, w3, -, -, w6⟩ := hw (Ad k) n
  have s := S hp ha hm h1 hw hN hord n c (fun y => Φ (y * (wl n * transposeInverse₃ g))) (cΦ.comp (continuous_id.mul continuous_const))
    (fun γ x hγ => by
      show Φ (rat γ * x * _) = Φ (x * _)
      rw [mul_assoc]; exact i0 _ _ hγ)
  rw [(h1 k n (-c)).rt 0 Φ _ 1, one_mul] at s
  rw [← s, ← one_mul g, ← (h1 k n c).rt 0 (Φ ∘ transposeInverse₃) g 1, one_mul]
  congr 1
  funext y
  show Φ (transposeInverse₃ (y * g)) = Φ (wl n * transposeInverse₃ y * wl n * (wl n * transposeInverse₃ g))
  rw [show wl n * transposeInverse₃ y * wl n * (wl n * transposeInverse₃ g) = wl n * transposeInverse₃ y * (wl n * wl n) * transposeInverse₃ g by group, w3, mul_one, mul_assoc, ← (w1 y g).1,
    show (wl n : G k n) = rat (wl n) from (((hw k n).2.2.2.2.2 (Ad k) (algebraMap k (Ad k))).1).symm]
  exact (iΦ _ _ ((hm k n).z0 _).2.2.2.2.1).symm

end GeneralLinearForms.Proofs₂.DualFourierCoefficients
