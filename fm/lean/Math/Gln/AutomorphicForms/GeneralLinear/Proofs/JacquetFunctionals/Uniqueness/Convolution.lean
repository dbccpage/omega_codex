import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Uniqueness.OpenCellDecomposition

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniquenessOpenCellFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem induced_apply_eq_bruhat_decomposition {L : List CharacterEntry} {F : GL (Fin (n + 1)) 𝕜 → ℂ} (hF : F ∈ NormalisedPrincipalSeries L) (g : GL (Fin (n + 1)) 𝕜) (h0 : g.val (Fin.last n) 0 ≠ 0) :
    F g = ch (L.getD n 0) (Units.mk0 _ h0) * mp (g.val (Fin.last n) 0) (-(n : ℂ) / 2) * F (up (Nat.le_succ n) (chh g) * sg (n + 1) * ur (cx g)) := by
  obtain ⟨y, t, hy, tl, tc, e⟩ := dec g h0
  conv_lhs => rw [e]
  rw [hF.2 y t _ hy, Fin.prod_univ_castSucc]
  have : ∀ i : Fin n, ch (L.getD (i.castSucc : Fin (n + 1)).val 0) (t i.castSucc) * mp (t i.castSucc).val ((((n + 1 : ℕ) : ℂ) - 1) / 2 - (i.castSucc : Fin (n + 1)).val) = 1 := by
    intro i
    obtain ⟨-, -, -, c1, m1, -⟩ := JacquetCharacterSmoothness.main 𝕜 (L.getD (i.castSucc : Fin (n + 1)).val 0) ((((n + 1 : ℕ) : ℂ) - 1) / 2 - (i.castSucc : Fin (n + 1)).val)
    rw [tc, c1, Units.val_one, m1, one_mul]
  rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_const_one, one_mul, tl]
  congr 2
  simp only [Fin.val_last, Units.val_mk0]
  congr 1
  push_cast; ring

theorem mp_half (d : 𝕜) : mp d (-1 / 2) * mp d (1 / 2) = 1 := by
  unfold mp; rw [← Complex.exp_add]; simp; ring_nf; simp

theorem extension_restriction_apply {L : List CharacterEntry} {F : GL (Fin (n + 1)) 𝕜 → ℂ} (hF : F ∈ NormalisedPrincipalSeries L) (g : GL (Fin (n + 1)) 𝕜) (h0 : g.val (Fin.last n) 0 ≠ 0) (y : Fin n → 𝕜) (β : (Fin n → 𝕜) → ℂ) :
    TT L (res F y) β g = F (g * ur (y - cx g)) * β (cx g) := by
  obtain ⟨-, -, -, c4⟩ := CellCoordinates.main JacquetUnipotentRow.main 𝕜 n g h0
  obtain ⟨d1, d2, d3⟩ := c4 (y - cx g)
  have h1 : (g * ur (y - cx g)).val (Fin.last n) 0 ≠ 0 := by rw [d1]; exact h0
  rw [induced_apply_eq_bruhat_decomposition hF _ h1, d2, d3, TT, dif_neg h0, JacquetFunctionals.res]
  have e : cx g + (y - cx g) = y := by abel
  have e2 : Units.mk0 _ h1 = Units.mk0 _ h0 := Units.ext d1
  rw [e, e2, d1]
  have := mp_half (chh g).val.det
  linear_combination (ch (L.getD n 0) (Units.mk0 _ h0) * mp (g.val (Fin.last n) 0) (-(n : ℂ) / 2) * F (up (Nat.le_succ n) (chh g) * sg (n + 1) * ur y) * β (cx g)) * this

theorem convolution_eq_zero_of_corner_eq_zero (L : List CharacterEntry) (φ : GL (Fin n) 𝕜 → ℂ) (β : (Fin n → 𝕜) → ℂ) (g : GL (Fin (n + 1)) 𝕜) (h0 : g.val (Fin.last n) 0 = 0) : TT L φ β g = 0 := by
  rw [TT, dif_pos h0]

def cv [MeasurableSpace 𝕜] (μ : Measure 𝕜) (F : GL (Fin (n + 1)) 𝕜 → ℂ) (B : (Fin n → 𝕜) → ℂ) (g : GL (Fin (n + 1)) 𝕜) : ℂ := ∫ z, F (g * ur z) * B z ∂Measure.pi fun _ => μ

theorem convolution_mem_inducedSpace [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] {L : List CharacterEntry} {F : GL (Fin (n + 1)) 𝕜 → ℂ} (hF : F ∈ NormalisedPrincipalSeries L) {B : (Fin n → 𝕜) → ℂ} (hB : IsSmoothCompactlySupported B) :
    cv μ F B ∈ NormalisedPrincipalSeries L := by
  obtain ⟨u1, -, -, -, -, -, -⟩ := JacquetUnipotentRow.main 𝕜 n
  refine ⟨fun g => ?_, fun y t g hy => ?_⟩
  · obtain ⟨Φ, hΦ, hΦ'⟩ := hF.1 g
    let m : (Fin (n + 1) → Fin (n + 1) → 𝕜) × (Fin n → 𝕜) → Fin (n + 1) → Fin (n + 1) → 𝕜 := fun p a b => ∑ c, p.1 a c * ((if c = b then 1 else 0) + if c = 0 then Fin.cases (motive := fun _ => 𝕜) 0 p.2 b else 0)
    have hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m := by
      refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ContDiff.sum fun c _ => ?_
      refine ((contDiff_apply_apply ℝ 𝕜 a c).comp contDiff_fst).mul (contDiff_const.add ?_)
      by_cases hc : c = 0
      · simp only [hc, if_true]
        induction b using Fin.cases with
        | zero => exact contDiff_const
        | succ b => exact (contDiff_apply ℝ 𝕜 b).comp contDiff_snd
      · simp only [hc, if_false]; exact contDiff_const
    have me : ∀ (X : Fin (n + 1) → Fin (n + 1) → 𝕜) z, of (m (X, z)) = of X * (ur z).val := by
      intro X z; ext a b
      rw [Matrix.mul_apply]
      simp only [m, of_apply, u1]
    refine ⟨fun X => ∫ z, Φ (m (X, z)) * B z ∂Measure.pi fun _ => μ, ?_, fun h => ?_⟩
    · refine par_int (Measure.pi fun _ => μ) (CellBlockDeterminant.open_det' (n + 1)) hB.2.isCompact (fun X z => Φ (m (X, z)) * B z) ?_ ?_
      · intro p x _ hx
        simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]
      · refine ContDiffOn.mul (hΦ.comp hm.contDiffOn ?_) (hB.1.comp contDiff_snd).contDiffOn
        rintro ⟨X, z⟩ ⟨hX, -⟩
        show (of (m (X, z))).det ≠ 0
        rw [me, Matrix.det_mul]
        exact mul_ne_zero hX (CellBlockCoordinates.det_val_ne_zero₂ _)
    · simp only [cv, MonoidHom.id_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only
      rw [mul_assoc g h, ← MonoidHom.id_apply (GL (Fin (n + 1)) 𝕜) (h * ur z), hΦ']
      congr 2
      have := me h.val z
      exact (congrArg (fun M : Matrix _ _ 𝕜 => (M : Fin (n + 1) → Fin (n + 1) → 𝕜)) this).symm
  · simp only [cv]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [mul_assoc (y * dg t) g, hF.2 y t _ hy, mul_assoc]

end GeneralLinearForms.Proofs₂.UniquenessOpenCellFormula
