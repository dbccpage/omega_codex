import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.UnipotentFolding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFourierUnfoldedIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem detUnit_unipotent_mul (y x : GL (Fin n) 𝕜) (hy : Uni y) : dt (y * x) = dt x := by
  have h1 : y.val.det = 1 := by
    rw [Matrix.det_of_upperTriangular]
    · exact Finset.prod_eq_one fun i _ => by rw [hy i i le_rfl, if_pos rfl]
    · intro a b hab
      have h : b < a := hab
      rw [hy a b h.le, if_neg (ne_of_gt h)]
  apply Units.ext
  show (y * x).val.det = x.val.det
  rw [Units.val_mul, Matrix.det_mul, h1, one_mul]

theorem main : ModulusCharacterKernelRules → WhittakerTypeRightTranslate → St_gi → MatrixSchwartzFourierInversion → ArchimedeanWhittakerIntegrals.St_r1 → St_fold → UnipotentFoldingHaar → UnipotentFoldingSelfDual → St_i2 → St_p1 := by
  intro hch hwtr hgi hfm hr1 hfold hyp468 pairFactor_bound hi2 𝕜 _ _ _ μ hSD m W kL kR hW _ hkR hFE a Ψ
  have hμ := hSD.1
  obtain ⟨-, -, -, -, -, -, -, hK⟩ := hch 𝕜
  have ex : (((m + 1 : ℕ) : ℝ) - 1) / 2 = (m : ℝ) / 2 := by push_cast; ring
  have h1 := hFE a Ψ 1
  simp only [one_mul, MonoidHom.id_apply, ex] at h1
  obtain ⟨r1, r2⟩ := hr1 𝕜 μ hμ (m + 1) Ψ W kR a
  simp only [ex] at r1 r2
  rw [h1, r1]
  have kd : IsRapidDecayAtZeroAndInfinity fun t : 𝕜ˣ => kR (a * t) := (hK kR hkR).2.2.1 a
  have lg : LG (MonoidHom.id (GL (Fin (m + 1)) 𝕜)) W := ((hwtr 𝕜 μ hμ (m + 1) 1 W 1).1 hW).2
  obtain ⟨Ψ', hΨ', -⟩ := hfm 𝕜 μ hSD (m + 1) Ψ
  refine hfold 𝕜 μ hμ (m + 1) (fun x => W x * kR (a * dt x) * (md (dt x).val ^ ((m : ℝ) / 2) : ℝ)) (f1 μ Ψ) (f2 μ Ψ) ?_ ?_ ?_ ?_
  · intro y x hy
    rw [detUnit_unipotent_mul y x hy, hW.2.1 y x hy, one_mul]; ring
  · refine r2.1 ?_
    obtain ⟨σ, -, -, -, h4⟩ := hgi 𝕜 μ hμ (m + 1) (GL (Fin (m + 1)) 𝕜) (MonoidHom.id _) W lg ((((m + 1 : ℕ) : ℝ) + 1) / 2) Ψ' 1
    have := (h4 _ kd).2
    have e : (fun y : GL (Fin (m + 1)) 𝕜 => MatrixFourierTransform₂ μ Ψ y.val * W y⁻¹ * kR (a / dt y) * (md (dt y).val ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2) : ℝ)) =
        fun x => Ψ' x.val * W (1 * (MonoidHom.id (GL (Fin (m + 1)) 𝕜)) x⁻¹) * (fun t : 𝕜ˣ => kR (a * t)) (dt x)⁻¹ * (md (dt x).val ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2) : ℝ) := by
      funext y
      have h5 := hΨ' (y.val : Mx (m + 1) 𝕜)
      simp only [one_mul, MonoidHom.id_apply, div_eq_mul_inv]
      rw [h5]
    rw [e]; exact this
  · exact hi2 𝕜 μ hSD m 1 W (fun t => kR (a * t)) ((m : ℝ) / 2) Ψ hW kd
  · intro x
    rw [pairFactor_bound 𝕜 μ hSD (m + 1) Ψ x, hyp468 𝕜 μ hμ m Ψ x]

end GeneralLinearForms.Proofs₂.PartialFourierUnfoldedIdentity
