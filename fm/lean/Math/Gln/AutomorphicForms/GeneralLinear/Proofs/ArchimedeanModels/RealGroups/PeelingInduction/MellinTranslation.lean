import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InfinitesimalCharacter.WhittakerDerivative
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.ModulusPowers
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.KernelIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.EntireQuotient

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PeelingTorusAction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.InfinitesimalCharacterLowerRank (mp_mul det_block₃ block_one_comm)
open GeneralLinearForms.Proofs₂.BlockInducedRestriction (blockDiag_mul unipotent_blockDiag_one_left gl1)

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

theorem block_apply_castAdd_natAdd (a : GL (Fin 1) 𝕜) (d : GL (Fin l) 𝕜) (x : Fin 1) (y : Fin l) : (bl a d).val (Fin.castAdd l x) (Fin.natAdd 1 y) = 0 := by simp [bl]
theorem block_apply_natAdd_castAdd (a : GL (Fin 1) 𝕜) (d : GL (Fin l) 𝕜) (x : Fin l) (y : Fin 1) : (bl a d).val (Fin.natAdd 1 x) (Fin.castAdd l y) = 0 := by simp [bl]
theorem block_apply_natAdd_natAdd (a : GL (Fin 1) 𝕜) (d : GL (Fin l) 𝕜) (x y : Fin l) : (bl a d).val (Fin.natAdd 1 x) (Fin.natAdd 1 y) = d.val x y := by simp [bl]

theorem superdiagonal_block_one (y : GL (Fin l) 𝕜) : sup 0 (bl (1 : GL (Fin 1) 𝕜) y) = sup 0 y := by
  unfold sup
  have e1 : ∀ a b : Fin 1, (if 0 ≤ (Fin.castAdd l a).val ∧ (Fin.castAdd l a).val + 1 = (Fin.castAdd l b).val then
      (bl (1 : GL (Fin 1) 𝕜) y).val (Fin.castAdd l a) (Fin.castAdd l b) else 0) = 0 := by
    intro a b; rw [if_neg]; simp only [Fin.val_castAdd]; omega
  have e2 : ∀ (a : Fin 1) (b : Fin l), (if 0 ≤ (Fin.castAdd l a).val ∧ (Fin.castAdd l a).val + 1 = (Fin.natAdd 1 b).val then
      (bl (1 : GL (Fin 1) 𝕜) y).val (Fin.castAdd l a) (Fin.natAdd 1 b) else 0) = 0 := by
    intro a b; rw [block_apply_castAdd_natAdd, ite_self]
  have e3 : ∀ (a : Fin l) (b : Fin 1), (if 0 ≤ (Fin.natAdd 1 a).val ∧ (Fin.natAdd 1 a).val + 1 = (Fin.castAdd l b).val then
      (bl (1 : GL (Fin 1) 𝕜) y).val (Fin.natAdd 1 a) (Fin.castAdd l b) else 0) = 0 := by
    intro a b; rw [block_apply_natAdd_castAdd, ite_self]
  have e4 : ∀ a b : Fin l, (if 0 ≤ (Fin.natAdd 1 a).val ∧ (Fin.natAdd 1 a).val + 1 = (Fin.natAdd 1 b).val then
      (bl (1 : GL (Fin 1) 𝕜) y).val (Fin.natAdd 1 a) (Fin.natAdd 1 b) else 0) = if 0 ≤ a.val ∧ a.val + 1 = b.val then y.val a b else 0 := by
    intro a b; rw [block_apply_natAdd_natAdd]
    refine if_congr ?_ rfl rfl
    simp only [Fin.val_natAdd]; omega
  simp only [Fin.sum_univ_add, e1, e2, e3, e4, Finset.sum_const_zero, zero_add, add_zero]

theorem a1_mul (t u : 𝕜ˣ) : (a1 t : GL (Fin (1 + l)) 𝕜) * a1 u = a1 (t * u) := by
  unfold a1
  rw [← blockDiag_mul, mul_one]
  congr 1
  apply Units.ext
  simp [dg, diagonal_mul_diagonal]

theorem a1_det (t : 𝕜ˣ) : (a1 t : GL (Fin (1 + l)) 𝕜).val.det = t.val := by
  unfold a1
  rw [det_block₃]
  simp [dg]

theorem a1_comm (t : 𝕜ˣ) (y : GL (Fin l) 𝕜) : (a1 t : GL (Fin (1 + l)) 𝕜) * bl 1 y = bl 1 y * a1 t := (block_one_comm y _).symm

theorem ch0 (c : ℂ) (t : 𝕜ˣ) : ch ((0 : ℤ), c) t = mp t.val c := by simp [ArchimedeanWhittaker.ch, mp]

theorem mp_ne (t : 𝕜) (c : ℂ) : mp t c ≠ 0 := exp_ne_zero _

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem Me_translate_a1 (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hhu : ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ)
    (v : X) (u : 𝕜ˣ) (ξ : CharacterEntry) : DiagonalMellinTransform μ R ℓ z (R (a1 u) v) ξ = ch (-ξ) u * (mp u.val z)⁻¹ * DiagonalMellinTransform μ R ℓ z v ξ := by
  obtain ⟨hB, ν, hν, hI⟩ := hhu 𝕜 μ hμ
  obtain ⟨-, -, -, hx, -⟩ := hch 𝕜
  unfold DiagonalMellinTransform
  have e := integral_mul_right_eq_self (μ := ν) (fun t => TwistedWhittakerCoefficient R ℓ z v (a1 t) * ArchimedeanWhittaker.ch ξ t) u
  rw [(hI _).2, (hI _).2, ← e, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have h1 := ((hx ξ).2.2 t u).1
  have h2 := ((hx ξ).2.2 u u).2.1
  have h3 := ((hx ξ).2.2 u u).2.2.2.1
  have h4 := mp_ne u.val z
  have h5 : R (a1 t) (R (a1 u) v) = R (a1 (t * u)) v := by rw [← a1_mul, map_mul]; rfl
  simp only [TwistedWhittakerCoefficient, a1_det, h5, Units.val_mul, mp_mul t.ne_zero u.ne_zero, h1, h3]
  field_simp

end GeneralLinearForms.Proofs₂.PeelingTorusAction
