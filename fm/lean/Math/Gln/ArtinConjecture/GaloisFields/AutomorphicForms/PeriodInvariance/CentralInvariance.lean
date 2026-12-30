import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeriodInvariance.AdeleParts
import Gln.ArtinConjecture.GaloisFields.Statements.Periods.PeriodInvariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.RationalCentre
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PeriodTestFunction
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.FieldTowers ArtinGalois.PW

section grp
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem ab_mul (x y : RamanujanSelberg.G k N) : ab (x * y) = ab x * ab y := by
  rw [ArtinGaloisProofs.MeanTestUnfolding.absDet_eq_ideleNorm_det, ArtinGaloisProofs.MeanTestUnfolding.absDet_eq_ideleNorm_det,
    ArtinGaloisProofs.MeanTestUnfolding.absDet_eq_ideleNorm_det, map_mul, ArtinGaloisProofs.IdeleNormCharacters₂.ideleNorm_mul₅]

theorem ab_pos (x : RamanujanSelberg.G k N) : 0 < ab x := by
  rw [ArtinGaloisProofs.MeanTestUnfolding.absDet_eq_ideleNorm_det]; exact ArtinGaloisProofs.IdeleNormCharacters₂.ideleNorm_pos₄ _

theorem ideleNorm_pow₂ (z : (RamanujanSelberg.Ad k)ˣ) (m : ℕ) : ArtinGaloisProofs.IdeleNormCharacters₂.nA (z ^ m) = ArtinGaloisProofs.IdeleNormCharacters₂.nA z ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, ArtinGaloisProofs.IdeleNormCharacters₂.ideleNorm_one₄]
  | succ m ih => rw [pow_succ, ArtinGaloisProofs.IdeleNormCharacters₂.ideleNorm_mul₅, ih, pow_succ]

theorem det_adelicScalar (z : (RamanujanSelberg.Ad k)ˣ) : Matrix.GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N) = z ^ N := by
  ext1
  show Matrix.det (Matrix.diagonal fun a : Fin N => if a.val < N then (z : RamanujanSelberg.Ad k) else 1) = ((z ^ N : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k)
  rw [Matrix.det_diagonal, Units.val_pow_eq_pow_val]
  simp only [Fin.is_lt, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem ab_dia_eq_nA_pow (z : (RamanujanSelberg.Ad k)ˣ) : ab (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N) = ArtinGaloisProofs.IdeleNormCharacters₂.nA z ^ N := by
  rw [ArtinGaloisProofs.MeanTestUnfolding.absDet_eq_ideleNorm_det, det_adelicScalar, ideleNorm_pow₂]

theorem dia_mem_GF_of_fixed (g : GlobalChoices k) (z : (RamanujanSelberg.Ad k)ˣ) (hz : g.c z.val = z.val) : RamanujanSelberg.blockScalarDiagonal N z ∈ ConjugationFixedSubgroup g N := by
  show Matrix.GeneralLinearGroup.map g.c.toRingHom (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N) = MonoidHom.id _ (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N)
  refine Units.ext (Matrix.ext fun i j => ?_)
  show g.c ((RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N).val i j) = (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N).val i j
  show g.c (Matrix.diagonal (fun a : Fin N => if a.val < N then (z : RamanujanSelberg.Ad k) else 1) i j) =
    Matrix.diagonal (fun a : Fin N => if a.val < N then (z : RamanujanSelberg.Ad k) else 1) i j
  simp only [Matrix.diagonal_apply, Fin.is_lt, if_true]
  split_ifs
  · exact hz
  · exact map_zero _

theorem exists_z (hConj : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (hN : 0 < N) (a : ℝ) (ha : 0 < a) :
    ∃ z : (RamanujanSelberg.Ad k)ˣ, g.c z.val = z.val ∧ ab (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N) = a := by
  have hm : 0 < Fintype.card (InfinitePlace k) := Fintype.card_pos
  set M : ℕ := 2 * Fintype.card (InfinitePlace k) * N with hMdef
  have hM : M ≠ 0 := by positivity
  set r : ℝ := a ^ ((M : ℝ)⁻¹) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos ha _
  refine ⟨realIdele₂ r hr0.ne', conj_realIdele hConj g.c g.hc r hr0.ne', ?_⟩
  rw [ab_dia_eq_nA_pow, nA_apply_zU r hr0, ← pow_mul, ← hMdef, hr]
  exact Real.rpow_inv_natCast_pow ha.le hM
end grp

section form
variable {k : Fld} [NumberField k] [IsCMField k]

theorem phi_cen (hCen : ArtinGalois.BaseChangeLemmaOfInputs.FiniteCentralCharacterProperty) (g : GlobalChoices k) {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw}
    (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (hsp : ArtinGalois.AutomorphicHeckeAnalysis.Mz.IsVectorOfMember τ φ) (z : (RamanujanSelberg.Ad k)ˣ)
    (hz : g.c z.val = z.val) (x : RamanujanSelberg.G k (2 * n + 1)) : φ (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * x) = φ x := by
  obtain ⟨f, ⟨hφ, hmem⟩, hfs⟩ := hsp
  have pol := hmem.1
  have hC := hCen k g.c ⟨2 * n + 1, Nat.succ_pos _, f, hφ⟩ g.hc pol.2.2 ⟨n, rfl⟩ z hz
  obtain ⟨g0, h0⟩ := Function.ne_iff.1 hφ.ne
  have G := ArtinGaloisProofs.F8B_cen.good_of_mem hφ pol.2.2.1 h0 hfs
  have hcc : ArtinGaloisProofs.F8B_cen.cc f g0 z = 1 := by
    have e1 := ArtinGaloisProofs.F8B_cen.cc_spec hφ h0 z g0
    have e2 : f (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * g0) = f g0 := hC g0
    rw [e2] at e1
    exact (mul_right_cancel₀ h0 (e1.symm.trans (one_mul _).symm))
  rw [G.cen z x, hcc, one_mul]

theorem phi_inv {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw}
    (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (hsp : ArtinGalois.AutomorphicHeckeAnalysis.Mz.IsVectorOfMember τ φ) (γ : RamanujanSelberg.G k (2 * n + 1))
    (hγ : γ ∈ RationalGeneralLinear k (2 * n + 1)) (x : RamanujanSelberg.G k (2 * n + 1)) : φ (γ * x) = φ x := by
  obtain ⟨f, ⟨hφ, hmem⟩, hfs⟩ := hsp
  obtain ⟨g0, h0⟩ := Function.ne_iff.1 hφ.ne
  have G := ArtinGaloisProofs.F8B_cen.good_of_mem hφ hmem.1.2.2.1 h0 hfs
  obtain ⟨γ', rfl⟩ := hγ
  exact G.inv γ' x
end form
end ArtinGaloisProofs.PeriodTestFunction
