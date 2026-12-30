import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CoefficientSystem.UniformiserNorms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem
open NumberField IsDedekindDomain
open AutomorphyLiftingStatement (Ql conjPlace)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open scoped Matrix Classical
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} {p : ℕ} [hp : Fact p.Prime]

theorem factor_bound (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (τ : k →+* Ql p) (w : Pl k) (hτ : DefiniteUnitaryGroup.placeOfEmbedding₄ τ = w)
    (h₀ : w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (hc : cP w ≠ w) (ι : Ql p ≃+* ℂ) {d : ℕ}
    {ξ0 : GL (Fin (2 * n + 1)) ℂ →* WeilDeligneTheory.Mat d ℂ} {a : Fin (2 * n + 1) → ℤ} {X : GL (Fin d) ℂ}
    (hX : ArtinGaloisProofs.CoefficientPlaceEmbedding.WeylLatticeCondition ι ξ0 a X) (fl : Prop) [Decidable fl] (κ : ℕ) (hκ : 0 < κ)
    (ha : ∀ r, a r = ((κ : ℤ) - 1) * ((n : ℤ) - (r : ℕ)))
    (π : 𝓞 k) (hπ1 : π ∈ w.asIdeal) (hπ2 : π ∉ w.asIdeal ^ 2)
    (kk : ℕ) (hkk : kk ≤ 2 * n + 1) (x y : GLv (Fin (2 * n + 1)) w)
    (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (hy : y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (i j : Fin d) :
    ‖ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι (ArtinGaloisProofs.CoefficientPlaceEmbedding.tw fl ξ0) X
      (ModelMatrixAtEmbedding τ (ArtinAllFieldsProofs.EligibleFormCount.Count.unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w h₀ (x * (UnitaryTraceFormula.tk w (2 * n + 1) kk)⁻¹ * y))) i j‖ ≤
      (‖τ (π : k)‖⁻¹) ^ ((κ - 1) * kk * (2 * n + 1 - kk) / 2) := by
  subst hτ
  set z := x * (UnitaryTraceFormula.tk (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) (2 * n + 1) kk)⁻¹ * y with hz
  set g := UnitaryBaseChange.DefiniteFrameBoxes.gw n unr (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) with hg
  have hsp : g * (UnitaryBaseChange.MatrixAlgebraFrames.localUnitsEquivGL n (DefiniteUnitaryGroup.placeOfEmbedding₄ τ)) (prW (DefiniteUnitaryGroup.placeOfEmbedding₄ τ)
      (ArtinAllFieldsProofs.EligibleFormCount.Count.unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) h₀ z).1) * g⁻¹ = z := by
    rw [hg, ← UnitaryBaseChange.DefiniteFrameBoxes.gl_eq]
    exact (unitaryElementAtSplitPlace_components (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) h₀ hc z).1
  have hgl : (UnitaryBaseChange.MatrixAlgebraFrames.localUnitsEquivGL n (DefiniteUnitaryGroup.placeOfEmbedding₄ τ)) (prW (DefiniteUnitaryGroup.placeOfEmbedding₄ τ)
      (ArtinAllFieldsProofs.EligibleFormCount.Count.unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) h₀ z).1) =
      (g⁻¹ * x) * (UnitaryTraceFormula.tk (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) (2 * n + 1) kk)⁻¹ * (y * g) := by
    have e : (g⁻¹ * x) * (UnitaryTraceFormula.tk (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) (2 * n + 1) kk)⁻¹ * (y * g) = g⁻¹ * z * g := by
      simp only [hz, mul_assoc]
    rw [e]
    conv_rhs => rw [← hsp]
    group
  have hgm : g ∈ SymplecticTransfer.IntegralGLSubgroup (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) (Fin (2 * n + 1)) := UnitaryBaseChange.DefiniteFrameBoxes.gw_mem_integralGL unr _
  rw [Gm_eq, hgl, map_mul (Matrix.GeneralLinearGroup.map (modelCompletionExtension τ)), map_mul (Matrix.GeneralLinearGroup.map (modelCompletionExtension τ))]
  unfold UnitaryTraceFormula.tk SymplecticTransfer.tμ
  rw [ArtinGaloisProofs.CoefficientPlaceEmbedding.map_diagonal_inv]
  have harev : ∀ r, a (Fin.rev r) = -a r := fun r => by
    have hr : ((Fin.rev r : ℕ) : ℤ) = 2 * n - (r : ℕ) := by
      rw [Fin.val_rev]
      have := r.2
      omega
    rw [ha, ha, hr]
    ring
  have hnu : ∀ m : ℤ, ‖((Units.map (modelCompletionExtension τ).toMonoidHom ((SymplecticTransfer.unif (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) ^ m)⁻¹) : (Ql p)ˣ) : Ql p)‖ =
      (‖τ (π : k)‖⁻¹) ^ m := fun m => by
    show ‖modelCompletionExtension τ (((SymplecticTransfer.unif (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) ^ m)⁻¹ : (Fv k (DefiniteUnitaryGroup.placeOfEmbedding₄ τ))ˣ) : Fv k (DefiniteUnitaryGroup.placeOfEmbedding₄ τ))‖ = _
    rw [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, map_inv₀, map_zpow₀, norm_inv, norm_zpow,
      norm_unif τ π hπ1 hπ2, inv_zpow]
  have hπlt : ‖τ (π : k)‖ < 1 := (mem_placeOfEmbedding_asIdeal_iff τ π).1 hπ1
  have hπ0 : 0 < ‖τ (π : k)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (by
    simpa using (show π ≠ 0 from fun h => hπ2 (h ▸ zero_mem _))))
  refine (ArtinGaloisProofs.CoefficientPlaceEmbedding.mu_bound ι hX harev _ ?_ fl _ _
    (ArtinGaloisProofs.CoefficientPlaceEmbedding.int_integralGLSubgroup (modelCompletionExtension τ) (valued_le_one_iff_norm_modelCompletionExtension_le_one τ) _ (mul_mem (inv_mem hgm) hx))
    (ArtinGaloisProofs.CoefficientPlaceEmbedding.int_integralGLSubgroup (modelCompletionExtension τ) (valued_le_one_iff_norm_modelCompletionExtension_le_one τ) _ (mul_mem hy hgm)) i j).trans (le_of_eq ?_)
  · intro r r' hrr'
    have hle := Fin.le_def.1 hrr'
    simp only [hnu]
    refine zpow_le_zpow_right₀ (one_le_inv₀ hπ0 |>.2 hπlt.le) ?_
    split_ifs <;> omega
  · simp only [hnu]
    simp_rw [← zpow_mul]
    rw [ArtinGaloisProofs.CoefficientPlaceEmbedding.zpow_sum'' (inv_ne_zero hπ0.ne'), ← zpow_natCast, ← ArtinGaloisProofs.CoefficientPlaceEmbedding.sum_a κ n kk hκ hkk]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by rw [ha]

end ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem
