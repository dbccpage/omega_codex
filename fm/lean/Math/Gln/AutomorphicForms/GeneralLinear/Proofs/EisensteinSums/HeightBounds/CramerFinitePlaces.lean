import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.HeightBounds.CramerAbsoluteValues

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CramerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

open GeneralLinearForms.Proofs₂.EisensteinFiniteSeries (blockUnipotent_zero₆ blockDiag_one_one blockUnipotent_mem_maximalCompact₂ map_uni map_blockDiagonal₃ map_blockWeylElement)
variable {k : Type} [Field k] [NumberField k] {i l n : ℕ}

theorem map_permMatrix {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (σ : Equiv.Perm (Fin n)) : GeneralLinearGroup.map f (pm σ : GL (Fin n) R) = pm σ := by
  apply Units.ext; ext a b
  show f ((1 : Matrix _ _ R).submatrix _ _ a b) = (1 : Matrix _ _ R').submatrix _ _ a b
  simp only [submatrix_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem map_bigCell_decomposition_rational_eq {R' : Type} [CommRing R'] (f : Ad k →+* R') (D : BigCellDecomposition₂ k i l) (ξ : Blk (i + l) l → k) (σ : Equiv.Perm (Fin (i + l))) (g : G k (i + l))
    (he : D.el = rat (wb i l * uni ξ * pm σ) * g) :
    uni (f ∘ D.u) * bl (GeneralLinearGroup.map f D.a) (GeneralLinearGroup.map f D.d) * wb i l * uni (0 : Blk (i + l) l → R') *
      ((uni (f ∘ D.x) * GeneralLinearGroup.map f D.κ) * (GeneralLinearGroup.map f g)⁻¹ * (pm σ)⁻¹) = wb i l * uni (fun p => f (algebraMap k (Ad k) (ξ p))) := by
  have e : (rat (wb i l * uni ξ * pm σ) : G k (i + l)) = wb i l * uni (algebraMap k (Ad k) ∘ ξ) * pm σ := by
    show GeneralLinearGroup.map _ _ = _
    rw [map_mul, map_mul, map_blockWeylElement, map_uni, map_permMatrix]
  have h := congrArg (GeneralLinearGroup.map f) he
  rw [e] at h
  simp only [BigCellDecomposition₂.el, map_mul, map_uni, map_blockDiagonal₃, map_blockWeylElement, map_permMatrix] at h
  rw [blockUnipotent_zero₆, mul_one]
  have e2 : ∀ A X Y Z W : GL (Fin (i + l)) R', A * (X * Y * Z⁻¹ * W⁻¹) = A * X * Y * Z⁻¹ * W⁻¹ := fun A X Y Z W => by group
  rw [e2, h]
  have e3 : ∀ A X Y Z : GL (Fin (i + l)) R', A * X * Y * Z * Z⁻¹ * Y⁻¹ = A * X := fun A X Y Z => by group
  rw [e3]; rfl

def localNormMonoidHom (v : Pl k) : v.adicCompletion k →* ℝ := ⟨⟨fun x => ‖x‖, norm_one⟩, norm_mul⟩
theorem hasSumBound_localNorm (hb : St_bas) (v : Pl k) : HasSumBound (localNormMonoidHom v) (fun _ => 1) := by
  refine ⟨fun x => norm_nonneg x, fun x => norm_neg x, fun _ => zero_le_one, fun ι s f c hc h => ?_⟩
  rw [one_mul]
  exact Finset.sum_induction f (fun x => ‖x‖ ≤ c) (fun x y hx hy => ((((hb k).nrm v _).2.2 _).2).trans (max_le hx hy)) (by simpa using hc) h

theorem fin_loc (hb : St_bas) (hc : St_cmp) (hmin : EisensteinSums.St_min) (S : Finset (Pl k)) (C₀ : ℝ) (D : BigCellDecomposition₂ k i l) (ξ : Blk (i + l) l → k) (σ : Equiv.Perm (Fin (i + l))) (g : G k (i + l))
    (hD : D.IsAdaptedToPlaces S) (hx : ∀ p, D.x p ∈ box C₀) (he : D.el = rat (wb i l * uni ξ * pm σ) * g) (v : Pl k) :
    1 ≤ ‖pv v (GeneralLinearGroup.det D.d).val‖ * localMatrixSize v (gv v g) ^ l ∧ ∀ p, ‖pv v (algebraMap k (Ad k) (ξ p))‖ ≤ ‖pv v (GeneralLinearGroup.det D.d).val‖ * localMatrixSize v (gv v g) ^ l := by
  have hk : uni (pv v ∘ D.x) * GeneralLinearGroup.map (pv v) D.κ ∈ KO v (i + l) := mul_mem (blockUnipotent_mem_maximalCompact₂ hc v _ fun p => (hx p).2 v) (hD.2.2.2 v)
  have h1 : ∀ r c, localNormMonoidHom v ((uni (pv v ∘ D.x) * GeneralLinearGroup.map (pv v) D.κ).val r c) ≤ 1 := fun r c => (((hc k _).ko v _).1 hk r c).1
  have h2 : ∀ r c, localNormMonoidHom v (((GeneralLinearGroup.map (pv v) g)⁻¹).val r c) ≤ localMatrixSize v (gv v g) := fun r c =>
    (norm_le_pi_norm (fun p : Fin (i + l) × Fin (i + l) => (gv v g).inv p.1 p.2) (r, c)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hmu : mu (fun _ => 1) i l 1 (localMatrixSize v (gv v g)) = localMatrixSize v (gv v g) ^ l := by simp [mu]
  have h3 := loc (nr := localNormMonoidHom v) (θ := fun _ => 1) (hasSumBound_localNorm hb v) hmin (pv v ∘ D.u) (GeneralLinearGroup.map (pv v) D.a) (GeneralLinearGroup.map (pv v) D.d)
    (uni (pv v ∘ D.x) * GeneralLinearGroup.map (pv v) D.κ) (GeneralLinearGroup.map (pv v) g)⁻¹ (pm σ)⁻¹ 1 (localMatrixSize v (gv v g)) zero_le_one (le_trans zero_le_one (le_max_left _ _))
    h1 h2 (permMatrix_inv_entry_le_one (hasSumBound_localNorm hb v) σ) (fun p => pv v (algebraMap k (Ad k) (ξ p))) (map_bigCell_decomposition_rational_eq (pv v) D ξ σ g he)
  rw [hmu] at h3
  rw [EisensteinFiniteSeries.map_det]
  exact h3

end GeneralLinearForms.Proofs₂.CramerBound
