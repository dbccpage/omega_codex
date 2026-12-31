import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.Decompositions
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Unfolding.UnipotentColumns
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.Measurability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SectionParabolicEquivariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.UnipotentColumn (uni_add)

section
variable {R : Type} [CommRing R] {i l : ℕ}
def mu (U : Matrix (Fin i) (Fin l) R) : Blk (i + l) i → R := fun q => U ⟨q.1.1.val, q.2.1⟩ ⟨q.1.2.val - i, by have := q.1.2.2; have := q.2.2; omega⟩
theorem um_mu_cancel (U : Matrix (Fin i) (Fin l) R) : um (mu U) = U := by
  ext r s; simp [um, mu]
theorem blockDiag_mul₄ (a a' : GL (Fin i) R) (d d' : GL (Fin l) R) : bl (a * a') (d * d') = bl a d * bl a' d' := by
  apply Units.ext; simp [bl, fromBlocks_multiply]
theorem blockDiag_one₃ : (bl (1 : GL (Fin i) R) (1 : GL (Fin l) R)) = 1 := by apply Units.ext; simp [bl]
theorem exists_blockDiag_mul_unipotent_eq (a : GL (Fin i) R) (d : GL (Fin l) R) (u : Blk (i + l) i → R) : ∃ u'' : Blk (i + l) i → R, bl a d * uni u = uni u'' * bl a d := by
  refine ⟨mu (a.val * um u * d.inv), ?_⟩
  apply Units.ext
  rw [parabolic_val_eq_fromBlocks, um_mu_cancel, Units.val_mul, unipotent_val_eq_reindex_fromBlocks]
  show reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.val 0 0 d.val) * _ = _
  simp only [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp [Matrix.mul_assoc, d.inv_val]
theorem scalar_eq_blockDiag_scalar (t : Rˣ) : (blockScalarDiagonal (i + l) t : GL (Fin (i + l)) R) = bl (blockScalarDiagonal i t) (blockScalarDiagonal l t) := by
  apply Units.ext; ext r s
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
  show (diagonal fun a : Fin (i + l) => if a.val < i + l then (t : R) else 1) _ _ = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (diagonal fun a : Fin i => if a.val < i then (t : R) else 1) 0 0 (diagonal fun a : Fin l => if a.val < l then (t : R) else 1)) _ _
  rcases r with r | r <;> rcases s with s | s <;> simp [diagonal_apply, Fin.ext_iff] <;> (intros; omega)
end

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem shiftD (D : BigCellDecomposition₂ k i l) (u₀ : Blk (i + l) i → Ad k) (a₀ : G k i) (d₀ : G k l) : ∃ u₁, uni u₀ * bl a₀ d₀ * D.el = (⟨u₁, a₀ * D.a, d₀ * D.d, D.x, D.κ⟩ : BigCellDecomposition₂ k i l).el := by
  obtain ⟨u'', h⟩ := exists_blockDiag_mul_unipotent_eq a₀ d₀ D.u
  refine ⟨u₀ + u'', ?_⟩
  unfold BigCellDecomposition₂.el
  simp only
  rw [uni_add, blockDiag_mul₄]
  calc uni u₀ * bl a₀ d₀ * (uni D.u * bl D.a D.d * wb i l * uni D.x * D.κ) = uni u₀ * (bl a₀ d₀ * uni D.u) * bl D.a D.d * wb i l * uni D.x * D.κ := by group
    _ = _ := by rw [h]; group

theorem sec_shift (hF : BigCellSectionWellDefined) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (hS : SecD S M b Φ Φ') (u₀ : Blk (i + l) i → Ad k) (a₀ : G k i) (d₀ : G k l) (w : ℂ)
    (hw : ∀ (a : G k i) (d : G k l), exp (((l : ℂ) * lnd (a₀ * a) - i * lnd (d₀ * d)) / 2 - z * lnd (d₀ * d)) * Φ (a₀ * a) * Φ' (d₀ * d) = w * (exp (((l : ℂ) * lnd a - i * lnd d) / 2 - z * lnd d) * Φ a * Φ' d))
    (g : G k (i + l)) : sec S M b Φ Φ' z (uni u₀ * bl a₀ d₀ * g) = w * sec S M b Φ Φ' z g := by
  by_cases hg : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = g
  · obtain ⟨D, hD, rfl⟩ := hg
    obtain ⟨u₁, e⟩ := shiftD D u₀ a₀ d₀
    rw [e, hF k i l S M b Φ Φ' z hS ⟨u₁, a₀ * D.a, d₀ * D.d, D.x, D.κ⟩ hD, hF k i l S M b Φ Φ' z hS D hD]
    unfold BigCellDecomposition₂.vl
    simp only
    rw [hw]; ring
  · have hg' : ¬ ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = uni u₀ * bl a₀ d₀ * g := by
      rintro ⟨D, hD, e⟩
      obtain ⟨u'', h⟩ := exists_blockDiag_mul_unipotent_eq a₀⁻¹ d₀⁻¹ (-u₀)
      obtain ⟨u₁, e1⟩ := shiftD D u'' a₀⁻¹ d₀⁻¹
      refine hg ⟨_, (show BigCellDecomposition₂.IsAdaptedToPlaces S (⟨u₁, a₀⁻¹ * D.a, d₀⁻¹ * D.d, D.x, D.κ⟩ : BigCellDecomposition₂ k i l) from hD), ?_⟩
      have i1 : uni (-u₀) * uni u₀ = (1 : G k (i + l)) := by rw [← uni_add]; simp [unipotentBlock_zero]
      have i2 : bl a₀⁻¹ d₀⁻¹ * bl a₀ d₀ = (1 : G k (i + l)) := by rw [← blockDiag_mul₄]; simp [blockDiag_one₃]
      rw [← e1, e, ← h]
      calc bl a₀⁻¹ d₀⁻¹ * uni (-u₀) * (uni u₀ * bl a₀ d₀ * g) = bl a₀⁻¹ d₀⁻¹ * (uni (-u₀) * uni u₀) * bl a₀ d₀ * g := by group
        _ = g := by rw [i1, mul_one, i2, one_mul]
    unfold sec
    rw [dif_neg hg, dif_neg hg', mul_zero]

theorem logNormDet_scalar₂ (hl : IdeleLogNormProperties k) {n : ℕ} (hm : MatApi (Ad k) n) (z : (Ad k)ˣ) : lnd (blockScalarDiagonal n z : G k n) = n * ln z := by
  rw [hm.dg.2.2.1 n z, GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant.logNormDet_diagonal_eq_sum hl hm]
  simp
theorem logNormDet_rational_eq_zero (hl : IdeleLogNormProperties k) {n : ℕ} (γ : GL (Fin n) k) : lnd (rat γ : G k n) = 0 := by
  unfold lnd rat; rw [Matrix.GeneralLinearGroup.map_det]; exact hl.rat _

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → BigCellSectionWellDefined → BigCellSectionInvariance := by
  intro _ _ hl hm hF k _ _ i l S M b Φ Φ' z hS
  refine ⟨fun u g => ?_, fun iΦ iΦ' γ hγ => ?_, fun t w w' hw hw' g => ?_⟩
  · have := sec_shift hF S M b Φ Φ' z hS u 1 1 1 (fun a d => by simp) g
    rwa [blockDiag_one₃, mul_one, one_mul] at this
  · induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨u, α, δ, rfl⟩ := hx
      intro g
      have e : (rat (uni u * bl α δ) : G k (i + l)) = uni (algebraMap k (Ad k) ∘ u) * bl (rat α) (rat δ) := by
        unfold rat; rw [map_mul, map_uni, map_blockDiag₂]
      rw [e]
      have := sec_shift hF S M b Φ Φ' z hS (algebraMap k (Ad k) ∘ u) (rat α) (rat δ) 1 (fun a d => by
        rw [logNormDet_mul₄ hl, logNormDet_mul₄ hl, logNormDet_rational_eq_zero (hl k), logNormDet_rational_eq_zero (hl k), iΦ α a (fun r _ hr _ => absurd r.2 (by omega)), iΦ' δ d (fun r _ hr _ => absurd r.2 (by omega))]; simp) g
      rwa [one_mul] at this
    | one => intro g; simp
    | mul x y _ _ hx hy => intro g; rw [map_mul, mul_assoc, hx, hy]
    | inv x _ hx =>
      intro g
      have := hx (rat x⁻¹ * g)
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at this
      exact this.symm
  · have := sec_shift hF S M b Φ Φ' z hS 0 (blockScalarDiagonal i t) (blockScalarDiagonal l t) (w * w' * exp (-z * l * ln t)) (fun a d => by
      rw [logNormDet_mul₄ hl, logNormDet_mul₄ hl, logNormDet_scalar₂ (hl k) (hm _ i), logNormDet_scalar₂ (hl k) (hm _ l), hw, hw']
      have : exp (((l : ℂ) * ((i * ln t + lnd a : ℝ) : ℂ) - i * ((l * ln t + lnd d : ℝ) : ℂ)) / 2 - z * ((l * ln t + lnd d : ℝ) : ℂ)) =
          exp (-z * l * ln t) * exp (((l : ℂ) * lnd a - i * lnd d) / 2 - z * lnd d) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; ring) g
    rwa [unipotentBlock_zero, one_mul, ← scalar_eq_blockDiag_scalar] at this

end GeneralLinearForms.Proofs₂.SectionParabolicEquivariance
