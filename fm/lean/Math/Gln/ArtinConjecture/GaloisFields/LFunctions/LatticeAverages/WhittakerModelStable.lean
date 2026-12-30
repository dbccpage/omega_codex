import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertMean
import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.ColumnSupport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.WhittakerLatticeAverage
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF} {n r c : ℕ}

def OffDiagonalColumnMatrix (n c : ℕ) (z : Fin r → x.K) : Matrix (Fin n) (Fin n) x.K := Matrix.of fun i j =>
  if h : j.val = c ∧ i.val < r ∧ i.val ≠ c then z ⟨i.val, h.2.1⟩ else 0

theorem nilpotentColumn_mul_eq_zero (z w : Fin r → x.K) : OffDiagonalColumnMatrix n c z * OffDiagonalColumnMatrix n c w = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [OffDiagonalColumnMatrix, Matrix.of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

def nu (n c : ℕ) (z : Fin r → x.K) : x.G n := u1 (OffDiagonalColumnMatrix n c z) (nilpotentColumn_mul_eq_zero z z)

theorem nCol_nu (z : Fin r → x.K) : upperUnipotentColumn n r c z = (nu n c z).val := by
  refine Matrix.ext fun i j => ?_
  show upperUnipotentColumn n r c z i j = (1 + OffDiagonalColumnMatrix n c z) i j
  simp only [upperUnipotentColumn, OffDiagonalColumnMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | simp

theorem continuous_nilpotentColumn : Continuous (OffDiagonalColumnMatrix (x := x) (r := r) n c) := by
  refine continuous_matrix fun i j => ?_
  simp only [OffDiagonalColumnMatrix, Matrix.of_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem nu_cont : Continuous (nu (x := x) (r := r) n c) :=
  Units.continuous_iff.2 ⟨continuous_const.add continuous_nilpotentColumn, continuous_const.sub continuous_nilpotentColumn⟩

theorem avg_mem (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ)
    (r c l : ℕ) (p : (Fin r → x.K) → ℂ) (hp : Continuous p) (hp1 : ∀ z, ‖p z‖ ≤ 1) :
    (fun g : x.G n => ∫ z in {z : Fin r → x.K | ∀ i, ‖z i‖ ≤ (x.q : ℝ) ^ l},
      p z * LocalCorrespondence.ev W (g.val * upperUnipotentColumn n r c z) ∂Measure.pi fun _ => D.dx) ∈ σ.Wh ψ := by
  have : D.dx.IsAddHaarMeasure := D.haar
  have e : {z : Fin r → x.K | ∀ i, ‖z i‖ ≤ (x.q : ℝ) ^ l} = Metric.closedBall 0 ((x.q : ℝ) ^ l) := by
    ext z
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
    rfl
  simp only [e, nCol_nu, ← Units.val_mul, ev_val]
  set μ := Measure.pi fun _ : Fin r => D.dx
  have hL : IsCompact (Metric.closedBall (0 : Fin r → x.K) ((x.q : ℝ) ^ l)) := isCompact_closedBall _ _
  have : IsFiniteMeasure (μ.restrict (Metric.closedBall (0 : Fin r → x.K) ((x.q : ℝ) ^ l))) :=
    isFiniteMeasure_restrict.2 hL.measure_ne_top
  exact ArtinGaloisProofs.a5_avg.int_mem hW _ hL (by rw [Measure.restrict_apply hL.measurableSet.compl]; simp)
    (h := nu n c) nu_cont hp hp1

theorem columnAverage_mem_whittakerModel (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x n} {W : x.G n → ℂ} (hW : W ∈ σ.Wh D.ψ) (r c l : ℕ) :
    columnAverage D n r c l W ∈ σ.Wh D.ψ := by
  have h := avg_mem D hW r c l (fun _ => 1) continuous_const (fun _ => by simp)
  simp only [one_mul] at h
  exact h

theorem flatAverage_mem_whittakerModel (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x n} {W : x.G n → ℂ} (hW : W ∈ σ.Wh D.ψ) (r' L : ℕ) :
    twistedColumnAverage D n r' L W ∈ σ.Wh D.ψ :=
  avg_mem D hW (r' + 1) (r' + 1) L (fun z => (D.ψ (-(z (Fin.last r'))) : ℂ))
    (continuous_subtype_val.comp (D.cont.comp (continuous_apply _).neg)) (fun _ => (Circle.norm_coe _).le)

end ArtinGaloisProofs.WhittakerLatticeAverage

theorem ArtinGalois.EllipticWhittakerLocal.whittakerAverageMemModelClaim_holds : ArtinGalois.EllipticWhittakerLocal.WhittakerAverageMemModelClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.WhittakerAverageMemModelClaim
  intro x D n σ W hW
  exact ⟨ArtinGaloisProofs.WhittakerLatticeAverage.columnAverage_mem_whittakerModel D hW, ArtinGaloisProofs.WhittakerLatticeAverage.flatAverage_mem_whittakerModel D hW⟩
