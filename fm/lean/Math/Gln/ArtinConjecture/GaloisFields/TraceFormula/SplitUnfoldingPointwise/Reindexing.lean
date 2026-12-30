import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfoldingPointwise.IndexEquivalences
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfoldingPointwise.PushforwardMeasure
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnipotentFourier.TriangularChange
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnfolding
open ArtinGalois.EllipticWhittakerLocal

section lin
variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x)

def columnwiseMulMatrix {r L : ℕ} (a : Matrix (Fin r) (Fin r) x.K) : Matrix (Fin r × Fin L) (Fin r × Fin L) x.K :=
  Matrix.of fun p q => if p.2 = q.2 then a q.1 p.1 else 0

theorem vecMul_columnwiseMulMatrix {r L : ℕ} (a : Matrix (Fin r) (Fin r) x.K) (v : Fin r × Fin L → x.K) :
    v ᵥ* columnwiseMulMatrix a = fun q => ∑ k, a q.1 k * v (k, q.2) := by
  funext q
  simp only [vecMul, dotProduct, columnwiseMulMatrix, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single q.2]
  · simp [mul_comm]
  · intro b _ hb; simp [hb]
  · simp

theorem det_columnwiseMulMatrix {r L : ℕ} (a : Matrix (Fin r) (Fin r) x.K) : (columnwiseMulMatrix (L := L) a).det = a.det ^ L := by
  have : columnwiseMulMatrix (L := L) a = blockDiagonal fun _ : Fin L => aᵀ := by
    refine Matrix.ext fun p q => ?_
    simp [columnwiseMulMatrix, blockDiagonal_apply, eq_comm]
  rw [this, det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    det_transpose]

theorem lin_map {r L : ℕ} (a : Matrix (Fin r) (Fin r) x.K) (ha : IsUnit a.det) :
    (Measure.pi fun _ : Fin r × Fin L => D.dx).map (fun v : Fin r × Fin L → x.K => fun q : Fin r × Fin L => ∑ k, a⁻¹ q.1 k * v (k, q.2)) =
      ENNReal.ofReal (‖a.det‖ ^ L) • Measure.pi fun _ => D.dx := by
  have hd : (columnwiseMulMatrix (L := L) a⁻¹).det ≠ 0 := by
    rw [det_columnwiseMulMatrix]; exact pow_ne_zero _ (Matrix.isUnit_nonsing_inv_det a ha).ne_zero
  have := ArtinGaloisProofs.LocalRankinSelbergIntegrals.map_vecMul_idx D (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd)
  simp only [ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu, Matrix.GeneralLinearGroup.val_mkOfDetNeZero] at this
  have e : (fun v : Fin r × Fin L → x.K => fun q => ∑ k, a⁻¹ q.1 k * v (k, q.2)) = fun v => v ᵥ* columnwiseMulMatrix a⁻¹ :=
    funext fun v => (vecMul_columnwiseMulMatrix a⁻¹ v).symm
  rw [e, this, det_columnwiseMulMatrix, det_nonsing_inv, Ring.inverse_eq_inv', norm_pow, norm_inv, inv_pow, inv_inv]

end lin

section split
variable {x : LocalCorrespondence.LF} (μ : Measure x.K) [SigmaFinite μ]

def splitG {ι ι₁ ι₂ : Type} (e : ι ≃ ι₁ ⊕ ι₂) : (ι → x.K) ≃ᵐ (ι₁ → x.K) × (ι₂ → x.K) :=
  (MeasurableEquiv.piCongrLeft (fun _ => x.K) e).trans (MeasurableEquiv.sumPiEquivProdPi fun _ => x.K)

theorem splitG_apply {ι ι₁ ι₂ : Type} (e : ι ≃ ι₁ ⊕ ι₂) (v : ι → x.K) :
    splitG e v = (fun i => v (e.symm (.inl i)), fun j => v (e.symm (.inr j))) := by
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · show (Equiv.piCongrLeft (fun _ => x.K) e v) (Sum.inl p) = _
    rw [Equiv.piCongrLeft_apply_eq_cast, cast_eq]
  · show (Equiv.piCongrLeft (fun _ => x.K) e v) (Sum.inr p) = _
    rw [Equiv.piCongrLeft_apply_eq_cast, cast_eq]

theorem splitG_symm_apply {ι ι₁ ι₂ : Type} (e : ι ≃ ι₁ ⊕ ι₂) (f : ι₁ → x.K) (g : ι₂ → x.K) :
    (splitG e).symm (f, g) = fun i => Sum.elim f g (e i) := by
  rw [MeasurableEquiv.symm_apply_eq, splitG_apply]
  simp

theorem splitG_mp {ι ι₁ ι₂ : Type} [Fintype ι] [Fintype ι₁] [Fintype ι₂] (e : ι ≃ ι₁ ⊕ ι₂) :
    MeasurePreserving (splitG (x := x) e) (Measure.pi fun _ => μ) ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ => μ)).comp (measurePreserving_piCongrLeft (fun _ : ι₁ ⊕ ι₂ => μ) e)

theorem reidx_mp {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι) :
    MeasurePreserving (fun v : ι → x.K => fun i' => v (e i')) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  have := measurePreserving_piCongrLeft (fun _ : ι' => μ) e.symm
  convert this using 1
  funext v i'
  show v (e i') = (Equiv.piCongrLeft (fun _ => x.K) e.symm v) i'
  rw [Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm]

end split

end ArtinGaloisProofs.SplitUnfolding
