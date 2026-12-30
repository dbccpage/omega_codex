import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIdentity.BlockShear
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5_x2
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

def Xof {n r : ℕ} {K : Type} (p1 : Fin (n - r - 1) × Fin r → K) (xr : Fin r → K) : Fin (n - r) → Fin r → K :=
  fun i => if h : i.val < n - r - 1 then (fun c => p1 (⟨i.val, h⟩, c)) else xr

def Asm {n r : ℕ} (h : r < n) (w : Par n r Q.y.K) : Tri n → Q.y.K :=
  MeasurableEquiv.piCongrLeft (fun _ : Tri n => Q.y.K) (idx h)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => Q.y.K)).symm (w.1,
      (MeasurableEquiv.sumPiEquivProdPi (fun _ => Q.y.K)).symm (w.2.1,
        (MeasurableEquiv.sumPiEquivProdPi (fun _ => Q.y.K)).symm w.2.2)))

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem Asm_mp {n r : ℕ} (h : r < n) :
    MeasurePreserving (Asm Q h) (ParameterProductMeasure Q n r) (Measure.pi fun _ : Tri n => Q.Dy.dx) := by
  have m3 := measurePreserving_sumPiEquivProdPi_symm (fun _ : (Fin (n - r - 1) × Fin r) ⊕ Tri (n - r) => Q.Dy.dx)
  have m2 := (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin r ⊕ ((Fin (n - r - 1) × Fin r) ⊕ Tri (n - r)) => Q.Dy.dx)).comp ((MeasurePreserving.id _).prod m3)
  have m1 := (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Tri r ⊕ (Fin r ⊕ ((Fin (n - r - 1) × Fin r) ⊕ Tri (n - r))) => Q.Dy.dx)).comp
      ((MeasurePreserving.id _).prod m2)
  exact (measurePreserving_piCongrLeft (fun _ : Tri n => Q.Dy.dx) (idx h)).comp m1

theorem Asm_Sh {n r : ℕ} (h : r < n) (b : Tri r → Q.y.K) (xr : Fin r → Q.y.K) (p1 : Fin (n - r - 1) × Fin r → Q.y.K)
    (u : Tri (n - r) → Q.y.K) :
    Asm Q h (BlockShearMap Q (b, (xr, (p1, u)))) = ConjugatedQuotientCoords Q h.le b u (Matrix.of (Xof p1 xr)) := by
  funext p
  obtain ⟨q, rfl⟩ := (idx h).surjective p
  simp only [Asm, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rcases q with q | c | ic | q
  · have := Fin.lt_def.1 q.2
    simp [BlockShearMap, ConjugatedQuotientCoords, idx, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  · simp [BlockShearMap, ConjugatedQuotientCoords, idx, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    rw [dif_neg (by omega)]
    simp [QuotientOffDiagonalBlock, OneSubScaledSquare, Matrix.mul_apply, Matrix.vecMul, dotProduct, Xof]
  · simp [BlockShearMap, ConjugatedQuotientCoords, idx, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    rw [dif_neg (by omega)]
    simp [QuotientOffDiagonalBlock, OneSubScaledSquare, Matrix.mul_apply, Matrix.vecMul, dotProduct, Xof]
  · simp [BlockShearMap, ConjugatedQuotientCoords, idx, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    intro h1; exfalso; have := q.1.1.2; omega

end ArtinGaloisProofs.a5_x2
