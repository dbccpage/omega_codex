import MUBFullBridge.CellIndexTransport
import MUBFullBridge.MeasurementFrame

/-!
# Recovering physical coordinates from the two numbered witness stages

The first matrix acts on the two complex ket columns of the candidate, with
its rows and columns in producer order. The selected second matrix acts on
the 28 increasing pairs, numbered by their lexicographic indices.
-/
namespace MUBFullBridge.CellIndexTransport
open WithLp
open scoped Matrix.Norms.L2Operator
open MidpointBraRounding QuaternionicBridge MeasurementFrame ExteriorPerturbation

noncomputable section

abbrev numberedKet (W : Matrix (Fin 12) (Fin 8) ℂ) : Matrix KetIndex (Fin 8) ℂ :=
  W.submatrix ketEquiv.symm id
abbrev numberedMinors (V : Matrix (Fin 28) (Fin 12) ℂ) : Matrix Pair8 (Fin 12) ℂ :=
  V.submatrix pairEquiv id

def numberedSelectedH (W : Matrix (Fin 12) (Fin 8) ℂ) (sel : Fin 16 → Fin 20) :
    Matrix (Fin 16) (Fin 28) ℂ :=
  (frame * exteriorMatrix W).submatrix sel pairEquiv.symm

theorem exterior_reindex (W : Matrix (Fin 12) (Fin 8) ℂ) :
    exteriorOfW (numberedKet W) = exteriorMatrix W := by
  ext ij ab
  simp [exteriorOfW, exteriorEntry, exteriorMatrix, numberedKet, show ketIndex = ketEquiv from rfl]

private theorem bra_back (arc : Nat) (t : ℝ) :
    (physical arc t).submatrix braEquiv.symm ketEquiv.symm =
      equalSignBraMatrix (labels arc).1 (labels arc).2.1 (cayley (labels arc).2.2 t) := by
  ext i j
  change equalSignBra _ _ _ (rowLabel (braEquiv.symm i)) (colLabel (ketEquiv.symm j)) = _
  rw [← ket_equiv_label, Equiv.apply_symm_apply]
  change equalSignBra _ _ _ (braEquiv (braEquiv.symm i)) j = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem selected_back (U : Matrix (Fin 12) (Fin 8) ℂ) (sel : Fin 16 → Fin 20) :
    (numberedSelectedH U sel).submatrix id pairEquiv = projectedSelectedH physicalMeasurement sel (numberedKet U) := by
  rw [selected_frame_pullback, exterior_reindex]
  ext i j
  change (frame * exteriorMatrix U) (sel i) (pairEquiv.symm (pairEquiv j)) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem transported_span {m n k : Nat} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix (Fin m) (Fin n) ℂ) (U : Matrix (Fin n) (Fin k) ℂ)
    (e : Fin m ≃ ι) (f : Fin n ≃ κ) {s : ℝ}
    (hker : ∀ x, A.toEuclideanLin (U.toEuclideanLin x) = 0)
    (hl : ∀ x, s*‖x‖ ≤ ‖U.toEuclideanLin x‖) :
    (∀ x, (A.submatrix e.symm f.symm).toEuclideanLin ((U.submatrix f.symm id).toEuclideanLin x) = 0) ∧
    ∀ x, s*‖x‖ ≤ ‖(U.submatrix f.symm id).toEuclideanLin x‖ := by
  have hu (x) : (U.submatrix f.symm id).toEuclideanLin x = revec f (U.toEuclideanLin x) :=
    submatrix_apply U f (Equiv.refl _) x
  constructor
  · intro x
    rw [hu, submatrix_apply, hker]
    rfl
  · intro x
    rw [hu, revec_norm]
    exact hl x

/-- A unit quaternionic candidate orthogonal to the pair and unbiased to the
selected physical measurements yields unit ket columns in the first exact kernel
and an exterior vector in the second. The coordinate bound uses their verified
lower stretches and measures Euclidean norm over all such candidates. -/
theorem numbered_coordinates (arc : Nat) (t : ℝ) (sel : Fin 16 → Fin 20) (v : RayVector)
    (hv : Normalized v)
    (ho : ∀ m, innerH (equalSignRay (labels arc).1 (labels arc).2.1 m (cayley (labels arc).2.2 t)) v = 0)
    (hu : ∀ j, Unbiased (physicalMeasurement (sel j)) v)
    (U : Matrix (Fin 12) (Fin 8) ℂ) (Y : Matrix (Fin 28) (Fin 12) ℂ)
    {sW sV : ℝ} (hsW : 0 < sW) (hsV : 0 < sV)
    (hA : Function.Surjective (physical arc t).toEuclideanLin)
    (hU : ∀ x, (physical arc t).toEuclideanLin (U.toEuclideanLin x) = 0)
    (hW : ∀ x, sW * ‖x‖ ≤ ‖U.toEuclideanLin x‖)
    (hH : Function.Surjective (numberedSelectedH U sel).toEuclideanLin)
    (hY : ∀ x, (numberedSelectedH U sel).toEuclideanLin (Y.toEuclideanLin x) = 0)
    (hV : ∀ x, sV * ‖x‖ ≤ ‖Y.toEuclideanLin x‖) :
    ∃ (a b : CVec (Fin 8)) (z : CVec (Fin 12)),
      (numberedKet U).toEuclideanLin a = toLp 2 (ketOne v) ∧
      (numberedKet U).toEuclideanLin b = toLp 2 (ketTwo v) ∧
      (numberedMinors Y).toEuclideanLin z = coordinateWedge a b ∧ ‖z‖ ≤ 1/(sW^2*sV) := by
  have h₁ := transported_span (physical arc t) U braEquiv ketEquiv hU hW
  have h₂ := transported_span (numberedSelectedH U sel) Y (Equiv.refl _) pairEquiv.symm hY hV
  have hA' := submatrix_surjective _ braEquiv ketEquiv hA
  have hH' := submatrix_surjective _ (Equiv.refl _) pairEquiv.symm hH
  rw [bra_back] at h₁ hA'
  change Function.Surjective ((numberedSelectedH U sel).submatrix id pairEquiv).toEuclideanLin at hH'
  rw [selected_back] at hH'
  have hY' : ∀ x, ((numberedSelectedH U sel).submatrix id pairEquiv).toEuclideanLin
      ((numberedMinors Y).toEuclideanLin x) = 0 := by
    simpa [numberedMinors] using h₂.1
  rw [selected_back] at hY'
  exact measured_kernel_coordinates _ _ _ v hv ho sel hu (numberedKet U) (numberedMinors Y)
    hsW hsV hA' h₁.1 h₁.2 hH' hY' (by simpa [numberedMinors] using h₂.2)

#print axioms exterior_reindex
#print axioms numbered_coordinates
end
end MUBFullBridge.CellIndexTransport
