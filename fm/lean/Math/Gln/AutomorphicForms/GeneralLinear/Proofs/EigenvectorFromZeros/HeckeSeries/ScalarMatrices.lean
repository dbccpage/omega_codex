import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeSeries.ConjugationBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.UltrametricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeSeriesInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem glob (kit : AdelicBasicFactsHold) {S : Set (Pl k)} {M : (Ad k)ˣ} {κ : G k (m + 1)} (hκ : Near S 0 M κ) (v : Pl k)
    (a y : GL (Fin m) (v.adicCompletion k))
    (hW : (∀ i j, ‖((U y)⁻¹ * (gv v κ * (U a)⁻¹) * U y).val i j‖ ≤ 1 ∧ ‖((U y)⁻¹ * (gv v κ * (U a)⁻¹) * U y).inv i j‖ ≤ 1) ∧
      ∀ i j, ‖(((U y)⁻¹ * (gv v κ * (U a)⁻¹) * U y).val - 1) i j‖ ≤ ‖pv v M.val‖) :
    Near Set.univ 0 M ((uh (finitePlaceEmbedding v y))⁻¹ * (κ * (uh (finitePlaceEmbedding v a))⁻¹) * uh (finitePlaceEmbedding v y)) := by
  have C0 := kit.cmp k m
  have C1 := kit.cmp k (m + 1)
  have gu : ∀ w (h : G k m), gv w (uh h) = U (gv w h) := fun w h => ((kit.mat (Ad k) (m + 1)).map _ (pv w)).2.1 m _ h
  have gi : ∀ h : G k m, glInfiniteComponent (uh h) = U (glInfiniteComponent h) := fun h => ((kit.mat (Ad k) (m + 1)).map _ pinf).2.1 m _ h
  refine ⟨?_, fun w hw => absurd (Set.mem_univ w) hw, fun w => ?_⟩
  · have : glInfiniteComponent ((uh (finitePlaceEmbedding v y))⁻¹ * (κ * (uh (finitePlaceEmbedding v a))⁻¹) * uh (finitePlaceEmbedding v y)) = glInfiniteComponent κ := by
      simp only [map_mul, map_inv, gi, (C0.jF v _).1, map_one, inv_one, one_mul, mul_one]
    rw [this]; exact hκ.1
  · by_cases e : w = v
    · subst e
      have : gv w ((uh (finitePlaceEmbedding w y))⁻¹ * (κ * (uh (finitePlaceEmbedding w a))⁻¹) * uh (finitePlaceEmbedding w y)) = (U y)⁻¹ * (gv w κ * (U a)⁻¹) * U y := by
        simp only [map_mul, map_inv, gu, (C0.jF w _).2.1]
      rw [this]; exact ⟨(C1.ko w _).2 hW.1, hW.2⟩
    · have : gv w ((uh (finitePlaceEmbedding v y))⁻¹ * (κ * (uh (finitePlaceEmbedding v a))⁻¹) * uh (finitePlaceEmbedding v y)) = gv w κ := by
        simp only [map_mul, map_inv, gu, (C0.jF v _).2.2 w e, map_one, inv_one, one_mul, mul_one]
      rw [this]; exact hκ.2.2 w

theorem step {M : (Ad k)ˣ} {Φ F : G k (m + 1) → ℂ} (lev : Lev Set.univ M Φ) (v : Pl k)
    (μ : GL (Fin m) (v.adicCompletion k) →₀ ℂ) (hF : ∀ g, F g = μ.sum fun x c => c * Φ (g * uh (finitePlaceEmbedding v x))) (kh : IsSmallerCompactInvariant v F)
    (κ : G k (m + 1)) (a t : GL (Fin m) (v.adicCompletion k)) (hc : a * t = t * a) (ha : a ∈ KO v m)
    (hY : ∀ x ∈ μ.support, Near Set.univ 0 M ((uh (finitePlaceEmbedding v (t * x)))⁻¹ * (κ * (uh (finitePlaceEmbedding v a))⁻¹) * uh (finitePlaceEmbedding v (t * x))))
    (g : G k (m + 1)) : F (g * κ * uh (finitePlaceEmbedding v t)) = F (g * uh (finitePlaceEmbedding v t)) := by
  have hc' : uh (finitePlaceEmbedding v a) * uh (finitePlaceEmbedding v t) = uh (finitePlaceEmbedding v t) * uh (finitePlaceEmbedding v a) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hc]
  have e1 : g * κ * uh (finitePlaceEmbedding v t) = g * (κ * (uh (finitePlaceEmbedding v a))⁻¹) * uh (finitePlaceEmbedding v t) * uh (finitePlaceEmbedding v a) := by
    rw [mul_assoc _ (uh (finitePlaceEmbedding v t)) (uh (finitePlaceEmbedding v a)), ← hc']; group
  rw [e1, kh a ha, hF, hF]
  refine Finsupp.sum_congr fun x hx => ?_
  have e2 : g * (κ * (uh (finitePlaceEmbedding v a))⁻¹) * uh (finitePlaceEmbedding v t) * uh (finitePlaceEmbedding v x) = g * uh (finitePlaceEmbedding v t) * uh (finitePlaceEmbedding v x) *
      ((uh (finitePlaceEmbedding v (t * x)))⁻¹ * (κ * (uh (finitePlaceEmbedding v a))⁻¹) * uh (finitePlaceEmbedding v (t * x))) := by
    rw [map_mul, map_mul]; group
  rw [e2, lev _ _ (hY x hx)]

theorem mul_scalarMatrix_comm₆ {R : Type} [CommRing R] (a : GL (Fin m) R) (z : Rˣ) : a * blockScalarDiagonal m z = blockScalarDiagonal m z * a := by
  apply Units.ext
  ext i j
  show (a.val * (diagonal _ : Matrix (Fin m) (Fin m) R)) i j = ((diagonal _ : Matrix (Fin m) (Fin m) R) * a.val) i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, if_pos i.2, if_pos j.2, mul_comm]

theorem scalar_mul_val_apply {R : Type} [CommRing R] (x : GL (Fin m) R) (z : Rˣ) (i j : Fin m) : (blockScalarDiagonal m z * x).val i j = z * x.val i j := by
  show ((diagonal _ : Matrix (Fin m) (Fin m) R) * x.val) i j = _
  rw [Matrix.diagonal_mul, if_pos i.2]

end GeneralLinearForms.Proofs₂.HeckeSeriesInvariance
