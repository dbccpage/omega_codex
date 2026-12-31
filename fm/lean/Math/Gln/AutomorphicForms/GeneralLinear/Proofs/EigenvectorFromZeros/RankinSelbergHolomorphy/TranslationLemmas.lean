import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.RightInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergTranslation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃

variable {k : Type} [Field k] [NumberField k] {J : ℕ}

theorem alg (K : AdelicBasicFacts) (u : Pl k) (g g0 : G k (J + 1 + 1)) (z : (u.adicCompletion k)ˣ) (x : Fin (J + 1) → u.adicCompletion k)
    (a' : GL (Fin (J + 1)) (u.adicCompletion k)) (κ : GL (Fin (J + 1 + 1)) (u.adicCompletion k)) (Z : (Ad k)ˣ)
    (e2 : g = g0 * finitePlaceEmbedding u (gv u g)) (cm : ∀ x, finitePlaceEmbedding u x * g0 = g0 * finitePlaceEmbedding u x)
    (e5 : gv u g = blockScalarDiagonal (J + 1 + 1) z * RankinSelbergDefinitions.col (J + 1) x * up (J + 1).le_succ a' * κ)
    (hZ : (blockScalarDiagonal (J + 1 + 1) Z : G k (J + 1 + 1)) = finitePlaceEmbedding u (blockScalarDiagonal (J + 1 + 1) z)) (hh : G k (J + 1)) :
    uh hh * g = blockScalarDiagonal (J + 1 + 1) Z * (uh (hh * finitePlaceEmbedding u a') * (g0 * finitePlaceEmbedding u (col (J + 1) (a'⁻¹.val *ᵥ x)))) * finitePlaceEmbedding u κ := by
  have A := K.mat (u.adicCompletion k) (J + 1 + 1)
  have c1 : ∀ X : G k (J + 1 + 1), finitePlaceEmbedding u (blockScalarDiagonal (J + 1 + 1) z) * X = X * finitePlaceEmbedding u (blockScalarDiagonal (J + 1 + 1) z) := fun X => by
    rw [← hZ]; exact scalarMatrix_commute_left Z X
  have c3 : (finitePlaceEmbedding u (up (J + 1).le_succ a') : G k (J + 1 + 1)) * finitePlaceEmbedding u (col (J + 1) (a'⁻¹.val *ᵥ x)) =
      finitePlaceEmbedding u (col (J + 1) x) * finitePlaceEmbedding u (up (J + 1).le_succ a') := by
    rw [← map_mul, ← map_mul, (A.cj (J + 1) (J + 1).le_succ a' _).1, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_mulVec]
  generalize (finitePlaceEmbedding u (col (J + 1) (a'⁻¹.val *ᵥ x)) : G k (J + 1 + 1)) = Cx' at c3 ⊢
  rw [hZ, map_mul uh, GeneralLinearForms.Proofs₂.LocalRayVector.blockEmbed_localInclusion]
  have e6 : g = g0 * (finitePlaceEmbedding u (blockScalarDiagonal (J + 1 + 1) z) * finitePlaceEmbedding u (col (J + 1) x) * finitePlaceEmbedding u (up (J + 1).le_succ a') * finitePlaceEmbedding u κ) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← e5]; exact e2
  have c2 := cm (up (J + 1).le_succ a')
  generalize (finitePlaceEmbedding u (blockScalarDiagonal (J + 1 + 1) z) : G k (J + 1 + 1)) = D at c1 e6 ⊢
  generalize (finitePlaceEmbedding u (col (J + 1) x) : G k (J + 1 + 1)) = Cx at c3 e6 ⊢
  generalize (finitePlaceEmbedding u (up (J + 1).le_succ a') : G k (J + 1 + 1)) = U at c2 c3 e6 ⊢
  generalize (finitePlaceEmbedding u κ : G k (J + 1 + 1)) = Kk at e6 ⊢
  generalize (uh hh : G k (J + 1 + 1)) = H at *
  have r1 : H * U * (g0 * Cx') = H * g0 * (Cx * U) := by
    rw [mul_assoc, ← mul_assoc U, c2, mul_assoc g0, c3, ← mul_assoc]
  have c4 : D * Cx * U = Cx * U * D := by rw [mul_assoc, c1]
  rw [e6, r1, c1 (H * g0 * (Cx * U)), c4]
  simp only [mul_assoc]

theorem translation_aux_identity [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (c : k) (Sg : Finset (Pl k)) (u : Pl k) (hu : u ∈ Sg) (a' : GL (Fin (J + 1)) (u.adicCompletion k))
    (A1 A2 φ : G k (J + 1) → ℂ) (w0 : ℂ) (key : ∀ hh, A1 hh = w0 * A2 (hh * finitePlaceEmbedding u a')) (hA : Continuous A2) (hN : IsUnipotentEquivariant₃ c A2)
    (hc : Continuous fun y : G k (J + 1) => φ (y * (finitePlaceEmbedding u a')⁻¹)) (hiv : IsInvariantRationalUnipotentFromRow (J + 1) fun y : G k (J + 1) => φ (y * (finitePlaceEmbedding u a')⁻¹)) (s : ℂ) :
    PartialRankinSelbergIntegral c A1 φ Sg s = w0 * exp (-((-lnd (finitePlaceEmbedding u a' : G k (J + 1)) : ℝ) : ℂ) / 2) * exp (s * ((-lnd (finitePlaceEmbedding u a' : G k (J + 1)) : ℝ) : ℂ)) *
      PartialRankinSelbergIntegral c A2 (fun y => φ (y * (finitePlaceEmbedding u a')⁻¹)) Sg s := by
  have C' := K.cmp k (J + 1)
  generalize hη : (finitePlaceEmbedding u a' : G k (J + 1)) = η at *
  unfold PartialRankinSelbergIntegral
  have hD := measurableSet_unipotent_compact_away (n := J + 1) K Sg
  have hpt : ∀ hh : G k (J + 1), A1 hh * co (-c) 0 φ hh * exp ((s - 1 / 2) * lnd hh) =
      w0 * exp (-((-lnd η : ℝ) : ℂ) / 2) * exp (s * ((-lnd η : ℝ) : ℂ)) *
        (A2 (hh * η) * co (-c) 0 (fun y => φ (y * η⁻¹)) (hh * η) * exp ((s - 1 / 2) * lnd (hh * η))) := by
    intro hh
    rw [key, (K.co1 k _ (-c)).rt 0 φ η⁻¹ (hh * η), mul_inv_cancel_right, logDet_mul₄ K.ln]
    have : exp ((s - 1 / 2) * lnd hh) = exp (-((-lnd η : ℝ) : ℂ) / 2) *
        exp (s * ((-lnd η : ℝ) : ℂ)) * exp ((s - 1 / 2) * ((lnd hh + lnd η : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  simp only [hpt]
  rw [integral_const_mul]
  congr 1
  have hDη : ∀ hh : G k (J + 1), hh * η ∈ {h : G k (J + 1) | ∀ w ∉ Sg, NK w h} ↔ hh ∈ {h : G k (J + 1) | ∀ w ∉ Sg, NK w h} := by
    intro hh
    refine forall₂_congr fun w hw => ?_
    have hwu : w ≠ u := fun e => hw (e ▸ hu)
    unfold NK
    rw [map_mul, ← hη, (C'.jF u a').2.2 w hwu, mul_one]
  generalize hG : (fun hh : G k (J + 1) => A2 hh * co (-c) 0 (fun y => φ (y * η⁻¹)) hh * exp ((s - 1 / 2) * lnd hh)) = G1
  have hcont : Continuous G1 := by
    rw [← hG]
    exact (hA.mul (hC k _ (-c) _ _ hc hiv 0 (Nat.zero_le _)).1).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_logDet₃ K.ln))))
  have hB := unipotent_invariant_mul_whittakerCoeff K hC c _ hN _ hc hiv
  have hZ1 : IsInvariantUnipotentTrivialColumns 0 G1 := by
    intro y hh hy
    have e : A2 (y * hh) * co (-c) 0 (fun y => φ (y * η⁻¹)) (y * hh) = A2 hh * co (-c) 0 (fun y => φ (y * η⁻¹)) hh := hB y hh hy
    rw [← hG]
    simp only [e, logDet_mul₄ K.ln, logDet_eq_zero_of_unipotent K y hy.1, zero_add]
  have htr := trR K (Set.indicator {h : G k (J + 1) | ∀ w ∉ Sg, NK w h} G1) (hcont.measurable.indicator hD) (by
      intro y hh hy
      have m : y * hh ∈ {h : G k (J + 1) | ∀ w ∉ Sg, NK w h} ↔ hh ∈ {h : G k (J + 1) | ∀ w ∉ Sg, NK w h} :=
        forall₂_congr fun w _ => GeneralLinearForms.Proofs₂.EulerProductAllPlaces.unipotentCompact_mul_left_iff K.mat w y hh hy
      simp only [Set.indicator_apply, m, hZ1 y hh hy]) η
  have e1 : ∀ hh, A2 (hh * η) * co (-c) 0 (fun y => φ (y * η⁻¹)) (hh * η) * exp ((s - 1 / 2) * lnd (hh * η)) = G1 (hh * η) := fun hh => by
    rw [← hG]
  have e2 : ∀ hh, A2 hh * co (-c) 0 (fun y => φ (y * η⁻¹)) hh * exp ((s - 1 / 2) * lnd hh) = G1 hh := fun hh => by
    rw [← hG]
  simp only [e1]
  rw [← integral_indicator hD, ← integral_indicator hD, ← htr]
  congr 1
  funext hh
  simp only [Set.indicator_apply, hDη]

end GeneralLinearForms.Proofs₂.RankinSelbergTranslation
