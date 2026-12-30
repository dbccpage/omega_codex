import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitJointConvergence.LeftInverseContinuity
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalJointIntegrability.oj
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_conv (eN val_eN_inl val_eN_inr submatrix_sX_eq_fromBlocks₂ bar_mul bar_up)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r j : ℕ}

variable (h : r ≤ n) (hrj : r ≤ j) (h2 : 2 * r < n) (hjn : j < n)

include h hrj h2 hjn in
theorem p_compact (K : Set (Matrix (Fin n) (Fin n) Q.x.K)) (hK : IsCompact K) :
    ∃ C : Set ((Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) ×
      (Fin r × Fin (n - j - 1) → Q.x.K)))), IsCompact C ∧
      ∀ X yd yk z, Q.act (Q.sX n r (Q.eJ n r j)) (Q.stabiliserQuotientSection n r j X yd yk z) ∈ K → (X, (yd, (yk, z))) ∈ C := by
  refine ⟨(fun T : Matrix (Fin n) (Fin n) Q.x.K => orbitMapLeftInverse₂ Q h hrj h2 hjn (T.submatrix (eN h) (eN h))) '' K,
    hK.image ((continuous_recoverPoint Q h hrj h2 hjn).comp (continuous_id.matrix_submatrix _ _)), fun X yd yk z hT => ?_⟩
  exact ⟨_, hT, orbitMapLeftInverse_eq Q h hrj h2 hjn X yd yk z⟩

include h hrj h2 hjn in
theorem p_bound (M : ℝ) : ∃ B : ℝ, ∀ (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K)
    (yk : TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K),
    (∀ a b, ‖Q.act (Q.sX n r (Q.eJ n r j)) (Q.stabiliserQuotientSection n r j X yd yk z) a b‖ ≤ M) →
      (∀ i, ‖X i‖ ≤ B) ∧ (∀ i, ‖yd i‖ ≤ B) ∧ (∀ i, ‖yk i‖ ≤ B) ∧ (∀ i, ‖z i‖ ≤ B) := by
  have hK : IsCompact {T : Matrix (Fin n) (Fin n) Q.x.K | ∀ a b, ‖T a b‖ ≤ M} := by
    have e : {T : Matrix (Fin n) (Fin n) Q.x.K | ∀ a b, ‖T a b‖ ≤ M} =
        Set.univ.pi (fun _ : Fin n => Set.univ.pi (fun _ : Fin n => Metric.closedBall (0 : Q.x.K) M)) := by
      ext T
      refine ⟨fun hT a _ b _ => ?_, fun hT a b => ?_⟩
      · show T a b ∈ Metric.closedBall 0 M
        rw [Metric.mem_closedBall, dist_zero_right]; exact hT a b
      · have : T a b ∈ Metric.closedBall (0 : Q.x.K) M := hT a (Set.mem_univ a) b (Set.mem_univ b)
        rwa [Metric.mem_closedBall, dist_zero_right] at this
    rw [e]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨C, hC, hmem⟩ := p_compact Q h hrj h2 hjn _ hK
  obtain ⟨B, hB⟩ := hC.isBounded.exists_norm_le
  refine ⟨B, fun X yd yk z hT => ?_⟩
  have hb := hB _ (hmem X yd yk z hT)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact (norm_le_pi_norm X i).trans ((norm_fst_le _).trans hb)
  · exact (norm_le_pi_norm yd i).trans ((norm_fst_le _).trans ((norm_snd_le _).trans hb))
  · exact (norm_le_pi_norm yk i).trans ((norm_fst_le _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans hb)))
  · exact (norm_le_pi_norm z i).trans ((norm_snd_le _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans hb)))

end ArtinGaloisProofs.InertOrbitalJointIntegrability.oj
