import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertLocalField
set_option autoImplicit false
open NumberField Filter Matrix
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.LocalTestBoundedness
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n : ℕ}

theorem conjMatrix_mul₂ (A B : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (A * B) = Q.entrywiseConjugate A * Q.entrywiseConjugate B := by
  ext i j; simp [QL.entrywiseConjugate, Matrix.mul_apply, map_sum, map_mul]

theorem conjMatrix_smul_one_add_smul (a b : Q.x.K) (B : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.entrywiseConjugate (a • (1 : Matrix (Fin n) (Fin n) Q.x.K) + b • B) = Q.σ a • 1 + Q.σ b • Q.entrywiseConjugate B := by
  ext i j; by_cases h : i = j <;> simp [QL.entrywiseConjugate, h, map_add, map_mul]

theorem conjMatrix_conjMatrix₂ (B : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (Q.entrywiseConjugate B) = B := by
  ext i j; simp [QL.entrywiseConjugate, ArtinGaloisProofs.InertUnramifiedVector.σσ]

theorem continuous_conjMatrix₂ : Continuous (fun B : Matrix (Fin n) (Fin n) Q.x.K => Q.entrywiseConjugate B) :=
  Continuous.matrix_map continuous_id Q.cont

theorem key (θ : Q.x.K) (s s' : Matrix (Fin n) (Fin n) Q.x.K) (hs : Q.InLocalSymmetricSpace s) (hs' : Q.InLocalSymmetricSpace s') :
    s * Q.entrywiseConjugate (θ • 1 + Q.σ θ • (s * Q.entrywiseConjugate s')) = (θ • 1 + Q.σ θ • (s * Q.entrywiseConjugate s')) * s' := by
  have h1 : s * Q.entrywiseConjugate s = 1 := hs
  have h2 : Q.entrywiseConjugate s' * s' = 1 := mul_eq_one_comm.1 hs'
  rw [conjMatrix_smul_one_add_smul, conjMatrix_mul₂, conjMatrix_conjMatrix₂, ArtinGaloisProofs.InertUnramifiedVector.σσ]
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, mul_one, one_mul,
    ← mul_assoc, h1, one_mul, mul_assoc, h2, mul_one, add_comm]

theorem locBdd (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (hΦ : Q.Test ω Φ)
    (s : Matrix (Fin n) (Fin n) Q.x.K) : ∃ U ∈ 𝓝 s, ∀ x ∈ U, ‖Φ x‖ ≤ ‖Φ s‖ := by
  obtain ⟨h0, ⟨V, hV, hinv⟩, -, -⟩ := hΦ
  have hc : Continuous (fun x : Matrix (Fin n) (Fin n) Q.x.K => x * Q.entrywiseConjugate x) :=
    continuous_id.matrix_mul (continuous_conjMatrix₂ Q)
  by_cases hs : Q.InLocalSymmetricSpace s
  · obtain ⟨θ, -, hθ⟩ := ArtinGaloisProofs.InertUnramifiedVector.exists_trace Q
    let Af : Matrix (Fin n) (Fin n) Q.x.K → Matrix (Fin n) (Fin n) Q.x.K := fun x => θ • 1 + Q.σ θ • (s * Q.entrywiseConjugate x)
    have hAc : Continuous Af :=
      continuous_const.add ((continuous_const.matrix_mul (continuous_conjMatrix₂ Q)).const_smul (Q.σ θ))
    have hAs : Af s = 1 := by
      show θ • 1 + Q.σ θ • (s * Q.entrywiseConjugate s) = 1
      rw [show s * Q.entrywiseConjugate s = 1 from hs, ← add_smul, hθ, one_smul]
    have hU0 : {M : Matrix (Fin n) (Fin n) Q.x.K | IsUnit M.det} ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) Q.x.K) := by
      have ho : IsOpen {M : Matrix (Fin n) (Fin n) Q.x.K | IsUnit M.det} := by
        have : {M : Matrix (Fin n) (Fin n) Q.x.K | IsUnit M.det} = (fun M : Matrix (Fin n) (Fin n) Q.x.K => M.det) ⁻¹' {d | d ≠ 0} := by
          ext M; simp [isUnit_iff_ne_zero]
        rw [this]; exact isOpen_ne.preimage (continuous_id.matrix_det)
      exact ho.mem_nhds (by simp)
    refine ⟨Af ⁻¹' (V ∩ {M | IsUnit M.det}), hAc.continuousAt.preimage_mem_nhds (by rw [hAs]; exact inter_mem hV hU0), ?_⟩
    intro x ⟨hxV, hxU⟩
    by_cases hx : Q.InLocalSymmetricSpace x
    · have e : Q.act s (Af x) = x := by
        unfold QL.act
        rw [mul_assoc, key Q θ s x hs hx]
        exact Matrix.nonsing_inv_mul_cancel_left _ _ hxU
      rw [← e, hinv s (Af x) hxV]
    · rw [h0 x hx, norm_zero]; exact norm_nonneg _
  · have ho : IsOpen {x : Matrix (Fin n) (Fin n) Q.x.K | ¬ Q.InLocalSymmetricSpace x} := (isClosed_eq hc continuous_const).isOpen_compl
    refine ⟨_, ho.mem_nhds hs, fun x hx => ?_⟩
    rw [h0 x hx, norm_zero]; exact norm_nonneg _

theorem test_bdd (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (hΦ : Q.Test ω Φ) :
    ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B := by
  have hK : IsCompact (tsupport Φ) := hΦ.2.2.1
  choose U hU hUb using locBdd Q ω Φ hΦ
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover U (fun x _ => hU x)
  refine ⟨∑ y ∈ t, ‖Φ y‖, fun x => ?_⟩
  by_cases hx : x ∈ tsupport Φ
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
    exact (hUb y x hxy).trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) hy)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
end ArtinGaloisProofs.LocalTestBoundedness
