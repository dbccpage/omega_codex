import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.MonodromyKernelEigenvalues
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SmallParameterLocalFactorBounds
open LocalCorrespondence LocalCorrespondence.LF
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem mulVec_mem_invN (V : WD x n) (Φ : x.W) : ∀ a ∈ V.inertiaInvariantsKerMonodromy, V.ρ Φ *ᵥ a ∈ V.inertiaInvariantsKerMonodromy := by
  intro a ha
  simp only [WD.inertiaInvariantsKerMonodromy, WD.inv, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at ha ⊢
  constructor
  · intro w hw
    have h := ha.1 (Φ⁻¹ * w * Φ) (by rw [deg_mul, deg_mul, deg_inv, hw]; ring)
    have : V.ρ w *ᵥ V.ρ Φ *ᵥ a = V.ρ Φ *ᵥ V.ρ (Φ⁻¹ * w * Φ) *ᵥ a := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul]
      congr 2
      group
    rw [this, h]
  · have e := congrArg (· *ᵥ a) (V.rel Φ)
    simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, ha.2, Matrix.mulVec_zero] at e
    exact (smul_eq_zero.1 e.symm).resolve_left (nrm_ne _ _)

theorem exists_eigenvector_ker_monodromy_of_inverse_lFactor_zero (V : WD x n) (Φ : x.W) (s : ℂ) (h : V.WeilDeligneLFactorInv Φ s = 0) :
    ∃ a : Fin n → ℂ, a ≠ 0 ∧ V.N *ᵥ a = 0 ∧ V.ρ Φ *ᵥ a = (x.q : ℂ) ^ s • a := by
  have hst : ∀ a ∈ V.inertiaInvariantsKerMonodromy, (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin a ∈ V.inertiaInvariantsKerMonodromy := fun a ha => by
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact V.inertiaInvariantsKerMonodromy.sub_mem ha (V.inertiaInvariantsKerMonodromy.smul_mem _ (mulVec_mem_invN V Φ a ha))
  rw [WD.WeilDeligneLFactorInv, LocalCorrespondence.detOn, dif_pos hst] at h
  obtain ⟨⟨a, ha⟩, hk, ha0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
  refine ⟨a, fun e => ha0 (Subtype.ext e), ?_, ?_⟩
  · simpa using (Submodule.mem_inf.1 ha).2
  · have e := congrArg Subtype.val (LinearMap.mem_ker.1 hk)
    simp only [LinearMap.restrict_apply, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, ZeroMemClass.coe_zero, sub_eq_zero] at e
    have hq : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by linarith [q_one_lt x])
    conv_rhs => rw [e]
    rw [smul_smul, ← cpow_add _ _ hq, add_neg_cancel, cpow_zero, one_smul]

theorem small_bounds {U : WD x n} (hU : ArtinGalois.Par.SmallF U) (Φ : x.W) (hΦ : deg Φ = -1) (μ : ℂ) (a : Fin n → ℂ)
    (ha : a ≠ 0) : (U.N *ᵥ a = 0 → U.ρ Φ *ᵥ a = μ • a → ‖μ‖ < (x.q : ℝ) ^ (1 / 2 : ℝ)) ∧
      (U.Nᵀ *ᵥ a = 0 → (U.ρ Φ)ᵀ *ᵥ a = μ • a → (x.q : ℝ) ^ (-1 / 2 : ℝ) < ‖μ‖) := by
  obtain ⟨k, d, V, t, hV, ⟨hn, j, hsp, hj⟩, -⟩ := hU
  have hq := qR_one_lt x
  have hq0 : (0 : ℝ) < x.q := by linarith
  let ψ : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] (Fin n → ℂ) := ∑ i, (j i).mulVecLin ∘ₗ LinearMap.proj i
  have hψ : ∀ c, ψ c = ∑ i, j i *ᵥ c i := fun c => by simp [ψ, LinearMap.sum_apply]
  have hs : Function.Surjective ψ := by
    refine LinearMap.range_eq_top.1 ?_
    rw [eq_top_iff, ← hsp]
    refine iSup_le fun i => ?_
    rintro _ ⟨b, rfl⟩
    refine ⟨Pi.single i b, ?_⟩
    rw [hψ, Finset.sum_eq_single i (fun o _ ho => by simp [ho]) (by simp)]
    simp
  have hi : Function.Injective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_pi_fintype, hn])).2 hs
  have hν : ∀ i, ‖nrm (t i : ℂ) Φ‖ = (x.q : ℝ) ^ (-t i) := fun i => by rw [norm_nrm, hΦ]; simp
  constructor
  · intro hN he
    obtain ⟨c, rfl⟩ := hs a
    have h1 : (fun i => (V i).N *ᵥ c i) = 0 := hi (by
      rw [map_zero, hψ, ← hN, hψ, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (hj i).1])
    have h2 : (fun i => nrm (t i : ℂ) Φ • ((V i).ρ Φ *ᵥ c i)) = μ • c := hi (by
      rw [map_smul, ← he, hψ, hψ, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (hj i).2 Φ, Matrix.smul_mulVec])
    obtain ⟨i, hci⟩ : ∃ i, c i ≠ 0 := Function.ne_iff.1 fun h => ha ((congrArg ψ h).trans (map_zero ψ))
    have e : (V i).ρ Φ *ᵥ c i = (μ / nrm (t i : ℂ) Φ) • c i := by
      rw [div_eq_inv_mul, ← smul_smul, show μ • c i = nrm (t i : ℂ) Φ • ((V i).ρ Φ *ᵥ c i) from (congr_fun h2 i).symm,
        inv_smul_smul₀ (nrm_ne _ _)]
    have h := (frobenius_eigenvalue_bounds_on_ker (hV i).1 Φ hΦ _ _ hci).1 (congr_fun h1 i) e
    rw [norm_div, div_le_one (norm_pos_iff.2 (nrm_ne _ _)), hν] at h
    exact h.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hq (by linarith [(abs_lt.1 (hV i).2).1]))
  · intro hN he
    obtain ⟨i, hci⟩ : ∃ i, (j i)ᵀ *ᵥ a ≠ 0 := by
      by_contra! h
      refine ha (dotProduct_eq_zero a fun y => ?_)
      obtain ⟨c, rfl⟩ := hs y
      rw [hψ, dotProduct_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h i, zero_dotProduct]
    have h1 := congrArg (fun A : Matrix (Fin n) (Fin (d i)) ℂ => Aᵀ *ᵥ a) (hj i).1
    simp only [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hN, Matrix.mulVec_zero] at h1
    have h2 := congrArg (fun A : Matrix (Fin n) (Fin (d i)) ℂ => Aᵀ *ᵥ a) ((hj i).2 Φ)
    simp only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, he,
      Matrix.mulVec_smul] at h2
    have e : ((V i).ρ Φ)ᵀ *ᵥ ((j i)ᵀ *ᵥ a) = (μ / nrm (t i : ℂ) Φ) • ((j i)ᵀ *ᵥ a) := by
      rw [div_eq_inv_mul, ← smul_smul, h2, inv_smul_smul₀ (nrm_ne _ _)]
    have h := (frobenius_eigenvalue_bounds_on_ker (hV i).1 Φ hΦ _ _ hci).2 h1.symm e
    rw [norm_div, one_le_div (norm_pos_iff.2 (nrm_ne _ _)), hν] at h
    exact (Real.rpow_lt_rpow_of_exponent_lt hq (by linarith [(abs_lt.1 (hV i).2).2])).trans_le h

theorem finite_place (U U' : WD x n) (Φ : x.W) (s : ℂ) (hU : ArtinGalois.Par.SmallF U) (hd : U.IsDual U')
    (hΦ : deg Φ = -1) (h : U.WeilDeligneLFactorInv Φ s = 0) : U'.WeilDeligneLFactorInv Φ (1 - s) ≠ 0 := by
  intro h'
  have hq := qR_one_lt x
  have hpos : 0 < x.q := by linarith [q_one_lt x]
  have hq0 : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
  obtain ⟨a, ha, hN, he⟩ := exists_eigenvector_ker_monodromy_of_inverse_lFactor_zero U Φ s h
  have l1 := (small_bounds hU Φ hΦ _ a ha).1 hN he
  obtain ⟨a', ha', hN', he'⟩ := exists_eigenvector_ker_monodromy_of_inverse_lFactor_zero U' Φ (1 - s) h'
  obtain ⟨B, hB1, hB2⟩ := hd
  have hb : B.val *ᵥ a' ≠ 0 := by
    intro e
    refine ha' ?_
    have := congrArg (B⁻¹.val *ᵥ ·) e
    simpa [Matrix.mulVec_mulVec] using this
  have hbN : U.Nᵀ *ᵥ (B.val *ᵥ a') = 0 := by
    rw [Matrix.mulVec_mulVec, hB1, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hN', Matrix.mulVec_zero, neg_zero]
  have hbe : (U.ρ Φ)ᵀ *ᵥ (B.val *ᵥ a') = (x.q : ℂ) ^ (s - 1) • (B.val *ᵥ a') := by
    have e := congrArg (· *ᵥ a') (hB2 Φ)
    simp only [← Matrix.mulVec_mulVec, he', Matrix.mulVec_smul] at e
    conv_rhs => rw [← e]
    rw [smul_smul, ← cpow_add _ _ hq0, show s - 1 + (1 - s) = 0 by ring, cpow_zero, one_smul]
  have l2 := (small_bounds hU Φ hΦ _ _ hb).2 hbN hbe
  rw [Complex.norm_natCast_cpow_of_pos hpos, Real.rpow_lt_rpow_left_iff hq] at l1 l2
  simp only [sub_re, one_re] at l2
  linarith

end ArtinGaloisProofs.SmallParameterLocalFactorBounds
