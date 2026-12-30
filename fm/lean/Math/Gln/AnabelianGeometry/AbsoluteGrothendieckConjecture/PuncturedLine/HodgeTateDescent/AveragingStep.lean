import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.SemilinearIsometricAction
import Mathlib.Algebra.Module.BigOperators

namespace AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
noncomputable section

variable {𝕜 X K : Type} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [IsUltrametricDist X]
  [Group K] [TopologicalSpace K] (A : semilinearIsometricAction 𝕜 X K)

theorem norm_finset_sum_le_of_forall_norm_le {ι : Type} (s : Finset ι) (f : ι → X) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

theorem exists_near_vector_displacement_le_half (I : Subgroup K) (hI : I.Normal) (hT : hasTraceOneAveragingElements A I) (P : Submodule 𝕜 X)
    (hPa : ∀ σ, ∀ x ∈ P, A.a σ x ∈ P) (φ : X) (hφ : φ ∈ P) (hφI : ∀ i ∈ I, A.a i φ = φ) (δ : ℝ) (hδ : 0 < δ)
    (hφδ : ∀ σ, ‖A.a σ φ - φ‖ ≤ δ) :
    ∃ φ1 ∈ P, (∀ i ∈ I, A.a i φ1 = φ1) ∧ ‖φ1 - φ‖ ≤ δ ∧ ∀ σ, ‖A.a σ φ1 - φ1‖ ≤ δ / 2 := by
  obtain ⟨N', hF, e, hB, he1, heN, heI, hsum⟩ := hT {σ | ‖A.a σ φ - φ‖ < δ / 2}
    (isOpen_lt ((A.cont φ).sub continuous_const).norm continuous_const)
    (fun i hi => by simp [hφI i hi, hδ])
  have hge : ∀ s : K, ‖A.g s e‖ ≤ 1 := fun s => (A.g_norm s e).trans_le he1
  let r : K → K := fun x => ((x : K ⧸ N').out)
  have hr : ∀ x, (r x)⁻¹ * x ∈ N' := quotient_out_inv_mul_mem N'
  have hrout : ∀ q : K ⧸ N', r q.out = q.out := fun q => by
    simp only [r, QuotientGroup.out_eq']
  have hgr : ∀ x, A.g x e = A.g (r x) e := fun x => by
    conv_lhs => rw [show x = r x * ((r x)⁻¹ * x) by group]
    rw [A.g_mul, heN _ (hr x)]
  have hclose : ∀ x, ‖A.a x φ - A.a (r x) φ‖ ≤ δ / 2 := fun x => by
    have hx : A.a x φ = A.a (r x) (A.a ((r x)⁻¹ * x) φ) := by rw [← A.a_mul, mul_inv_cancel_left]
    rw [hx, ← semilinearIsometricAction_map_sub, A.a_norm]
    exact (hB (hr x)).le
  let φ1 := ∑ q : K ⧸ N', A.g q.out e • A.a q.out φ
  refine ⟨φ1, P.sum_mem fun q _ => P.smul_mem _ (hPa _ _ hφ), ?_, ?_, ?_⟩
  · intro i hi
    simp only [φ1, semilinearIsometricAction_map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hi' : q.out⁻¹ * i * q.out ∈ I := by simpa using hI.conj_mem i hi q.out⁻¹
    have e1 : i * q.out = q.out * (q.out⁻¹ * i * q.out) := by group
    rw [A.a_smul, ← A.g_mul, ← A.a_mul, e1, A.g_mul, A.a_mul, heI _ hi', hφI _ hi']
  · have e1 : φ = ∑ q : K ⧸ N', A.g q.out e • φ := by rw [← Finset.sum_smul, hsum, one_smul]
    have e2 : φ1 - φ = ∑ q : K ⧸ N', A.g q.out e • (A.a q.out φ - φ) := by
      conv_lhs => rw [e1]
      rw [← Finset.sum_sub_distrib]
      simp only [smul_sub]
    rw [e2]
    refine norm_finset_sum_le_of_forall_norm_le _ _ hδ.le fun q _ => ?_
    rw [norm_smul]
    exact (mul_le_mul (hge _) (hφδ _) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  · intro σ
    let h : K → X := fun x => A.g x e • A.a (r x) φ
    have hh : ∀ s n, n ∈ N' → h (s * n) = h s := fun s n hn => by
      have : r (s * n) = r s := by
        simp only [r]
        congr 1
        exact QuotientGroup.eq.mpr (by simpa using hn)
      simp only [h, this, A.g_mul, heN n hn]
    have e3 : φ1 = ∑ q : K ⧸ N', h (σ * q.out) := by
      rw [sum_quotient_out_mul_left₃ N' h hh σ]
      simp only [h, hrout, φ1]
    have e4 : A.a σ φ1 = ∑ q : K ⧸ N', A.g (σ * q.out) e • A.a (σ * q.out) φ := by
      simp only [φ1, semilinearIsometricAction_map_sum, A.a_smul, ← A.g_mul, ← A.a_mul]
    have e5 : A.a σ φ1 - φ1 = ∑ q : K ⧸ N', A.g (σ * q.out) e •
        (A.a (σ * q.out) φ - A.a (r (σ * q.out)) φ) := by
      conv_lhs => rw [e4, e3]
      rw [← Finset.sum_sub_distrib]
      simp only [smul_sub, h]
    rw [e5]
    refine norm_finset_sum_le_of_forall_norm_le _ _ (by positivity) fun q _ => ?_
    rw [norm_smul]
    exact (mul_le_mul (hge _) (hclose _) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])

end
end AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
