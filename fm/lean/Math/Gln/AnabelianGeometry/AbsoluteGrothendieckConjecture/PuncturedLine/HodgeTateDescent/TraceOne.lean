import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.SemilinearIsometricAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.RootOfUnityStabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.Continuity

namespace AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [Fact p.Prime]

theorem padicGalois_smul_div (g : padicAbsGaloisGroup p) (a b : ℂ_[p]) : g • (a / b) = g • a / g • b := by
  simp only [padicAbsGalois_smul_def]; exact map_div₀ (galoisExtendCompletion g) a b

theorem norm_sum_quotient_out_smul_le {K : Type} [Group K] (j : K →* padicAbsGaloisGroup p) (N' : Subgroup K) [Fintype (K ⧸ N')]
    (x : ℂ_[p]) : ‖∑ q : K ⧸ N', j q.out • x‖ ≤ ‖x‖ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun q _ => (norm_padicAbsGalois_smul _ _).le

theorem padicComplex_geom_sum_eq_zero_of_pow_eq_one (w : ℂ_[p]) (M : ℕ) (hw : w ^ M = 1) (h1 : w ≠ 1) : ∑ k ∈ Finset.range M, w ^ k = 0 := by
  rw [geom_sum_eq h1, hw, sub_self, zero_div]

theorem padicComplex_norm_natCast_of_not_dvd₂ (M : ℕ) (hpM : ¬ p ∣ M) : ‖(M : ℂ_[p])‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), padicComplex_norm_algebraMap]
  exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hpM)

theorem hasTraceOneAveragingElements_comap_inertia {X K : Type} [NormedAddCommGroup X] [NormedSpace ℂ_[p] X] [Group K] [TopologicalSpace K]
    [CompactSpace K] [IsTopologicalGroup K] (j : K →* padicAbsGaloisGroup p) (hj : Continuous j) (A : semilinearIsometricAction ℂ_[p] X K)
    (hA : ∀ σ c, A.g σ c = j σ • c) : hasTraceOneAveragingElements A ((padicInertiaSubgroup p).comap j) := by
  classical
  intro B hB hIB
  obtain ⟨M, ξ, hM0, hpM, hξ, hsub⟩ := exists_primeToP_primitiveRoot_stabilizer_subset j hj B hB hIB
  let N' : Subgroup K := (MulAction.stabilizer (padicAbsGaloisGroup p) ξ).comap j
  have hN'o : IsOpen (N' : Set K) := (isOpen_stabilizer_padicAlgCl ξ).preimage hj
  haveI : Finite (K ⧸ N') := Subgroup.quotient_finite_of_isOpen N' hN'o
  letI hF : Fintype (K ⧸ N') := Fintype.ofFinite _
  let z : ℂ_[p] := algebraMap (PadicAlgCl p) ℂ_[p] ξ
  have hzN : ∀ σ : K, j σ • z = z ↔ σ ∈ N' := by
    intro σ
    rw [show j σ • z = algebraMap (PadicAlgCl p) ℂ_[p] (j σ ξ) from padicAbsGalois_smul_coe _ _]
    exact ⟨fun h => (algebraMap (PadicAlgCl p) ℂ_[p]).injective h, fun h => by
      rw [show j σ ξ = ξ from h]⟩
  have hzM : z ^ M = 1 := by simp [z, ← map_pow, hξ.pow_eq_one]
  have hz1 : ‖z‖ = 1 := by
    have h := congrArg norm hzM
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hM0.ne').mp h
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz1
  have hsp : ∀ (g : padicAbsGaloisGroup p) (k : ℕ), g • z ^ k = (g • z) ^ k := fun g k => smul_pow' g z k
  let tr : ℂ_[p] → ℂ_[p] := fun x => ∑ q : K ⧸ N', j q.out • x
  have hmain : ∑ k ∈ Finset.range M, (z ^ k)⁻¹ * tr (z ^ k) = M := by
    have e1 : ∀ k, (z ^ k)⁻¹ * tr (z ^ k) = ∑ q : K ⧸ N', (j q.out • z / z) ^ k := fun k => by
      simp only [tr, Finset.mul_sum, hsp, div_eq_inv_mul, mul_pow, inv_pow]
    simp_rw [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ q : K ⧸ N', ∑ k ∈ Finset.range M, (j q.out • z / z) ^ k =
        if ((1 : K) : K ⧸ N') = q then (M : ℂ_[p]) else 0 := by
      intro q
      by_cases hq : q.out ∈ N'
      · have hq1 : ((1 : K) : K ⧸ N') = q := by
          rw [← QuotientGroup.out_eq' q]; exact QuotientGroup.eq.mpr (by simpa using hq)
        rw [if_pos hq1, (hzN _).mpr hq, div_self hz0]; simp
      · have hq1 : ((1 : K) : K ⧸ N') ≠ q := fun h => hq (by
          have := QuotientGroup.eq.mp (h.trans (QuotientGroup.out_eq' q).symm); simpa using this)
        rw [if_neg hq1]
        refine padicComplex_geom_sum_eq_zero_of_pow_eq_one _ M ?_ ?_
        · rw [div_pow, ← hsp, hzM, padicAbsGalois_smul_def, map_one]; simp
        · intro h; exact hq ((hzN _).mp ((div_eq_one_iff_eq hz0).mp h))
    simp_rw [e2]
    rw [Finset.sum_ite_eq]; simp
  obtain ⟨k, -, hk⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.mpr hM0.ne') fun k => (z ^ k)⁻¹ * tr (z ^ k)
  rw [hmain, padicComplex_norm_natCast_of_not_dvd₂ M hpM, norm_mul, norm_inv, norm_pow, hz1, one_pow, inv_one, one_mul] at hk
  set τ := tr (z ^ k) with hτdef
  have hτ1 : ‖τ‖ = 1 := le_antisymm ((norm_sum_quotient_out_smul_le j N' _).trans (by rw [norm_pow, hz1, one_pow])) hk
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ1
  have hfix : ∀ n ∈ N', j n • z ^ k = z ^ k := fun n hn => by rw [hsp, (hzN n).mpr hn]
  have hτinv : ∀ σ : K, j σ • τ = τ := fun σ => by
    show j σ • (∑ q : K ⧸ N', j q.out • z ^ k) = ∑ q : K ⧸ N', j q.out • z ^ k
    have hs : ∀ s : K, j σ • (j s • z ^ k) = j (σ * s) • z ^ k := fun s => by rw [map_mul]; exact (mul_smul (j σ) (j s) _).symm
    rw [show j σ • (∑ q : K ⧸ N', j q.out • z ^ k) = ∑ q : K ⧸ N', j σ • (j q.out • z ^ k) from by
      simp only [padicAbsGalois_smul_def]; exact map_sum (galoisExtendCompletion (j σ)) _ _]
    simp_rw [hs]
    exact sum_quotient_out_mul_left₃ N' (fun s => j s • z ^ k) (fun s n hn => by
      rw [map_mul]; exact (mul_smul _ _ _).trans (congrArg _ (hfix n hn))) σ
  refine ⟨N', hF, z ^ k / τ, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ; exact hsub σ hσ
  · rw [norm_div, norm_pow, hz1, hτ1]; simp
  · intro n hn; rw [hA, padicGalois_smul_div, hfix n hn, hτinv]
  · intro i hi
    have hξU : ξ ∈ padicPrimeToPRootsOfUnity p := ⟨M, hM0, hpM, hξ.pow_eq_one⟩
    have hiN : i ∈ N' := padicInertiaSubgroup_fix_K0 ⟨j i, hi⟩ ξ (IntermediateField.subset_adjoin _ _ hξU)
    rw [hA, padicGalois_smul_div, hfix i hiN, hτinv]
  · simp_rw [hA, padicGalois_smul_div, hτinv, ← Finset.sum_div]
    exact div_self hτ0

end
end AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
