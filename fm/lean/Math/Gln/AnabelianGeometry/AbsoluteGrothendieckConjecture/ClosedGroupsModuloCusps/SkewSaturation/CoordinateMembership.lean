import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.ExponentialSumRing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoordinateIdeal
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.GridBound.LogarithmLimit

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.SkewSaturation
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br DLe)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

def sa_O (S : thickLeafComponentSetting io β r Ξ) : Subring (PS m CC) :=
  characterSumSubring (β := β) (A' := Set.univ) r (Set_nn S) (Set_add S) trivial (fun _ _ _ _ => trivial)

theorem sa_mem (S : thickLeafComponentSetting io β r Ξ) {f : PS m CC} : f ∈ sa_O S ↔ f ∈ CharacterSumFunctions β Set.univ r := Iff.rfl
theorem sa_C (S : thickLeafComponentSetting io β r Ξ) (c : CC) : (C c : PS m CC) ∈ sa_O S := C_mem_characterSumFunctions (Set_add S) (Set.mem_univ _) c
theorem sa_X (S : thickLeafComponentSetting io β r Ξ) (i : Fin (m + 1)) : (X i : PS m CC) ∈ sa_O S :=
  X_mem_characterSumFunctions (Set_nn S) (Set_add S) (Set.mem_univ _) i
theorem br_mem_O (S : thickLeafComponentSetting io β r Ξ) (a : Fin h → ℤ_[p]) : (br β a : PS m CC) ∈ sa_O S := character_mem_characterSumFunctions trivial
theorem mem_O_of_isRestricted (S : thickLeafComponentSetting io β r Ξ) {g : PS m CC} (hg : IsRestricted r g) : g ∈ sa_O S := by
  obtain ⟨K, -, hK⟩ := Le_of_restr hg
  have := character_mul_mem_characterSumFunctions (β := β) (A' := Set.univ) (a := 0) trivial hK
  rwa [character_zero₂ (Set_add S), one_mul] at this

theorem sa_lin_mem (S : thickLeafComponentSetting io β r Ξ) (a : Fin h → ℤ_[p]) : ∃ u ∈ CharacterSumFunctions β Set.univ r,
    ∑ i, MvPowerSeries.C (β i a) * MvPowerSeries.X i = u * ((ex fun i => β i a) - 1) := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have hR : ∀ i, 0 ≤ 2 * r i := fun i => by have := S.pos i; positivity
  obtain ⟨k, hk⟩ := exists_norm_prime_pow_nsmul_le (extendsPadicNorm_of_thickLeaf S) hR (fun (_ : Unit) i => β i a)
    (c := expConvergenceRadius p / 2 * expConvergenceRadius p) (by positivity)
  obtain ⟨v, hv, hvb⟩ := exists_inv_one_sub_gaussLe_one S.pos (by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, coeff_w, GaussPointLeaf.coeff_expSeries]
    simp) (gaussLe_one_sub_expSubOneDivLinear (extendsPadicNorm_of_thickLeaf S) hR (hk ()))
  rw [sub_sub_cancel] at hv
  have e := lin_mul_w ((p ^ k : ℕ) • fun i => β i a)
  rw [GaussPointLeaf.expSeries_nsmul, ← geom_sum_mul] at e
  have hp : ((p ^ k : ℕ) : CC) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos (Fact.out : p.Prime).pos k).ne'
  refine ⟨MvPowerSeries.C ((p ^ k : ℕ) : CC)⁻¹ * (v * ∑ j ∈ Finset.range (p ^ k), (ex fun i => β i a) ^ j),
    (sa_O S).mul_mem (sa_C S _) ((sa_O S).mul_mem (mem_O_of_isRestricted S hvb.1) ((sa_O S).sum_mem
      fun j _ => (sa_O S).pow_mem (br_mem_O S a) j)), ?_⟩
  rw [mul_assoc, mul_assoc, ← e, mul_left_comm v, mul_comm v, hv, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← map_mul, Pi.smul_apply, nsmul_eq_mul, inv_mul_cancel_left₀ hp]

theorem sa_X_mem_span (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hr : ∀ i, 0 < r i)
    (hli : LinearIndependent CC β) {R : ℕ} (δ : Fin R → Fin h → ℤ_[p])
    (hδ : ∀ a : Fin h → ℤ_[p], ∃ c : Fin R → ℤ_[p], a = ∑ k, c k • δ k) (j : Fin (m + 1)) :
    ∃ u : Fin R → PS m CC, (∀ k, u k ∈ CharacterSumFunctions β Set.univ r) ∧
      MvPowerSeries.X j = ∑ k, u k * ((ex fun i => β i (δ k)) - 1) := by
  classical
  obtain ⟨Ξ, S⟩ := Set_exists hio lin hr
  let Φ : (Fin (m + 1) → CC) →ₗ[CC] Fin R → CC := Matrix.vecMulLinear (Matrix.of fun i k => β i (δ k))
  have hΦ : LinearMap.ker Φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun c hc => funext (Fintype.linearIndependent_iff.mp hli c (funext fun a => ?_))
    obtain ⟨t, rfl⟩ := hδ a
    have h1 : ∀ i, β i (∑ k, t k • δ k) = ∑ k, io (GaussFieldAbelConverse.zc p (t k)) * β i (δ k) := fun i => by
      rw [lin i]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by rw [lin i (δ k), Finset.mul_sum]; simp only [mul_assoc]
    have h2 : ∀ k, ∑ i, c i * β i (δ k) = 0 := fun k => congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h1, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => by
      simp only [mul_left_comm (c _)]; rw [← Finset.mul_sum, h2, mul_zero]
  obtain ⟨Ψ, hΨ⟩ := Φ.exists_leftInverse_of_injective hΦ
  have hc : ∀ i, ∑ k, β i (δ k) * Ψ (fun l => if k = l then 1 else 0) j = if j = i then 1 else 0 := fun i => by
    have := congrFun (LinearMap.congr_fun hΨ (Pi.single i 1)) j
    rw [LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ] at this
    simpa [Φ, Pi.single_apply] using this
  choose v hv hve using fun k => sa_lin_mem S (δ k)
  refine ⟨fun k => MvPowerSeries.C (Ψ (fun l => if k = l then 1 else 0) j) * v k,
    fun k => (sa_O S).mul_mem (sa_C S _) (hv k), ?_⟩
  simp only [mul_assoc, ← hve, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, mul_comm (Ψ _ j), hc]
  simp [apply_ite]

theorem isRestricted_of_X_mul (hr : ∀ i, 0 < r i) (j : Fin (m + 1)) {g : PS m CC} (hg : IsRestricted r (X j * g)) :
    IsRestricted r g := by
  obtain ⟨K, -, hK⟩ := Le_of_restr hg
  exact (Le_of_X_mul hr j (K := K / r j) (by rwa [div_mul_cancel₀ _ (hr j).ne'])).1

theorem sa_coeff1 (j : Fin (m + 1)) (f g : PS m CC) : coeff (Finsupp.single j 1) (f * g) =
    constantCoeff f * coeff (Finsupp.single j 1) g + coeff (Finsupp.single j 1) f * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp

theorem sa_coeff1_ex (j : Fin (m + 1)) (y : Fin (m + 1) → CC) : coeff (Finsupp.single j 1) (ex y : PS m CC) = y j := by
  rw [coeff_expSeries, Finset.prod_eq_single j]
  · simp
  · intro b _ hb; simp [hb.symm]
  · simp

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.SkewSaturation
