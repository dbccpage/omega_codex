import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Nondegeneracy
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.DualCycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.GramFormDualVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.GramEntries

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PDcAtEveryPrime p h R)

theorem coords_eq_of_bP_eq_atEveryPrime {n : ℕ} {e : Fin D.m → Fin R → IteratedPowerSeries D.K} {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))}
    (h5 : ∀ i, (fun r => restrictYZero (e i r)) ∈ D.Kx) (h4 : LinearIndependent D.K (fun i => fun r => restrictYZero (e i r)))
    (hg : ∀ i k, bP D.Bm (e i) (e k) = PowerSeries.X * PowerSeries.C (g i k : PowerSeries D.K))
    (ν ν' : Fin D.m → IteratedPowerSeries D.K) (hν : ∀ i, bP D.Bm (e i) (∑ k, ν k • e k) = bP D.Bm (e i) (∑ k, ν' k • e k)) :
    ν = ν' := by
  have := finiteDimensional_Kx_atEveryPrime D
  let g0 : Matrix (Fin D.m) (Fin D.m) D.K := fun i k => PowerSeries.constantCoeff (g i k : PowerSeries D.K)
  have hsp : Submodule.span D.K (Set.range fun i => fun r => restrictYZero (e i r)) = D.Kx :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h5 i))
      (by rw [finrank_span_eq_card h4, Fintype.card_fin]; rfl)
  have hb : ∀ i k, gramSeriesBilinearAtEveryPrime D (fun r => restrictYZero (e i r)) (fun r => restrictYZero (e k r)) =
      g0 i k • (PowerSeries.X : PowerSeries D.K) := fun i k => by
    change b0 D.Bm _ _ = _
    rw [← res0_bP_eq_b0_atEveryPrime, hg i k, map_mul]
    simp only [restrictYZero, PowerSeries.map_X, PowerSeries.map_C]
    rw [PowerSeries.smul_eq_C_mul, mul_comm]
  have hd : g0.det ≠ 0 := fun h0 => by
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    have hw := D.pairing_nondegenerate (∑ i, c i • fun r => restrictYZero (e i r))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h5 i)) fun w' hw' => by
        change gramSeriesBilinearAtEveryPrime D _ w' = 0
        replace hw' : w' ∈ Submodule.span D.K (Set.range fun i => fun r => restrictYZero (e i r)) := hsp ▸ hw'
        obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hw'
        rw [map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        have h1 : ∑ i, c i * g0 i k = 0 := congrFun hc k
        simp only [map_smul, map_sum, LinearMap.sum_apply, LinearMap.smul_apply, hb, smul_smul]
        rw [← Finset.sum_smul, h1, zero_smul, smul_zero]
    exact hc0 (funext (Fintype.linearIndependent_iff.1 h4 c hw))
  let G : Matrix (Fin D.m) (Fin D.m) (IteratedPowerSeries D.K) := fun i k => PowerSeries.C (g i k : PowerSeries D.K)
  have hG : G.det ≠ 0 := fun h0 => hd (by
    have h1 := congrArg ((PowerSeries.constantCoeff (R := D.K)).comp
      (PowerSeries.constantCoeff (R := PowerSeries D.K))) h0
    rw [RingHom.map_det, map_zero] at h1
    rw [← h1]
    congr 1)
  have h2 : G *ᵥ (fun k => io2 (ν k - ν' k)) = 0 := funext fun i => by
    have h3 := hν i
    simp only [fr_b_right, hg] at h3
    refine mul_left_cancel₀ (PowerSeries.X_ne_zero (R := PowerSeries D.K)) ?_
    rw [Pi.zero_apply, mul_zero, ← sub_eq_zero.2 h3, ← Finset.sum_sub_distrib, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [G, map_sub]; ring
  funext k
  have h6 := congrArg io2 (congrFun (Matrix.eq_zero_of_mulVec_eq_zero hG h2) k)
  rwa [planeInvolution_planeInvolution, Pi.zero_apply, map_zero, sub_eq_zero] at h6

theorem exists_coords_representing_by_bP_atEveryPrime {n : ℕ} {e : Fin D.m → Fin R → IteratedPowerSeries D.K} {M : Fin R → Fin R → IteratedPowerSeries D.K} {E : ℝ} (hE : 0 ≤ E)
    (he : ∀ i, (∀ r, D.A n ⊤ (e i r)) ∧ D.d (e i) = 0)
    (hnd : ∀ ν ν' : Fin D.m → IteratedPowerSeries D.K,
      (∀ i, bP D.Bm (e i) (∑ k, ν k • e k) = bP D.Bm (e i) (∑ k, ν' k • e k)) → ν = ν')
    (hM : ∀ k r, D.A n ⊤ (M k r) ∧ D.sp n (M k r) ≤ E) (hcu : ∀ i, bP D.Bm (e i) D.cu = 0)
    (hp : ∀ η : Fin R → IteratedPowerSeries D.K, (∀ r, D.A n ⊤ (η r)) → D.d η = 0 → ∃ μ : Fin D.m → IteratedPowerSeries D.K, (∀ k, D.A n ⊤ (μ k)) ∧
      (∀ i, bP D.Bm (e i) ((PowerSeries.X : IteratedPowerSeries D.K) • η) = bP D.Bm (e i) (∑ k, μ k • e k)) ∧
      ∀ r, (∑ k, μ k • e k) r = ∑ k, η k * M k r) (kk : ℕ) (r0 : Fin R) :
    ∃ μ : Fin D.m → IteratedPowerSeries D.K, (∀ k, D.A n ⊤ (μ k)) ∧
      (∀ i, -PowerSeries.X * (PowerSeries.X * (D.br ((p : ℤ_[p]) ^ kk • D.ca) - 1) * e i r0) =
        bP D.Bm (e i) (∑ k, μ k • e k)) ∧ ∀ r, D.sp n ((∑ k, μ k • e k) r) ≤ E * E := by
  classical
  have hMe : ∀ l r, ∑ k, e l k * M k r = PowerSeries.X * e l r := fun l r => by
    obtain ⟨μ, -, h2, h3⟩ := hp (e l) (he l).1 (he l).2
    have h4 : ∑ k, (Pi.single l PowerSeries.X : Fin D.m → IteratedPowerSeries D.K) k • e k = (PowerSeries.X : IteratedPowerSeries D.K) • e l := by
      rw [Finset.sum_eq_single l (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_smul]) (by simp),
        Pi.single_eq_same]
    rw [← h3, hnd μ (Pi.single l PowerSeries.X) fun i => by rw [h4, h2], h4]
    rfl
  have hMc : ∀ r, ∑ k, D.cu k * M k r = 0 := fun r => by
    obtain ⟨μ, -, h2, h3⟩ := hp D.cu (fun r => D.levelRing_mono_subfield n le_top (D.cuspVectorBounded n r).1) D.cuspVectorClosed
    rw [← h3, hnd μ 0 fun i => by rw [← h2, fr_b_smul, hcu, fr_b_right]; simp]
    simp
  obtain ⟨η, η1, η2, η3⟩ := (exists_dual_cycles_atEveryPrime D).2.2 kk
  choose μ μ1 μ2 μ3 using fun k => hp (η k) (fun r => (η1 n k r).1) (η2 k)
  have m := fr_mem_atEveryPrime D.toPBAtEveryPrime n
  have hi := fun k => D.A_io2 (hM k r0).1
  have e1 : ∑ l, (∑ k, io2 (M k r0) * μ k l) • e l = ∑ k, io2 (M k r0) • ∑ l, μ k l • e l := by
    simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
    rw [Finset.sum_comm]
  refine ⟨fun l => ∑ k, io2 (M k r0) * μ k l,
    fun l => (m _).1 (sum_mem fun k _ => mul_mem ((m _).2 (hi k).1) ((m _).2 (μ1 k l))), fun i => ?_, fun r => ?_⟩
  · obtain ⟨t, ht⟩ := η3 (e i) (he i).2
    have e3 : io2 (PowerSeries.X : IteratedPowerSeries D.K) = -PowerSeries.X := by simp [io2]
    rw [e1, fr_b_right]
    simp only [planeInvolution_planeInvolution, fun k => (μ2 k i).symm, fr_b_smul, e3, ht]
    have h1 := hMe i r0
    have h2 := hMc r0
    rw [mul_comm PowerSeries.X (_ - 1), mul_assoc (_ - 1), ← h1, ← sub_zero (_ * ∑ k, _), ← mul_zero t, ← h2]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · have hs : ∀ k, D.A n ⊤ (∑ j, η k j * M j r) := fun k =>
      (m _).1 (sum_mem fun j _ => mul_mem ((m _).2 (η1 n k j).1) ((m _).2 (hM j r).1))
    rw [e1, Finset.sum_apply]
    simp only [Pi.smul_apply, μ3, smul_eq_mul]
    refine spectralNorm_sum_le_atEveryPrime D.toPBAtEveryPrime _ (mul_nonneg hE hE) (fun k => mul_mem ((m _).2 (hi k).1) ((m _).2 (hs k))) fun k => ?_
    refine (D.levelSpectralNorm_mul_le (hi k).1 (hs k)).trans (mul_le_mul ((hi k).2.2 ▸ (hM k r0).2) ?_ (D.componentNorm_nonneg_and_spectralNorm_nonneg n _).2 hE)
    refine spectralNorm_sum_le_atEveryPrime D.toPBAtEveryPrime _ hE (fun j => mul_mem ((m _).2 (η1 n k j).1) ((m _).2 (hM j r).1)) fun j => ?_
    refine (D.levelSpectralNorm_mul_le (η1 n k j).1 (hM j r).1).trans ?_
    exact (mul_le_of_le_one_left (D.componentNorm_nonneg_and_spectralNorm_nonneg n _).2 ((D.levelSpectralNorm_le_levelNorm (η1 n k j).1).trans (η1 n k j).2)).trans (hM j r).2

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
