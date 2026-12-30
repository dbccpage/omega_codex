import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Determinant
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.DualCycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Eigensections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.KernelModuloPrime


namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PDcAtEveryPrime p h R)

theorem isUnit_det_gram_atEveryPrime {n m : ℕ} {e : Fin m → Fin R → IteratedPowerSeries D.K} {g : Matrix (Fin m) (Fin m) (TT D.K (D.ρ n))}
    (h1 : ∀ i, e i ∈ eigensectionSubmoduleAtEveryPrime D n D.x True)
    (h2 : ∀ w ∈ eigensectionSubmoduleAtEveryPrime D n D.x True, ∃ f : Fin m → TT D.K (D.ρ n), w = ∑ i, f i • e i)
    (h3 : ∀ f : Fin m → TT D.K (D.ρ n), ∑ i, f i • e i = 0 → f = 0)
    (hg : ∀ i k, bP D.Bm (e i) (e k) = PowerSeries.X * PowerSeries.C (g i k : PowerSeries D.K))
    (hp : ∀ (kk : ℕ) (r0 : Fin R), ∃ μ : Fin m → IteratedPowerSeries D.K, (∀ k, D.A n ⊤ (μ k)) ∧
      ∀ i, -PowerSeries.X * (PowerSeries.X * (D.br ((p : ℤ_[p]) ^ kk • D.ca) - 1) * e i r0) =
        bP D.Bm (e i) (∑ k, μ k • e k)) : IsUnit g.det := by
  by_contra hd
  obtain ⟨π, hπ, hd⟩ := fr_prime_of_nonunit_atEveryPrime D.toPBAtEveryPrime hd
  obtain ⟨c, ⟨i0, hi0⟩, hc⟩ := fr_ker_mod hπ g hd
  choose t ht using hc
  have hv : ∑ i, c i • e i ∈ eigensectionSubmoduleAtEveryPrime D n D.x True := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h1 i)
  obtain ⟨kk, hk⟩ := exists_prime_pow_smul_mem_levelSublattice_atEveryPrime D.toPBAtEveryPrime n D.ca
  have hq := bracket_sub_one_tate_and_coeff_one_unit_atEveryPrime D.toPBAtEveryPrime hk
    (smul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) (exists_dual_cycles_atEveryPrime D).1)
  have key : ∀ r, ∃ f' ∈ frAAtEveryPrime D.toPBAtEveryPrime n, (∑ i, c i • e i) r = PowerSeries.C (π : PowerSeries D.K) * f' := by
    intro r
    obtain ⟨μ, hμ1, hμ2⟩ := hp kk r
    have e1 : -PowerSeries.X * (PowerSeries.X * (D.br ((p : ℤ_[p]) ^ kk • D.ca) - 1) * (∑ i, c i • e i) r) =
        bP D.Bm (∑ i, c i • e i) (∑ k, μ k • e k) := by
      simp only [TT_smul_eq_C_smul_atEveryPrime, fr_b_left, fun i => (hμ2 i).symm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∀ k, bP D.Bm (∑ i, c i • e i) (e k) =
        PowerSeries.C (π : PowerSeries D.K) * (PowerSeries.X * PowerSeries.C (t k : PowerSeries D.K)) := by
      intro k
      have := congrArg (fun a : TT D.K (D.ρ n) => (PowerSeries.C (a : PowerSeries D.K) : IteratedPowerSeries D.K)) (ht k)
      simp only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, map_sum, map_mul] at this
      rw [mul_left_comm, ← this, Finset.mul_sum]
      simp only [TT_smul_eq_C_smul_atEveryPrime, fr_b_left, hg, mul_left_comm]
    rw [fr_b_right] at e1
    have hX := T2_X (K := D.K) (D.r_pos n) (D.ρ_pos n)
    obtain ⟨f1, hf1, e4⟩ := fr_div_A_atEveryPrime D.toPBAtEveryPrime hπ hq.1 hq.2
      (f := PowerSeries.X * (PowerSeries.X * (∑ i, c i • e i) r))
      (g := -∑ k, io2 (μ k) * (PowerSeries.X * PowerSeries.C (t k : PowerSeries D.K)))
      (mul_mem (fr_X_A_atEveryPrime _ n) (mul_mem (fr_X_A_atEveryPrime _ n) (hv.1 r)))
      (neg_mem (sum_mem fun k _ => mul_mem (planeInvolution_mem_levelRing_atEveryPrime _ ((fr_mem_atEveryPrime _ _ _).2 (hμ1 k)))
        (mul_mem (fr_X_A_atEveryPrime _ n) (fr_C_A_atEveryPrime _ _)))) (by
        simp only [e2, mul_left_comm (io2 _), ← Finset.mul_sum] at e1
        simp only [mul_left_comm (io2 _), ← Finset.mul_sum]
        linear_combination -e1)
    obtain ⟨f2, hf2, e6⟩ := fr_div_A_atEveryPrime D.toPBAtEveryPrime hπ hX.1 ⟨1, one_mem _, by simp⟩ (mul_mem (fr_X_A_atEveryPrime _ n) (hv.1 r)) hf1 e4
    exact fr_div_A_atEveryPrime D.toPBAtEveryPrime hπ hX.1 ⟨1, one_mem _, by simp⟩ (hv.1 r) hf2 e6
  choose v' hA hv' using key
  have e5 : ∑ i, c i • e i = π • v' := by rw [TT_smul_eq_C_smul_atEveryPrime]; exact funext hv'
  have hE : v' ∈ eigensectionSubmoduleAtEveryPrime D n D.x True :=
    mem_eigensections_of_C_smul_mem_atEveryPrime D (fun e => hπ.ne_zero (Subtype.ext e)) hA (by rw [e5, TT_smul_eq_C_smul_atEveryPrime] at hv; exact hv)
  obtain ⟨f', rfl⟩ := h2 v' hE
  have h4 := h3 (fun i => c i - π * f' i) (by
    simp only [sub_smul, Finset.sum_sub_distrib, e5, Finset.smul_sum, mul_smul, sub_self])
  exact hi0 ⟨f' i0, sub_eq_zero.1 (congrFun h4 i0)⟩

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
