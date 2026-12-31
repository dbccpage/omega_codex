import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.GramDeterminantUnit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.KernelModuloPrime


namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PlaneClassDataAtEveryPrime p h R)

theorem fr_det_atEveryPrime {n m : ℕ} {e : Fin m → Fin R → IteratedPowerSeries D.K} {g : Matrix (Fin m) (Fin m) (TT D.K (D.ρ n))}
    (h1 : ∀ i, e i ∈ frEAtEveryPrime D n D.x True)
    (h2 : ∀ w ∈ frEAtEveryPrime D n D.x True, ∃ f : Fin m → TT D.K (D.ρ n), w = ∑ i, f i • e i)
    (h3 : ∀ f : Fin m → TT D.K (D.ρ n), ∑ i, f i • e i = 0 → f = 0)
    (hg : ∀ i k, bP D.Bm (e i) (e k) = PowerSeries.X * PowerSeries.C (g i k : PowerSeries D.K))
    (hp : ∀ η : Fin R → IteratedPowerSeries D.K, (∀ r, D.A n ⊤ (η r) ∧ D.gn n (η r) ≤ 1) → D.d η = 0 →
      ∃ μ : Fin m → IteratedPowerSeries D.K, (∀ k, D.A n ⊤ (μ k)) ∧
        ∀ i, bP D.Bm (e i) ((PowerSeries.X : IteratedPowerSeries D.K) • η) = bP D.Bm (e i) (∑ k, μ k • e k)) : IsUnit g.det := by
  by_contra hd
  obtain ⟨π, hπ, hd⟩ := fr_prime_of_nonunit_atEveryPrime D.toPBAtEveryPrime hd
  obtain ⟨c, ⟨i0, hi0⟩, hc⟩ := fr_ker_mod hπ g hd
  choose t ht using hc
  have hv : ∑ i, c i • e i ∈ frEAtEveryPrime D n D.x True := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h1 i)
  obtain ⟨nc, xc, hx, hD⟩ := D.D2
  choose kk hk using fun j => exists_prime_pow_smul_mem_levelSublattice_atEveryPrime D.toPBAtEveryPrime n (xc j)
  have hq := fun j => bracket_sub_one_tate_and_coeff_one_unit_atEveryPrime D.toPBAtEveryPrime (hk j)
    (smul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) (hx j))
  have key : ∀ r, ∃ f' ∈ frAAtEveryPrime D.toPBAtEveryPrime n, (∑ i, c i • e i) r = PowerSeries.C (π : PowerSeries D.K) * f' := by
    intro r
    obtain ⟨η, hη1, hη2, hη3⟩ := hD kk r
    obtain ⟨μ, hμ1, hμ2⟩ := hp η (fun r => ⟨D.levelRing_mono_subfield n le_top (hη1 n r).1, (hη1 n r).2⟩) hη2
    have e1 : bP D.Bm (∑ i, c i • e i) ((PowerSeries.X : IteratedPowerSeries D.K) • η) = bP D.Bm (∑ i, c i • e i) (∑ k, μ k • e k) := by
      simp only [fr_smul_atEveryPrime, fr_b_left, hμ2]
    have e2 : ∀ k, bP D.Bm (∑ i, c i • e i) (e k) =
        PowerSeries.C (π : PowerSeries D.K) * (PowerSeries.X * PowerSeries.C (t k : PowerSeries D.K)) := by
      intro k
      have := congrArg (fun a : TT D.K (D.ρ n) => (PowerSeries.C (a : PowerSeries D.K) : IteratedPowerSeries D.K)) (ht k)
      simp only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, map_sum, map_mul] at this
      rw [mul_left_comm, ← this, Finset.mul_sum]
      simp only [fr_smul_atEveryPrime, fr_b_left, hg, mul_left_comm]
    have e3 : io2 (PowerSeries.X : IteratedPowerSeries D.K) = -PowerSeries.X := by simp [io2]
    rw [fr_b_smul, hη3 _ (hv.2.2 trivial), fr_b_right, e3] at e1
    have hX := T2_X (K := D.K) (D.r_pos n) (D.ρ_pos n)
    obtain ⟨f1, hf1, e4⟩ := fr_div_prod_atEveryPrime D.toPBAtEveryPrime hπ Finset.univ (fun j => (hq j).1) (fun j => (hq j).2)
      (g := -∑ k, io2 (μ k) * (PowerSeries.X * PowerSeries.C (t k : PowerSeries D.K)))
      (neg_mem (sum_mem fun k _ => mul_mem (planeInvolution_mem_levelRing_atEveryPrime _ ((fr_mem_atEveryPrime _ _ _).2 (hμ1 k)))
        (mul_mem (fr_X_A_atEveryPrime _ n) (fr_C_A_atEveryPrime _ _)))) _ (mul_mem (fr_X_A_atEveryPrime _ n) (hv.1 r)) (by
        simp only [e2, mul_left_comm (io2 _), ← Finset.mul_sum] at e1
        simp only [mul_left_comm (io2 _), ← Finset.mul_sum]
        linear_combination -e1)
    exact fr_div_A_atEveryPrime D.toPBAtEveryPrime hπ hX.1 ⟨1, one_mem _, by simp⟩ (hv.1 r) hf1 e4
  choose v' hA hv' using key
  have e5 : ∑ i, c i • e i = π • v' := by rw [fr_smul_atEveryPrime]; exact funext hv'
  have hE : v' ∈ frEAtEveryPrime D n D.x True :=
    fr_E_div_atEveryPrime D (fun e => hπ.ne_zero (Subtype.ext e)) hA (by rw [e5, fr_smul_atEveryPrime] at hv; exact hv)
  obtain ⟨f', rfl⟩ := h2 v' hE
  have h4 := h3 (fun i => c i - π * f' i) (by
    simp only [sub_smul, Finset.sum_sub_distrib, e5, Finset.smul_sum, mul_smul, sub_self])
  exact hi0 ⟨f' i0, sub_eq_zero.1 (congrFun h4 i0)⟩

end

end AbsoluteGrothendieck.ConstantClassPlane.Free
