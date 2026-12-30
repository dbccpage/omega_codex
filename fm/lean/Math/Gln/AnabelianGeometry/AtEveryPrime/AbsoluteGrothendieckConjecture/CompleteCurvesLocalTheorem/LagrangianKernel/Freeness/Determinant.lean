import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.Determinant
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.Eigensections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.ExponentialSums
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.KernelModuloPrime
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.SpectralNorm


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R) {n m : ℕ} {e : Fin m → Fin R → IteratedPowerSeries D.K}
  {g : Matrix (Fin m) (Fin m) (TT D.K (D.ρ n))}

theorem fr_key_atEveryPrime (hg : ∀ i k, bP D.Bm (e i) (e k) = PowerSeries.X * PowerSeries.C (g i k : PowerSeries D.K))
    (hc : ∀ q, ∃ μ : Fin m → IteratedPowerSeries D.K, (∀ k, μ k ∈ frAAtEveryPrime D.toPBAtEveryPrime n) ∧
      ∀ i, -PowerSeries.X * wg D.cu (e i) q = bP D.Bm (e i) (∑ k, μ k • e k))
    {c t : Fin m → TT D.K (D.ρ n)} {π : TT D.K (D.ρ n)} (ht : ∀ k, ∑ i, c i * g i k = π * t k) (q : Fin (R * R)) :
    ∃ u ∈ frAAtEveryPrime D.toPBAtEveryPrime n, wg D.cu (∑ i, c i • e i) q = PowerSeries.C (π : PowerSeries D.K) * u := by
  obtain ⟨μ, h1, h2⟩ := hc q
  refine ⟨-∑ k, io2 (μ k) * PowerSeries.C (t k : PowerSeries D.K),
    neg_mem (sum_mem fun k _ => mul_mem (planeInvolution_mem_levelRing_atEveryPrime _ (h1 k)) (fr_C_A_atEveryPrime _ _)), ?_⟩
  have h3 : ∀ i, wedgeRightLinearMap D.cu (e i) q = -∑ k, io2 (μ k) * PowerSeries.C (g i k : PowerSeries D.K) := fun i => by
    have := h2 i
    simp only [fr_b_right, hg, mul_left_comm (io2 _), ← Finset.mul_sum] at this
    exact mul_left_cancel₀ PowerSeries.X_ne_zero (by rw [← wedge_eq_wedgeMap]; linear_combination -this)
  have h4 := fun k => congrArg (fun a : TT D.K (D.ρ n) => (PowerSeries.C (a : PowerSeries D.K) : IteratedPowerSeries D.K)) (ht k)
  simp only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, map_sum, map_mul] at h4
  rw [sum_smul_eq_sum_C_smul_atEveryPrime, wedge_eq_wedgeMap, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, h3, mul_neg, Finset.mul_sum, mul_left_comm _ (io2 _), ← h4,
    Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

theorem coefficients_eq_of_bP_eq_of_det_ne_zero_atEveryPrime (hg : ∀ i k, bP D.Bm (e i) (e k) = PowerSeries.X * PowerSeries.C (g i k : PowerSeries D.K))
    (hd : g.det ≠ 0) (ν ν' : Fin m → IteratedPowerSeries D.K)
    (hν : ∀ i, bP D.Bm (e i) (∑ k, ν k • e k) = bP D.Bm (e i) (∑ k, ν' k • e k)) : ν = ν' := by
  let G : Matrix (Fin m) (Fin m) (IteratedPowerSeries D.K) := fun i k => PowerSeries.C (g i k : PowerSeries D.K)
  have hG : G.det ≠ 0 := fun h0 => hd (by
    have h1 := RingHom.map_det ((PowerSeries.C (R := PowerSeries D.K)).comp (TT D.K (D.ρ n)).subtype) g
    exact Subtype.ext ((map_eq_zero_iff _ PowerSeries.C_injective).1 (h1.trans h0)))
  have h2 : G *ᵥ (fun k => io2 (ν k - ν' k)) = 0 := funext fun i => by
    have h3 := hν i
    simp only [fr_b_right, hg] at h3
    refine mul_left_cancel₀ (PowerSeries.X_ne_zero (R := PowerSeries D.K)) ?_
    rw [Pi.zero_apply, mul_zero, ← sub_eq_zero.2 h3, ← Finset.sum_sub_distrib, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [G, map_sub]; ring
  funext k
  have h6 := congrArg io2 (congrFun (Matrix.eq_zero_of_mulVec_eq_zero hG h2) k)
  rwa [planeInvolution_planeInvolution, Pi.zero_apply, map_zero, sub_eq_zero] at h6

theorem dvd_coeff_of_wedge_sum_dvd_atEveryPrime (h1 : ∀ i, e i ∈ levelEigensectionsModuloAtEveryPrime D n D.x)
    (hg : ∀ i k, bP D.Bm (e i) (e k) = PowerSeries.X * PowerSeries.C (g i k : PowerSeries D.K)) (hd : g.det ≠ 0)
    (hp : ∀ η ∈ D.Z, ∃ μ : Fin m → IteratedPowerSeries D.K, (∀ k, μ k ∈ frAAtEveryPrime D.toPBAtEveryPrime n) ∧
      ∀ i, bP D.Bm (e i) ((PowerSeries.X : IteratedPowerSeries D.K) • η) = bP D.Bm (e i) (∑ k, μ k • e k))
    {π : TT D.K (D.ρ n)} (hπ : Prime π) {a : Fin m → TT D.K (D.ρ n)}
    (ha : ∀ q, ∃ u ∈ frAAtEveryPrime D.toPBAtEveryPrime n, wg D.cu (∑ i, a i • e i) q = PowerSeries.C (π : PowerSeries D.K) * u)
    (k0 : Fin m) : π ∣ a k0 := by
  by_contra hn
  have := fr_TT_pid_atEveryPrime D.toPBAtEveryPrime n
  obtain ⟨α, β, hαβ⟩ := (hπ.irreducible.coprime_iff_not_dvd).2 hn
  have hαβ' := congrArg (fun a : TT D.K (D.ρ n) => (PowerSeries.C (a : PowerSeries D.K) : IteratedPowerSeries D.K)) hαβ
  simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one, map_add, map_mul, map_one] at hαβ'
  have h0 : (PowerSeries.C (π : PowerSeries D.K) : IteratedPowerSeries D.K) ≠ 0 :=
    (map_ne_zero_iff _ PowerSeries.C_injective).2 fun e => hπ.ne_zero (Subtype.ext e)
  obtain ⟨r1, hr1⟩ := D.δ_ne
  obtain ⟨kk, hk⟩ := exists_prime_pow_smul_mem_levelSublattice_atEveryPrime D.toPBAtEveryPrime n (D.δ r1)
  have hq := bracket_sub_one_tate_and_coeff_one_unit_atEveryPrime D.toPBAtEveryPrime hk
    (smul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) hr1)
  have hσ := geom_sum_mul (D.br (D.δ r1)) (p ^ kk)
  rw [D.groupLike_pow_eq_groupLike_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow] at hσ
  have hσA : ∑ i ∈ Finset.range (p ^ kk), D.br (D.δ r1) ^ i ∈ frAAtEveryPrime D.toPBAtEveryPrime n :=
    sum_mem fun i _ => pow_mem ((fr_mem_atEveryPrime _ _ _).2 (D.bracket_mem_levelRing n ⊤ _)) _
  choose μ hμ1 hμ2 using fun l => hp _ (D.Z_kos r1 l)
  choose u hu1 hu2 using ha
  have hw : ∑ i, a i • e i ∈ levelEigensectionsModuloAtEveryPrime D n D.x := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h1 i)
  refine not_forall_prime_dvd_cuspVector_atEveryPrime D hπ fun r => ?_
  let v : Fin R → IteratedPowerSeries D.K := fun l => u (finProdFinEquiv (l, r))
  have hv : (PowerSeries.C (π : PowerSeries D.K) : IteratedPowerSeries D.K) • v =
      D.cu r • (∑ i, a i • e i) + (-(∑ i, a i • e i) r) • D.cu := by
    funext l
    have := hu2 (finProdFinEquiv (l, r))
    rw [wedge_finProdFinEquiv] at this
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -this
  have hdv : dP D.β D.γ D.δ v = 0 := by
    have := congrArg (dP D.β D.γ D.δ) hv
    rw [fr_d_add, fr_d_smul, fr_d_smul, fr_d_smul, D.classVectorDerivEqZero, show dP _ _ _ _ = 0 from hw.2.2] at this
    exact (mul_eq_zero.1 (by simpa using this)).resolve_left h0
  have e1 := smul_eq_sum_koszul_of_sum_mul_eq_zero r1 (fun l => D.br (D.δ l) - 1) v hdv
  have e2 := coefficients_eq_of_bP_eq_of_det_ne_zero_atEveryPrime D hg hd (fun k => PowerSeries.C (π : PowerSeries D.K) * ∑ l, v l * μ l k)
    (fun k => PowerSeries.X * (D.br (D.δ r1) - 1) * (D.cu r * PowerSeries.C (a k : PowerSeries D.K))) fun i => by
      have e3 : ∑ k, (∑ l, v l * μ l k) • e k = ∑ l, v l • ∑ k, μ l k • e k := by
        simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
        rw [Finset.sum_comm]
      have e4 : bP D.Bm (e i) (∑ l, v l • ∑ k, μ l k • e k) =
          bP D.Bm (e i) ((PowerSeries.X * (D.br (D.δ r1) - 1)) • v) := by
        rw [mul_smul, e1, Finset.smul_sum]
        simp only [smul_comm (PowerSeries.X : IteratedPowerSeries D.K) (v _), fr_b_right, hμ2]
      simp only [mul_smul, ← Finset.smul_sum]
      rw [e3, fr_b_smul, e4, ← fr_b_smul, smul_comm, hv, ← sum_smul_eq_sum_C_smul_atEveryPrime, mul_smul]
      simp only [fr_b_smul, fr_b_add, (D.D0 _ _ (h1 i).2.2 (h1 i).2.2).2, mul_zero, add_zero]
  have e5 := congrFun e2 k0
  have hm : ∑ l, v l * μ l k0 ∈ frAAtEveryPrime D.toPBAtEveryPrime n := sum_mem fun l _ => mul_mem (hu1 _) (hμ1 l k0)
  have hca := mul_mem (cu_mem_frA_atEveryPrime D n r) (fr_C_A_atEveryPrime D.toPBAtEveryPrime (a k0))
  have hX := T2_X (K := D.K) (D.r_pos n) (D.ρ_pos n)
  obtain ⟨f1, hf1, e6⟩ := fr_div_A_atEveryPrime D.toPBAtEveryPrime hπ hq.1 hq.2 (mul_mem (fr_X_A_atEveryPrime _ n) hca) (mul_mem hσA hm)
    (by rw [← hσ]; linear_combination -(∑ i ∈ Finset.range (p ^ kk), D.br (D.δ r1) ^ i) * e5)
  obtain ⟨f2, hf2, e7⟩ := fr_div_A_atEveryPrime D.toPBAtEveryPrime hπ hX.1 ⟨1, one_mem _, by simp⟩ hca hf1 e6
  exact ⟨_, add_mem (mul_mem (fr_C_A_atEveryPrime _ α) (cu_mem_frA_atEveryPrime D n r)) (mul_mem (fr_C_A_atEveryPrime _ β) hf2),
    by linear_combination PowerSeries.C (β : PowerSeries D.K) * e7 - D.cu r * hαβ'⟩

theorem isUnit_gram_det_atEveryPrime (h1 : ∀ i, e i ∈ levelEigensectionsModuloAtEveryPrime D n D.x)
    (h3 : ∀ f : Fin m → TT D.K (D.ρ n), wedgeRightLinearMap D.cu (∑ i, f i • e i) = 0 → f = 0)
    (hg : ∀ i k, bP D.Bm (e i) (e k) = PowerSeries.X * PowerSeries.C (g i k : PowerSeries D.K))
    (hp : ∀ η ∈ D.Z, ∃ μ : Fin m → IteratedPowerSeries D.K, (∀ k, μ k ∈ frAAtEveryPrime D.toPBAtEveryPrime n) ∧
      ∀ i, bP D.Bm (e i) ((PowerSeries.X : IteratedPowerSeries D.K) • η) = bP D.Bm (e i) (∑ k, μ k • e k)) : IsUnit g.det := by
  have hc : ∀ q, ∃ μ : Fin m → IteratedPowerSeries D.K, (∀ k, μ k ∈ frAAtEveryPrime D.toPBAtEveryPrime n) ∧
      ∀ i, -PowerSeries.X * wg D.cu (e i) q = bP D.Bm (e i) (∑ k, μ k • e k) := fun q => by
    obtain ⟨η, hη, h4⟩ := D.D2 q
    obtain ⟨μ, h5, h6⟩ := hp η hη
    exact ⟨μ, h5, fun i => by rw [← h6, fr_b_smul, io2_X_eq_neg₂_atEveryPrime, h4 _ (h1 i).2.2]⟩
  have hd0 : g.det ≠ 0 := fun h0 => by
    obtain ⟨c, hc0, h4⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hc0 (h3 c (funext fun q => ?_))
    obtain ⟨u, -, hu⟩ := fr_key_atEveryPrime D hg hc (c := c) (t := 0) (π := 0)
      (fun k => by rw [zero_mul]; exact congrFun h4 k) q
    rw [← wedge_eq_wedgeMap, hu]; simp
  by_contra hd
  obtain ⟨π, hπ, hd⟩ := fr_prime_of_nonunit_atEveryPrime D.toPBAtEveryPrime hd
  obtain ⟨c, ⟨i0, hi0⟩, h4⟩ := fr_ker_mod hπ g hd
  choose t ht using h4
  exact hi0 (dvd_coeff_of_wedge_sum_dvd_atEveryPrime D h1 hg hd0 hp hπ (fr_key_atEveryPrime D hg hc ht) i0)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
