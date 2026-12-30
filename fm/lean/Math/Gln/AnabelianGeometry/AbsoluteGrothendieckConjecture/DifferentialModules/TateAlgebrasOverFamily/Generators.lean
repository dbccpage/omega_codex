import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.ContinuousExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.TateCompleteness

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem isRestricted_one_coe_mvPolynomial (P : MvPolynomial (Fin 1) K) :
    MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (P : MvPowerSeries (Fin 1) K) := by
  unfold MvPowerSeries.IsRestricted
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(P.support.finite_toSet).compl_mem_cofinite] with t ht
  simp [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp ht]

def polynomialToTateAlgebra (P : MvPolynomial (Fin 1) K) : T1 K := ⟨(P : MvPowerSeries (Fin 1) K), isRestricted_one_coe_mvPolynomial P⟩

variable (K) in
def tateAlgebraVariable : T1 K := polynomialToTateAlgebra (MvPolynomial.X 0)

theorem Y_coe : ((tateAlgebraVariable K : T1 K) : MvPowerSeries (Fin 1) K) = MvPowerSeries.X 0 :=
  MvPolynomial.coe_X 0

theorem polynomialToTateAlgebra_mem_subring (R : Subring (T1 K)) (hc : ∀ a, cT K a ∈ R) (hY : tateAlgebraVariable K ∈ R) (P : MvPolynomial (Fin 1) K) :
    polynomialToTateAlgebra P ∈ R := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : polynomialToTateAlgebra (MvPolynomial.C a) = cT K a := Subtype.ext (MvPolynomial.coe_C a)
    rw [this]; exact hc a
  | add p q hp hq =>
    have : polynomialToTateAlgebra (p + q) = polynomialToTateAlgebra p + polynomialToTateAlgebra q := Subtype.ext (MvPolynomial.coe_add p q)
    rw [this]; exact R.add_mem hp hq
  | mul_X p n hp =>
    have hn : n = 0 := Subsingleton.elim _ _
    subst hn
    have : polynomialToTateAlgebra (p * MvPolynomial.X 0) = polynomialToTateAlgebra p * tateAlgebraVariable K := Subtype.ext (MvPolynomial.coe_mul p _)
    rw [this]; exact R.mul_mem hp hY

theorem exists_polynomial_tateGaussNorm_sub_le (t : T1 K) {ε : ℝ} (hε : 0 < ε) : ∃ P : MvPolynomial (Fin 1) K, nT (t - polynomialToTateAlgebra P) ≤ ε := by
  classical
  have h : MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (t : MvPowerSeries (Fin 1) K) := t.2
  have hfin := Filter.eventually_cofinite.mp (h.eventually (gt_mem_nhds hε))
  refine ⟨MvPowerSeries.truncFinset K hfin.toFinset (t : MvPowerSeries (Fin 1) K), ?_⟩
  refine polyradiusGaussNorm_le_of_forall_le hε.le fun I => ?_
  change ‖MvPowerSeries.coeff I ((t : MvPowerSeries (Fin 1) K) -
    ((MvPowerSeries.truncFinset K hfin.toFinset (t : MvPowerSeries (Fin 1) K) : MvPolynomial (Fin 1) K) :
      MvPowerSeries (Fin 1) K))‖ * _ ≤ ε
  rw [map_sub, MvPolynomial.coeff_coe]
  by_cases hI : I ∈ hfin.toFinset
  · rw [MvPowerSeries.coeff_truncFinset_of_mem _ hI, sub_self, norm_zero, zero_mul]
    exact hε.le
  · rw [MvPowerSeries.coeff_truncFinset_eq_zero _ hI, sub_zero]
    rw [Set.Finite.mem_toFinset] at hI
    exact (not_not.1 hI).le

theorem nT_neg (a : T1 K) : nT (-a) = nT a := by
  change polyradiusGaussNorm _ (-(a : MvPowerSeries (Fin 1) K)) = polyradiusGaussNorm _ _
  unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
  simp only [map_neg, norm_neg]

theorem nT_add_le (a b : T1 K) : nT (a + b) ≤ nT a + nT b :=
  (polyradiusGaussNorm_add_le_max (fun _ => one_pos) a.2 b.2).trans
    (max_le (le_add_of_nonneg_right (polyradiusGaussNorm_nonneg _ _)) (le_add_of_nonneg_left (polyradiusGaussNorm_nonneg _ _)))

theorem nT_cT (a : K) : nT (cT K a) = ‖a‖ := polyradiusGaussNorm_C _ a

theorem norm_evalZero_le_tateGaussNorm (t : T1 K) : ‖z0 K t‖ ≤ nT t := by
  have h := norm_coeff_mul_le_polyradiusGaussNorm (rh := fun _ => (1 : ℝ)) (f := (t : MvPowerSeries (Fin 1) K)) t.2 0
  rw [Finsupp.prod_zero_index, mul_one] at h
  exact h

theorem z0_cT (a : K) : z0 K (cT K a) = a := by
  change MvPowerSeries.constantCoeff (MvPowerSeries.C a : MvPowerSeries (Fin 1) K) = a
  simp

theorem z0_Y : z0 K (tateAlgebraVariable K) = 0 := by
  change MvPowerSeries.constantCoeff ((tateAlgebraVariable K : T1 K) : MvPowerSeries (Fin 1) K) = 0
  rw [Y_coe, MvPowerSeries.constantCoeff_X]

theorem exists_common_preimage_of_polynomials [CompleteSpace K] {ι : Type} {Ψ : ι → Type} [∀ α, NormedAddCommGroup (Ψ α)]
    (A B : ∀ α, T1 K →+ Ψ α) (C : ℝ) (hC : 0 < C) (hA : ∀ α t, ‖A α t‖ ≤ nT t)
    (hB : ∀ α t, ‖B α t‖ ≤ C * nT t) (α0 : ι) (hiso : ∀ t, nT t ≤ ‖A α0 t‖)
    (hp : ∀ P : MvPolynomial (Fin 1) K, ∃ s', ∀ α, A α s' = B α (polynomialToTateAlgebra P)) (t : T1 K) :
    ∃ t', ∀ α, A α t' = B α t := by
  have hseq : ∀ n : ℕ, ∃ P : MvPolynomial (Fin 1) K, nT (t - polynomialToTateAlgebra P) ≤ 1 / ((n : ℝ) + 1) :=
    fun n => exists_polynomial_tateGaussNorm_sub_le t (by positivity)
  choose P hP using hseq
  choose s hs using hp
  have hmono : ∀ N p : ℕ, N ≤ p → 1 / ((p : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := fun N p h =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  have hsm : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p, N ≤ p → C * nT (t - polynomialToTateAlgebra (P p)) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hC)
    refine ⟨N, fun p hp => ?_⟩
    have h1 := ((hP p).trans (hmono N p hp)).trans hN.le
    rwa [le_div_iff₀ hC, mul_comm] at h1
  have hCau : ∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ q ≥ N, polyradiusGaussNorm (fun _ => (1 : ℝ))
      ((s (P p) : MvPowerSeries (Fin 1) K) - (s (P q) : MvPowerSeries (Fin 1) K)) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hsm (ε / 2) (half_pos hε)
    refine ⟨N, fun p hp q hq => ?_⟩
    change nT (s (P p) - s (P q)) ≤ ε
    have h1 := hiso (s (P p) - s (P q))
    have h2 : A α0 (s (P p) - s (P q)) = B α0 (t - polynomialToTateAlgebra (P q)) - B α0 (t - polynomialToTateAlgebra (P p)) := by
      rw [map_sub, hs, hs, map_sub, map_sub]; abel
    rw [h2] at h1
    have h3 := norm_sub_le (B α0 (t - polynomialToTateAlgebra (P q))) (B α0 (t - polynomialToTateAlgebra (P p)))
    have := hB α0 (t - polynomialToTateAlgebra (P q)); have := hB α0 (t - polynomialToTateAlgebra (P p))
    have := hN p hp; have := hN q hq
    linarith
  obtain ⟨h, hhR, hconv⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.tateGaussNormComplete_thm K 1 (fun n => (s (P n) : MvPowerSeries (Fin 1) K))
    (fun n => (s (P n)).2) hCau
  let hT : T1 K := ⟨h, hhR⟩
  refine ⟨hT, fun α => ?_⟩
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, hN⟩ := hsm (ε / 2) (half_pos hε)
  obtain ⟨N1, hN1⟩ := hconv (ε / 2) (half_pos hε)
  have h1 : nT (s (P (max N N1)) - hT) ≤ ε / 2 := hN1 (max N N1) (le_max_right _ _)
  have h2 := hN (max N N1) (le_max_left _ _)
  have h3 : A α hT - B α t = -(A α (s (P (max N N1)) - hT)) - B α (t - polynomialToTateAlgebra (P (max N N1))) := by
    rw [map_sub, hs, map_sub]; abel
  rw [dist_eq_norm, h3]
  have h4 := norm_sub_le (-(A α (s (P (max N N1)) - hT))) (B α (t - polynomialToTateAlgebra (P (max N N1))))
  rw [norm_neg] at h4
  have := hA α (s (P (max N N1)) - hT); have := hB α (t - polynomialToTateAlgebra (P (max N N1)))
  linarith

theorem exists_preimage_of_const_of_variable [CompleteSpace K] {R : Type} [NormedRing R] (A B : T1 K →+* R) (hA : ∀ t, ‖A t‖ ≤ nT t)
    (hB : ∀ t, ‖B t‖ ≤ nT t) (hiso : ∀ t, nT t ≤ ‖A t‖) (hc : ∀ a, ∃ s, A s = B (cT K a))
    (hY : ∃ s, A s = B (tateAlgebraVariable K)) (t : T1 K) : ∃ s, A s = B t := by
  obtain ⟨s, hs⟩ := exists_common_preimage_of_polynomials (ι := Unit) (Ψ := fun _ => R) (fun _ => A.toAddMonoidHom) (fun _ => B.toAddMonoidHom)
    1 one_pos (fun _ => hA) (fun _ t => by rw [one_mul]; exact hB t) () hiso (fun P => by
      obtain ⟨s, hs⟩ := polynomialToTateAlgebra_mem_subring (A.range.comap B) hc hY P
      exact ⟨s, fun _ => hs⟩) t
  exact ⟨s, hs ()⟩

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ}

theorem point_norm_derivation_le (y : Point CC μ0 0) (a : y.Ψ) : ‖y.D a‖ ≤ (|μ0| + 1) * ‖a‖ :=
  (y.D_le a).trans (mul_le_mul_of_nonneg_right ((le_abs_self μ0).trans (le_add_of_nonneg_right zero_le_one))
    (norm_nonneg a))

def commonDerivativeSubring {ι : Type} (y : ι → Point CC μ0 0) (φ : ∀ α, T1 K →+* (y α).Ψ) : Subring (T1 K) where
  carrier := {t | ∃ s, ∀ α, φ α s = (y α).D (φ α t)}
  mul_mem' := by
    rintro a b ⟨a', ha⟩ ⟨b', hb⟩
    refine ⟨a * b' + b * a', fun α => ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ha, hb, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  one_mem' := ⟨0, fun α => by rw [map_zero, map_one, Derivation.map_one_eq_zero]⟩
  add_mem' := by
    rintro a b ⟨a', ha⟩ ⟨b', hb⟩
    exact ⟨a' + b', fun α => by rw [map_add, map_add, map_add, ha, hb]⟩
  zero_mem' := ⟨0, fun α => by rw [map_zero, map_zero]⟩
  neg_mem' := by
    rintro a ⟨a', ha⟩
    exact ⟨-a', fun α => by rw [map_neg, map_neg, map_neg, ha]⟩

theorem exists_lift_D_of_generators [CompleteSpace K] {ι : Type} (y : ι → Point CC μ0 0) (φ : ∀ α, T1 K →+* (y α).Ψ)
    (hφ : ∀ α t, ‖φ α t‖ ≤ nT t) (α0 : ι) (hiso : ∀ t, ‖φ α0 t‖ = nT t)
    (hc : ∀ a, ∃ s, ∀ α, φ α s = (y α).D (φ α (cT K a))) (hY : ∃ s, ∀ α, φ α s = (y α).D (φ α (tateAlgebraVariable K)))
    (t : T1 K) : ∃ s, ∀ α, φ α s = (y α).D (φ α t) :=
  exists_common_preimage_of_polynomials (Ψ := fun α => (y α).Ψ) (fun α => (φ α).toAddMonoidHom)
    (fun α => (y α).D.toLinearMap.toAddMonoidHom.comp (φ α).toAddMonoidHom) (|μ0| + 1) (by positivity) hφ
    (fun α t => (point_norm_derivation_le (y α) (φ α t)).trans (mul_le_mul_of_nonneg_left (hφ α t) (by positivity)))
    α0 (fun t => (hiso t).ge) (fun P => polynomialToTateAlgebra_mem_subring (commonDerivativeSubring y φ) hc hY P) t

end
end AbsoluteGrothendieck.DifferentialModuleFamily
