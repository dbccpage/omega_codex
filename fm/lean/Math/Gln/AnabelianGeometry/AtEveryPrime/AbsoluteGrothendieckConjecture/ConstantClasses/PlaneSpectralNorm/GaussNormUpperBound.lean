import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.GaussNormUpperBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.DenseSubringBounds
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.CoefficientPolynomials
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.Basic

namespace AbsoluteGrothendieck.ConstantClassPlane.Norm
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane.Rho

noncomputable section

section PBs
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : AbsoluteGrothendieck.ConstantClassPlane.PBAtEveryPrime p h)

theorem convergent_planeY_pow_and_levelGaussNorm_atEveryPrime (n i : ℕ) : T2 (D.r n) (D.ρ n) (planeY D.K ^ i) ∧ D.ga n (planeY D.K ^ i) = D.ρ n ^ i := by
  have hco : ∀ a b : ℕ, co (planeY D.K ^ i) a b = if (a, b) = (0, i) then 1 else 0 := by
    intro a b
    rw [planeY, ← map_pow, co, PowerSeries.coeff_C]
    by_cases ha : a = 0
    · simp [ha, PowerSeries.coeff_X_pow]
    · simp [ha]
  have hρ := D.ρ_pos n
  have ht : T2 (D.r n) (D.ρ n) (planeY D.K ^ i) := by
    refine tendsto_nhds_of_eventually_eq ?_
    refine Filter.eventually_cofinite.2 ((Set.finite_singleton ((0, i) : ℕ × ℕ)).subset fun q hq => ?_)
    by_contra hne
    apply hq
    rw [hco, if_neg (by simpa using hne)]
    simp
  refine ⟨ht, le_antisymm ?_ ?_⟩
  · refine Real.iSup_le (fun q => ?_) (by positivity)
    rw [hco]
    split_ifs with hq
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hq
      rw [h1, h2]; simp
    · simp; positivity
  · have := g2_le (D.r_pos n) hρ ht 0 i
    rw [hco, if_pos rfl] at this
    simpa [PBAtEveryPrime.ga] using this

theorem T2_sum_atEveryPrime {n : ℕ} {ι : Type} (t : Finset ι) (f : ι → IteratedPowerSeries D.K)
    (hf : ∀ i ∈ t, T2 (D.r n) (D.ρ n) (f i)) : T2 (D.r n) (D.ρ n) (∑ i ∈ t, f i) := by
  obtain ⟨S, hS⟩ := T2_ring (K := D.K) (D.r_pos n) (D.ρ_pos n)
  exact (hS _).1 (S.sum_mem fun i hi => (hS _).2 (hf i hi))

theorem ga_sum_le_atEveryPrime {n : ℕ} {ι : Type} (t : Finset ι) (f : ι → IteratedPowerSeries D.K)
    (hf : ∀ i ∈ t, T2 (D.r n) (D.ρ n) (f i)) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ t, D.ga n (f i) ≤ c) :
    D.ga n (∑ i ∈ t, f i) ≤ c := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Real.iSup_le (fun q => by simpa [co] using hc) hc
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (ga_add_le_max_atEveryPrime D (hf a (Finset.mem_insert_self a t)) (T2_sum_atEveryPrime D t f h1)).trans
      (max_le (h a (Finset.mem_insert_self a t)) (ih h1 fun i hi => h i (Finset.mem_insert_of_mem hi)))

end PBs
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) (n : ℕ)
  (H : Subgroup s.Γ) (bp : s.BaseProperties₂ H)

theorem convergent_planeYPowerSum_atEveryPrime (N : ℕ) (f : ℕ → s.S.PS) (hf : ∀ i, f i ∈ s.S.PolydiscTateAlgebra ⊤) :
    T2 ((s.pb H bp).r n) ((s.pb H bp).ρ n) (planeYPowerSumAtEveryPrime s n N f) :=
  T2_sum_atEveryPrime (s.pb H bp) _ _ fun i _ =>
    levelConvergent_mul_atEveryPrime (s.pb H bp) (convergent_planeY_pow_and_levelGaussNorm_atEveryPrime (s.pb H bp) n i).1 (levelLeafSeriesToPlane_convergent_atEveryPrime s H bp n (hf i)).1

theorem levelGaussNorm_planeYPowerSum_le_atEveryPrime (N : ℕ) (f : ℕ → s.S.PS) (hf : ∀ i, f i ∈ s.S.PolydiscTateAlgebra ⊤) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i < N, s.S.gauss (f i) * (s.pb H bp).ρ n ^ i ≤ c) : (s.pb H bp).ga n (planeYPowerSumAtEveryPrime s n N f) ≤ c := by
  refine ga_sum_le_atEveryPrime (s.pb H bp) _ _ (fun i _ =>
    levelConvergent_mul_atEveryPrime (s.pb H bp) (convergent_planeY_pow_and_levelGaussNorm_atEveryPrime (s.pb H bp) n i).1 (levelLeafSeriesToPlane_convergent_atEveryPrime s H bp n (hf i)).1) hc fun i hi => ?_
  refine (ga_mul_eq_atEveryPrime (s.pb H bp) (convergent_planeY_pow_and_levelGaussNorm_atEveryPrime (s.pb H bp) n i).1 (levelLeafSeriesToPlane_convergent_atEveryPrime s H bp n (hf i)).1).le.trans ?_
  rw [(convergent_planeY_pow_and_levelGaussNorm_atEveryPrime (s.pb H bp) n i).2, mul_comm]
  exact (mul_le_mul_of_nonneg_right (levelLeafSeriesToPlane_convergent_atEveryPrime s H bp n (hf i)).2.1
    (pow_nonneg ((s.pb H bp).ρ_pos n).le _)).trans (h i (Finset.mem_range.1 hi))

end

end AbsoluteGrothendieck.ConstantClassPlane.Norm
