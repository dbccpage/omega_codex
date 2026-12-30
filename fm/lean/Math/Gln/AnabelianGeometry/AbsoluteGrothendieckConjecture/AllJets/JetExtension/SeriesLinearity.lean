import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.JetExtension.NilpotentPartQuotient

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetExtension
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Matrix AbsoluteGrothendieck.DepthThreeToAllJets.VanishingOrder
open AbsoluteGrothendieck.L0 (shift chi)
open AbsoluteGrothendieck.SenOperatorOnFunctions (PP)
open AbsoluteGrothendieck.ClosedSurfaceClasses (vectorAtPoint VanishesToOrderModuloSpan dz Nil Thc Lam JetsSpannedByCorrectedEigenvectors IsFreeSenModule)
noncomputable section

section
variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M] [Module A M]
  [IsScalarTower K A M]

def commutingScalarsModulo (Z : Submodule A M) (N : Module.End K M) : Subalgebra K A where
  carrier := {f | ∀ v, N (f • v) - f • N v ∈ Z}
  mul_mem' {f g} hf hg v := by
    have := add_mem (hf (g • v)) (Z.smul_mem f (hg v))
    rwa [smul_sub, sub_add_sub_cancel, ← mul_smul, ← mul_smul] at this
  add_mem' {f g} hf hg v := by
    have := add_mem (hf v) (hg v)
    rwa [sub_add_sub_comm, ← map_add, ← add_smul, ← add_smul] at this
  algebraMap_mem' a v := by
    rw [algebraMap_smul, algebraMap_smul, map_smul, sub_self]; exact zero_mem _

theorem mem_commutingScalarsModulo_of_leibniz {Θ N : Module.End K M} {Z : Submodule A M} {m : ℕ} (hN : IsNilpotentPartModulo Θ (Z.restrictScalars K) m N)
    {f : A} {a : K} (hf : ∀ v, Θ (f • v) = a • f • v + f • Θ v) : f ∈ commutingScalarsModulo Z N := by
  have key : ∀ (w : K) v, (Θ - (w + a) • 1 : Module.End K M) (f • v) = f • (Θ - w • 1 : Module.End K M) v := by
    intro w v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, hf, add_smul, smul_sub,
      smul_comm f w v]
    abel
  have kp : ∀ (w : K) (L : ℕ) v, ((Θ - (w + a) • 1) ^ L) (f • v) = f • ((Θ - w • 1) ^ L) v := by
    intro w L
    induction L with
    | zero => intro v; rfl
    | succ L ih => intro v; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, key, ih]
  intro v
  obtain ⟨u, rfl, hu⟩ := hN.spn v
  rw [map_sum, Finset.smul_sum, Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun w _ => ?_
  obtain ⟨L, hL⟩ := hu w
  have h1 : N (f • u w) - _ ∈ Z := hN.wt _ _ ⟨L, by rw [kp]; exact Z.smul_mem f hL⟩
  have h2 : f • (N (u w) - _) ∈ Z := Z.smul_mem f (hN.wt _ _ ⟨L, hL⟩)
  have h3 := key ((w : ℕ) : K) (u w)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at h3
  have := sub_mem h1 h2
  rwa [h3, smul_sub f (N _), sub_sub_sub_cancel_right] at this
end

variable {p : ℕ} [Fact p.Prime]
open MvPowerSeries

theorem coeff_prod_log_pow {h : ℕ} (I J : Fin h →₀ ℕ) (hJ : multiIndexTotalDegree J ≤ multiIndexTotalDegree I) :
    coeff J (∏ i, logOneAddX₂ p i ^ I i) = if J = I then 1 else 0 := by
  have hu : ∀ i : Fin h, ∃ u : padicComplexPowerSeries p h, logOneAddX₂ p i = X i * u ∧ constantCoeff u = 1 := fun i => by
    obtain ⟨u, hu⟩ : (X i : padicComplexPowerSeries p h) ∣ logOneAddX₂ p i := X_dvd_iff.2 fun m hm => if_neg fun h' => by omega
    refine ⟨u, hu, ?_⟩
    have h1 : coeff (Finsupp.single i 1) (logOneAddX₂ p i) = 1 := (if_pos (by simp)).trans (by simp)
    rw [hu, X_def, coeff_monomial_mul] at h1
    simpa using h1
  choose u hu h1 using hu
  have e : ∏ i, logOneAddX₂ p i ^ I i = monomial I 1 * ∏ i, u i ^ I i := by
    simp only [hu, mul_pow, Finset.prod_mul_distrib, X_pow_eq, prod_monomial, Finset.prod_const_one,
      Finsupp.univ_sum_single]
  rw [e, coeff_monomial_mul]
  by_cases hIJ : J = I
  · simp [hIJ, h1]
  · rw [if_neg hIJ, if_neg fun hle => hIJ ?_]
    obtain ⟨c, rfl⟩ := exists_add_of_le hle
    by_contra hc
    have := as_deg_pos (I := c) fun h0 => hc (by rw [h0, add_zero])
    rw [as_deg_add] at hJ
    omega

theorem mem_subalgebra_of_log_mem {h k : ℕ} (B : Subalgebra ℂ_[p] (padicComplexPowerSeries p h)) (hl : ∀ i, logOneAddX₂ p i ∈ B)
    (hO : ∀ f ∈ as_O p h k, f ∈ B) (f : padicComplexPowerSeries p h) : f ∈ B := by
  have key : ∀ j, j ≤ k + 1 → ∀ f : padicComplexPowerSeries p h, (∀ I, multiIndexTotalDegree I < j → coeff I f = 0) → f ∈ B := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact fun f hf => hO f fun I hI => hf I (by omega)
    | of_succ j _ ih =>
      intro f hf
      have hT : ∀ I : Fin h →₀ ℕ, I ∈ Finset.finsuppAntidiag Finset.univ j ↔ multiIndexTotalDegree I = j := fun I => by
        rw [Finset.mem_finsuppAntidiag']; simp [multiIndexTotalDegree]
      have h1 : ∑ I ∈ Finset.finsuppAntidiag Finset.univ j, coeff I f • ∏ i, logOneAddX₂ p i ^ I i ∈ B :=
        sum_mem fun I _ => B.smul_mem (prod_mem fun i _ => pow_mem (hl i) _) _
      have h2 := ih (f - ∑ I ∈ Finset.finsuppAntidiag Finset.univ j, coeff I f • ∏ i, logOneAddX₂ p i ^ I i)
        fun J hJ => by
          rw [map_sub, map_sum, Finset.sum_congr rfl fun I hI => by
            rw [map_smul, coeff_prod_log_pow I J (by rw [(hT I).1 hI]; omega)]]
          simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hT]
          split_ifs with h0
          · exact sub_self _
          · rw [hf J (by omega), sub_zero]
      simpa using add_mem h2 h1
  exact key 0 (Nat.zero_le _) f fun I hI => absurd hI (Nat.not_lt_zero _)

theorem exists_limit_of_sub_mem_vanishing {h R : ℕ} {S : Set (Fin R → padicIntMvPowerSeries p h)} {ζ : Fin h → ℂ_[p]} (y : ℕ → Fin R → padicComplexPowerSeries p h)
    (hy : ∀ k, y (k + 1) - y k ∈ as_Z S ζ k) : ∃ y' : Fin R → padicComplexPowerSeries p h, ∀ k, y' - y k ∈ as_Z S ζ k := by
  choose s hs r hr e using fun k => Submodule.mem_sup.1 (hy k)
  obtain ⟨y', hy'⟩ : ∃ y' : Fin R → padicComplexPowerSeries p h, ∀ i I,
      coeff I (y' i) = coeff I ((y 0 + ∑ j ∈ Finset.range (multiIndexTotalDegree I), r j) i) :=
    ⟨fun i => fun I => coeff I ((y 0 + ∑ j ∈ Finset.range (multiIndexTotalDegree I), r j) i), fun _ _ => rfl⟩
  refine ⟨y', fun k => ?_⟩
  have h1 : y k - (y 0 + ∑ j ∈ Finset.range k, r j) = ∑ j ∈ Finset.range k, s j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih, eq_sub_of_add_eq (e k)]; abel
  rw [← sub_sub_sub_cancel_right _ _ (y 0 + ∑ j ∈ Finset.range k, r j), h1]
  refine sub_mem (mem_vanishing_of_mem_highOrder fun i _ I hI => ?_) (Submodule.mem_sup_left (sum_mem fun j _ => hs j))
  rw [Pi.sub_apply, map_sub, sub_eq_zero, hy']
  simp only [Pi.add_apply, Finset.sum_apply, map_add, map_sum]
  congr 1
  refine Finset.sum_subset (Finset.range_mono hI) fun j _ hj => hr j i trivial I ?_
  simpa using hj

end
end AbsoluteGrothendieck.DepthThreeToAllJets.JetExtension
