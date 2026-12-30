import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentComparison.SameComponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentNorms.PadicAbsoluteValue

namespace AbsoluteGrothendieck.DiscClassDeformation.ComponentComparison
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [IsAlgClosed CC] [CharZero CC] {m h : ℕ} {β β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])} {θ Λ : ℝ}

def isComponentImageWithin (β β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ)
    (Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])) (x y : LeafSeriesFractionField m CC) (e : ℝ) : Prop :=
  ∃ y', hasSameComponents β β1 r Ξ x y' ∧ NLe β r (y' - y) e

theorem isComponentImageWithin_bracket_mul (S : commonRepresentativeSystem β β1 r Ξ) (h0 : 0 ≤ θ) (h1 : θ < 1) (hn : ∀ i a, r i * ‖β1 i a - β i a‖ ≤ θ * expConvergenceRadius p)
    (b : Fin (m + 1) → Fin h → ℤ_[p]) {u : PS m CC} {K : ℝ} (hu : HasGaussNormLe r u K) :
    isComponentImageWithin β β1 r Ξ (ik (br β1 b * u)) (ik (br β b * u)) (θ * K) := by
  classical
  choose ξ a1 a2 using fun i => (S.s1 i (b i)).exists
  have hξ : ξ ∈ Fintype.piFinset Ξ := Fintype.mem_piFinset.2 a1
  have e1 := gaussLe_mul S.hr (gaussLe_expSeries_one (ComponentNorms.extendsPadicNorm_of_norm_prime_eq_inv S.rg0.np) S.hr a2) hu
  have e2 : ∀ γ : Fin (m + 1) → (Fin h → ℤ_[p]) → CC, ∑ a ∈ Fintype.piFinset Ξ, br γ a *
      (if a = ξ then (ex fun i => β1 i (b i) - β1 i (ξ i)) * u else 0) =
      br γ ξ * ((ex fun i => β1 i (b i) - β1 i (ξ i)) * u) := fun γ => by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', if_pos hξ]
  refine ⟨ik (br β ξ * ((ex fun i => β1 i (b i) - β1 i (ξ i)) * u)), ⟨0,
    fun a => if a = ξ then (ex fun i => β1 i (b i) - β1 i (ξ i)) * u else 0, fun a => ?_, ?_, ?_⟩, ?_⟩
  · beta_reduce
    split_ifs
    · exact e1.1
    · exact (gaussLe_zero r le_rfl).1
  · rw [e2, pow_zero, mul_one, ← mul_assoc, expSeries_mul_expSeries]
    exact congrArg (fun z => ik (ex z * u)) (funext fun i => by simp)
  · rw [e2, pow_zero, mul_one]
  · have e3 : br β ξ * ((ex fun i => β1 i (b i) - β1 i (ξ i)) * u) - br β b * u =
        br β b * ((ex (fun i => (β1 i (b i) - β i (b i)) - (β1 i (ξ i) - β i (ξ i))) - 1) * u) := by
      rw [sub_mul, mul_sub, one_mul, ← mul_assoc, ← mul_assoc, expSeries_mul_expSeries, expSeries_mul_expSeries]
      congr 3
      funext i
      simp only [Pi.add_apply]
      ring
    rw [← map_sub, e3]
    refine NLe_of_HLe (HLe_ex b (gaussLe_mul S.hr ((S.hU CC m h β r S.rg0).1 _ θ h0 h1 fun i => ?_).2 hu))
    have := IsUltrametricDist.norm_add_le_max (β1 i (b i) - β i (b i)) (-(β1 i (ξ i) - β i (ξ i)))
    rw [norm_neg, ← sub_eq_add_neg] at this
    refine (mul_le_mul_of_nonneg_left this (S.hr i)).trans ?_
    rw [mul_max_of_nonneg _ _ (S.hr i)]
    exact max_le (hn _ _) (hn _ _)

theorem isComponentImageWithin_add (hr : ∀ i, 0 ≤ r i) {x y x' y' : LeafSeriesFractionField m CC} {e : ℝ} (hx : isComponentImageWithin β β1 r Ξ x y e)
    (hx' : isComponentImageWithin β β1 r Ξ x' y' e) : isComponentImageWithin β β1 r Ξ (x + x') (y + y') e := by
  obtain ⟨z, a, b⟩ := hx
  obtain ⟨z', a', b'⟩ := hx'
  exact ⟨z + z', sameComponents_add hr a a', by simpa only [max_self, add_sub_add_comm] using NLe_add hr b b'⟩

theorem isComponentImageWithin_zero (e : ℝ) : isComponentImageWithin β β1 r Ξ 0 0 e :=
  ⟨0, ⟨0, 0, fun _ => (gaussLe_zero r le_rfl).1, by simp, by simp⟩, by simpa using NLe_zero⟩

theorem isComponentImageWithin_sum (hr : ∀ i, 0 ≤ r i) {ι : Type} (T : Finset ι) (x y : ι → LeafSeriesFractionField m CC) {e : ℝ}
    (hx : ∀ t ∈ T, isComponentImageWithin β β1 r Ξ (x t) (y t) e) : isComponentImageWithin β β1 r Ξ (∑ t ∈ T, x t) (∑ t ∈ T, y t) e := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using isComponentImageWithin_zero e
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isComponentImageWithin_add hr (hx a (Finset.mem_insert_self _ _)) (ih fun t ht => hx t (Finset.mem_insert_of_mem ht))

theorem Ap_err (hr : ∀ i, 0 ≤ r i) {x y y' : LeafSeriesFractionField m CC} {e : ℝ} (hx : isComponentImageWithin β β1 r Ξ x y e)
    (hy : NLe β r (y - y') e) : isComponentImageWithin β β1 r Ξ x y' e := by
  obtain ⟨z, a, b⟩ := hx
  exact ⟨z, a, by simpa only [max_self, sub_add_sub_cancel] using NLe_add hr b hy⟩

theorem isComponentImageWithin_of_mul_s_pow {x y : LeafSeriesFractionField m CC} {e : ℝ} (B : ℕ) (hx : isComponentImageWithin β β1 r Ξ (x * sK m CC ^ B) (y * sK m CC ^ B) (e * r 0 ^ B)) :
    isComponentImageWithin β β1 r Ξ x y e := by
  obtain ⟨z, ⟨A, g, a1, a2, a3⟩, A', g', b1, b2⟩ := hx
  have hs : sK m CC ≠ 0 := fractionCoord_ne_zero
  refine ⟨z / sK m CC ^ B, ⟨B + A, g, a1, by rw [← a2]; ring, by rw [← a3]; field_simp; ring⟩, B + A', g', ?_, ?_⟩
  · rw [← b1]; field_simp; ring
  · rwa [pow_add, ← mul_assoc]

theorem isComponentImageWithin_mul_of_near (S : commonRepresentativeSystem β β1 r Ξ) (h0 : 0 ≤ θ) (h1 : θ < 1)
    (hn : ∀ i a, r i * ‖β1 i a - β i a‖ ≤ θ * expConvergenceRadius p) {K ε : ℝ} (hK : K ≤ Λ) (hε : ε ≤ θ * Λ) (hΛ : 0 ≤ Λ)
    {f0 f1 : PS m CC} (hf : HasNearComponents β β1 r K ε f0 f1) :
    NLe β r (ik f0) Λ ∧ NLe β1 r (ik f1) Λ ∧ ∀ (x y : LeafSeriesFractionField m CC) (K' : ℝ), 0 ≤ K' → hasSameComponents β β1 r Ξ x y → NLe β1 r x K' →
      isComponentImageWithin β β1 r Ξ (ik f1 * x) (ik f0 * y) (θ * (Λ * K')) := by
  obtain ⟨T, u, u', rfl, rfl, hu⟩ := hf
  have hu' : ∀ a ∈ T, HasGaussNormLe r (u' a) Λ := fun a ha => by
    have := gaussLe_add S.hr (hu a ha).1 (hu a ha).2
    rw [add_sub_cancel] at this
    exact gaussLe_mono this (max_le hK (hε.trans (by nlinarith)))
  refine ⟨NLe_of_HLe ⟨T, u, rfl, fun a ha => gaussLe_mono (hu a ha).1 hK⟩, NLe_of_HLe ⟨T, u', rfl, hu'⟩,
    fun x y K' hK' ⟨B, g, a1, a2, a3⟩ hx => isComponentImageWithin_of_mul_s_pow B ?_⟩
  have hg := components_normLe_of_localizedNormLe S a1 a2 hK' hx
  have e : ∀ (γ : Fin (m + 1) → (Fin h → ℤ_[p]) → CC), (∀ i a b, γ i (a + b) = γ i a + γ i b) →
      ∀ a b (v v' : PS m CC), br γ a * v * (br γ b * v') = br γ (a + b) * (v * v') := fun γ hγ a b v v' => by
    have : br γ (a + b) = br γ a * br γ b := by
      rw [expSeries_mul_expSeries]
      exact congrArg ex (funext fun i => hγ i _ _)
    rw [this]; ring
  rw [mul_assoc (ik _), mul_assoc (ik _), a2, a3, ← map_mul, ← map_mul, Finset.sum_mul_sum, Finset.sum_mul_sum,
    map_sum, map_sum]
  refine isComponentImageWithin_sum S.hr _ _ _ fun a ha => ?_
  rw [map_sum, map_sum]
  refine isComponentImageWithin_sum S.hr _ _ _ fun b hb => ?_
  rw [e _ S.rg0.add, e _ S.rg1.add]
  have c1 := isComponentImageWithin_bracket_mul S h0 h1 hn (a + b) (gaussLe_mul S.hr (hu' a ha) (hg b hb))
  rw [show θ * (Λ * K') * r 0 ^ B = θ * (Λ * (K' * r 0 ^ B)) by ring]
  refine Ap_err S.hr c1 ?_
  rw [← map_sub, ← mul_sub, ← sub_mul]
  refine NLe_of_HLe (HLe_ex _ (gaussLe_mono (gaussLe_mul S.hr (hu a ha).2 (hg b hb)) ?_))
  rw [← mul_assoc θ]
  exact mul_le_mul_of_nonneg_right hε (mul_nonneg hK' (pow_nonneg (S.hr 0) B))

theorem approx_euler_of_sameComponents (S : commonRepresentativeSystem β β1 r Ξ) (hn : ∀ i a, r i * ‖β1 i a - β i a‖ ≤ θ * Λ) (h0 : 0 ≤ θ * Λ)
    {w : Fin (m + 1) → ℤ} (hw : w 0 = 1) {x y : LeafSeriesFractionField m CC} {K' : ℝ} (hK' : 0 ≤ K') (hxy : hasSameComponents β β1 r Ξ x y)
    (hx : NLe β1 r x K') : isComponentImageWithin β β1 r Ξ (EulerDerivationFractionField w x) (EulerDerivationFractionField w y) (θ * (Λ * K')) := by
  obtain ⟨B, g, a1, a2, a3⟩ := hxy
  have hg := components_normLe_of_localizedNormLe S a1 a2 hK' hx
  have key : ∀ (γ : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (z : LeafSeriesFractionField m CC),
      z * sK m CC ^ B = ik (∑ a ∈ Fintype.piFinset Ξ, br γ a * g a) → EulerDerivationFractionField w z * sK m CC ^ B =
      ik (∑ a ∈ Fintype.piFinset Ξ, br γ a * ((∑ i, MvPowerSeries.C ((w i : CC) * γ i (a i)) * MvPowerSeries.X i) * g a +
        (WeightedEulerOperator w (g a) - MvPowerSeries.C (B : CC) * g a))) := fun γ z e => by
    have b1 := congrArg (EulerDerivationFractionField w) e
    rw [fractionEuler_mul, fractionEuler_sK_pow _ hw, fractionEuler_toFraction, seriesEuler_sum, mul_left_comm, e, ← eq_sub_iff_add_eq,
      ← map_natCast (ik (m := m) (CC := CC)), ← map_mul, ← map_sub, Finset.mul_sum, ← Finset.sum_sub_distrib] at b1
    rw [b1]
    refine congrArg ik (Finset.sum_congr rfl fun a _ => ?_)
    rw [seriesEuler_mul, seriesEuler_exp_eq_mul, map_natCast]
    ring
  have lin : ∀ (c : Fin (m + 1) → CC) (D : ℝ), 0 ≤ D → (∀ i, r i * ‖c i‖ ≤ D) →
      HasGaussNormLe r (∑ i, MvPowerSeries.C ((w i : CC) * c i) * MvPowerSeries.X i : PS m CC) D := fun c D hD hc =>
    gaussLe_sum S.hr _ _ hD fun i _ => gaussLe_mono (gaussLe_mul S.hr (gaussLe_C _) (gaussLe_X S.hr i)) (by
      rw [norm_mul, mul_assoc, mul_comm _ (r i)]
      exact (mul_le_of_le_one_left (mul_nonneg (S.hr i) (norm_nonneg _))
        (IsUltrametricDist.norm_intCast_le_one CC _)).trans (hc i))
  refine isComponentImageWithin_of_mul_s_pow B ⟨_, ⟨0, fun a => (∑ i, MvPowerSeries.C ((w i : CC) * β1 i (a i)) * MvPowerSeries.X i) * g a +
    (WeightedEulerOperator w (g a) - MvPowerSeries.C (B : CC) * g a), fun a => ?_, by rw [pow_zero, mul_one, key β1 x a2],
    by rw [pow_zero, mul_one]⟩, ?_⟩
  · obtain ⟨K0, -, hK0⟩ := Le_of_restr (a1 a)
    exact restr_add S.hr (restr_mul S.hr (lin _ (∑ i, r i * ‖β1 i (a i)‖) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (S.hr i) (norm_nonneg _)) fun i => Finset.single_le_sum (f := fun i => r i * ‖β1 i (a i)‖)
        (fun i _ => mul_nonneg (S.hr i) (norm_nonneg _)) (Finset.mem_univ i)).1 (a1 a))
      (gaussLe_sub S.hr (le_seriesEuler_of_le w S.hr hK0) (gaussLe_mul S.hr (gaussLe_C _) hK0)).1
  · rw [key β y a3, ← map_sub, ← Finset.sum_sub_distrib]
    refine NLe_of_HLe ⟨_, fun a => (∑ i, MvPowerSeries.C ((w i : CC) * (β1 i (a i) - β i (a i))) *
      MvPowerSeries.X i) * g a, Finset.sum_congr rfl fun a _ => ?_, fun a ha => ?_⟩
    · simp only [mul_sub, map_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    · convert gaussLe_mul S.hr (lin _ _ h0 fun i => hn i (a i)) (hg a ha) using 1
      ring

end
end AbsoluteGrothendieck.DiscClassDeformation.ComponentComparison
