import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentComparison.NearForms

namespace AbsoluteGrothendieck.DiscClassDeformation.ComponentComparison
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ} (L : LeafModule₂ p CC m h R f)
  (hh : Fin R → PS m CC) (U : Fin f → Fin R → PS m CC)

theorem normalRepresentative_add (x y : Fin R → LeafSeriesFractionField m CC) : nr L hh (x + y) = nr L hh x + nr L hh y := by
  funext j
  simp only [nr, mn, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)

theorem normalRepresentative_smul (c : LeafSeriesFractionField m CC) (x : Fin R → LeafSeriesFractionField m CC) : nr L hh (c • x) = c • nr L hh x := by
  funext j
  simp only [nr, mn, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pj_add₂ (x y : Fin R → LeafSeriesFractionField m CC) : pj L U (x + y) = pj L U x + pj L U y := by
  funext j
  simp only [pj, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  ring

theorem pj_smul₂ (c : LeafSeriesFractionField m CC) (x : Fin R → LeafSeriesFractionField m CC) : pj L U (c • x) = c • pj L U x := by
  funext j
  simp only [pj, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem normalRepresentative_eq_of_sub_mem_W0 (b0 : ∀ ψ, ψ ∈ L.W0 ↔ ∀ i j, mn L ψ i j = 0) {x y : Fin R → LeafSeriesFractionField m CC} (hxy : x - y ∈ L.W0) :
    nr L hh x = nr L hh y := by
  have : nr L hh (x - y) = 0 := by
    funext j
    simp [nr, (b0 _).1 hxy]
  rw [← sub_add_cancel x y, normalRepresentative_add, this, zero_add]
end

theorem mul_norm_sub_lt_expConvergenceRadius_of_near_form {p h : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {ρ : ℝ}
    (hρ : 0 ≤ ρ) {b b' : (Fin h → ℤ_[p]) → CC} (hn : ∀ a, ρ * ‖b' a - b a‖ < expConvergenceRadius p) {a c : Fin h → ℤ_[p]}
    (hac : ρ * ‖b a - b c‖ < expConvergenceRadius p) : ρ * ‖b' a - b' c‖ < expConvergenceRadius p := by
  have e : b' a - b' c = (b' a - b a) + (b a - b c) + -(b' c - b c) := by ring
  have h1 := IsUltrametricDist.norm_add_le_max (b' a - b a + (b a - b c)) (-(b' c - b c))
  have h2 := IsUltrametricDist.norm_add_le_max (b' a - b a) (b a - b c)
  rw [e]
  refine (mul_le_mul_of_nonneg_left (h1.trans (max_le_max_right _ h2)) hρ).trans_lt ?_
  rw [mul_max_of_nonneg _ _ hρ, mul_max_of_nonneg _ _ hρ, norm_neg]
  exact max_lt (max_lt (hn a) hac) (hn c)

theorem localizedNormLe_of_isBoundedWithImageNear {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [IsAlgClosed CC] [CharZero CC] {m h R : ℕ} {β β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC}
    {r : Fin (m + 1) → ℝ} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])} {θ Λ : ℝ} (T : nearFormsWithConstants β β1 r Ξ θ Λ)
    (hθ : θ * Λ ^ 6 ≤ 1 / 2) {x y : Fin R → LeafSeriesFractionField m CC} {K0 K3 : ℝ} (h0 : 0 ≤ K0) (h3 : 0 ≤ K3)
    (hx : ∀ i, NLe β1 r (x i) K0) (hy : ∀ i, NLe β r (y i) K3)
    (hxy : ∀ K, 0 ≤ K → (∀ i, NLe β1 r (x i) K) → ∀ i, isBoundedWithImageNear β β1 r Ξ θ (x i) (y i) (Λ ^ 6 * K)) (i : Fin R) :
    NLe β1 r (x i) K3 := by
  have key : ∀ (n : ℕ) i, NLe β1 r (x i) (max K3 (K0 * (1 / 2) ^ n)) := fun n => by
    induction n with
    | zero => exact fun i => NLe_mono (T.hr 0) (hx i) (by simp)
    | succ n ih =>
      intro i
      have a1 := NLe_add T.hr (nearForms_norm_sub_le T (hxy _ (h3.trans (le_max_left _ _)) ih i)) (hy i)
      rw [sub_add_cancel] at a1
      refine localizedNormLe_of_hasSameComponents T.tocommonRepresentativeSystem.symm (i_spec T.tocommonRepresentativeSystem ⟨_, hx i⟩).symm (h3.trans (le_max_left _ _))
        (NLe_mono (T.hr 0) a1 (max_le ?_ (le_max_left _ _)))
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hθ (h3.trans (le_max_left _ _))).trans ?_
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact max_le_max (by linarith) (le_of_eq (by ring))
  have lim : ∀ e : ℝ, 0 < e → ∃ n : ℕ, K0 * (1 / 2) ^ n ≤ e := fun e he => by
    have : Filter.Tendsto (fun n : ℕ => K0 * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul K0
    exact (this.eventually (ge_mem_nhds he)).exists
  rcases h3.eq_or_lt with rfl | h4
  · rw [(T.hN CC m h β1 r T.rg1).2.1 (x i) fun e he =>
      (lim e he).elim fun n hn => NLe_mono (T.hr 0) (key n i) (max_le he.le hn)]
    exact NLe_zero
  · obtain ⟨n, hn⟩ := lim K3 h4
    simpa only [max_eq_left hn] using key n i

end
end AbsoluteGrothendieck.DiscClassDeformation.ComponentComparison
