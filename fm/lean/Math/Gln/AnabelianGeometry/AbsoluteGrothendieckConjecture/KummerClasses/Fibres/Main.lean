import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.DirichletDensity.Basic
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FibreSumBound
open NumberField IsDedekindDomain NumberField.Set Filter

theorem mul_sum_le_tsum_of_disjoint_fibres {A B : Type} (f : A → ℝ) (g : B → ℝ) (hg : Summable g) (hg0 : ∀ b, 0 ≤ g b)
    (hf0 : ∀ a, 0 ≤ f a) (T : Finset A) (X : A → Set B) (n : ℕ) (hn : 0 < n)
    (hX : ∀ a ∈ T, n ≤ (X a).ncard) (hfg : ∀ a, ∀ b ∈ X a, g b = f a)
    (hd : ∀ a a' b, b ∈ X a → b ∈ X a' → a = a') : (n : ℝ) * ∑ a ∈ T, f a ≤ ∑' b, g b := by
  classical
  let Y : A → Finset B := fun a => if h : (X a).Finite then h.toFinset else ∅
  have hY : ∀ a b, b ∈ Y a → b ∈ X a := fun a b hb => by
    by_cases h : (X a).Finite
    · simpa [Y, h] using hb
    · simp [Y, h] at hb
  have hc : ∀ a ∈ T, n ≤ (Y a).card := fun a ha => by
    have h : (X a).Finite := Set.finite_of_ncard_pos (hn.trans_le (hX a ha))
    have := hX a ha
    rw [Set.ncard_eq_toFinset_card _ h] at this
    simpa [Y, h] using this
  refine le_trans ?_ (hg.sum_le_tsum (T.biUnion Y) fun b _ => hg0 b)
  rw [Finset.sum_biUnion (fun a _ a' _ h => Finset.disjoint_left.2 fun b hb hb' =>
    h (hd a a' b (hY _ _ hb) (hY _ _ hb'))), Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [Finset.sum_congr rfl fun b hb => hfg a b (hY a b hb), Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hc a ha)) (hf0 a)

theorem bauerDegreeBound_of_prime_sum_estimates (hZ : Z_Cut) (h1 : DegreeOnePrimesOffThinEstimate) : BauerDegreeBound := by
  classical
  intro F _ _ t E _ _ _ S hS h
  by_contra hn
  push Not at hn
  let A : Set (HeightOneSpectrum (𝓞 F)) := {v ∈ D1 F | Ideal.absNorm v.asIdeal ∉ S}
  choose c hc using fun R : A => h R.1 R.2.1 R.2.2
  have key : ∀ s : ℝ, 1 < s → ((t + 1 : ℕ) : ℝ) * primeIdealZetaSum A s ≤
      ∑ ν, primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 (E ν)))) s := by
    intro s hs
    rw [primeIdealZetaSum_def, ← tsum_mul_left]
    refine Real.tsum_le_of_sum_le (fun R => by positivity) fun T => ?_
    rw [← Finset.mul_sum, ← Finset.sum_fiberwise T c, Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    rw [primeIdealZetaSum_def, tsum_univ
      fun v : HeightOneSpectrum (𝓞 (E ν)) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)]
    refine mul_sum_le_tsum_of_disjoint_fibres _ _ ((hZ (E ν)).1 s hs) (fun _ => by positivity) (fun _ => by positivity) _
      (fun R : A => {Q : HeightOneSpectrum (𝓞 (E ν)) | Q.asIdeal.under (𝓞 F) = R.1.asIdeal ∧
        Ideal.absNorm Q.asIdeal = Ideal.absNorm R.1.asIdeal}) _ t.succ_pos (fun R hR => ?_)
      (fun R Q hQ => by rw [hQ.2]) (fun R R' Q hQ hQ' =>
        Subtype.ext (HeightOneSpectrum.ext (hQ.1.symm.trans hQ'.1)))
    obtain rfl := (Finset.mem_filter.1 hR).2
    exact le_trans (hn _) (hc R)
  have l1 := (h1 F S hS).const_mul ((t + 1 : ℕ) : ℝ)
  have l2 := tendsto_finsetSum Finset.univ fun ν _ => (hZ (E ν)).2
  have := le_of_tendsto_of_tendsto l1 l2 (by
    filter_upwards [DirichletDensity₂.th_log_pos, self_mem_nhdsWithin] with s h0 hs
    rw [← Finset.sum_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (key s hs) h0.le)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_le] at this
  omega
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FibreSumBound
