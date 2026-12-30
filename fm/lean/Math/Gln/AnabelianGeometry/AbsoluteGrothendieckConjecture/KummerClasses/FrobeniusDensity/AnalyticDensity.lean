import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FrobeniusDensity.SplittingStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
open NumberField IsDedekindDomain NumberField.Set Filter ArithmeticFunction

theorem hasSum_ncard_fibre_mul {A B : Type} (π : B → A) (f : A → ℝ) (g : B → ℝ) (hg : Summable g)
    (h : ∀ b, g b = f (π b)) :
    HasSum (fun a => ((π ⁻¹' {a}).ncard : ℝ) * f a) (∑' b, g b) := by
  have e : (fun a => ((π ⁻¹' {a}).ncard : ℝ) * f a) = fun a => ∑' b : (π ⁻¹' {a}), g b := ?_
  · rw [e]
    exact hg.hasSum.tsum_fiberwise π
  funext a
  rw [tsum_congr (g := fun _ => f a) fun b => by rw [h, show π b = a from b.2], tsum_const,
    nsmul_eq_mul, Nat.card_coe_set_eq]

theorem sum_moebius_mul_indicator_dvd_eq_zero {n c : ℕ} (hn : 0 < n) (hc : c ≠ n) :
    ∑ x ∈ n.divisorsAntidiagonal, (moebius x.1 : ℝ) * (if c ∣ x.2 then 1 else 0) = 0 := by
  have := (sum_eq_iff_sum_mul_moebius_eq (R := ℝ) (f := fun i => if c = i then 1 else 0)
    (g := fun m => if c ∣ m then 1 else 0)).1 (fun m hm => by
      rw [Finset.sum_ite_eq]
      simp [Nat.mem_divisors, hm.ne']) n hn
  rw [this, if_neg hc]

theorem sum_moebius_mul_eq_totient_real {n : ℕ} (hn : 0 < n) :
    ∑ x ∈ n.divisorsAntidiagonal, (moebius x.1 : ℝ) * (x.2 : ℝ) = n.totient :=
  (sum_eq_iff_sum_mul_moebius_eq (R := ℝ) (f := fun i => (i.totient : ℝ))
    (g := fun m => (m : ℝ))).1 (fun m _ => by rw [← Nat.cast_sum, Nat.sum_totient]) n hn

theorem frobeniusDensityAnalytic_of_prime_sum_estimates (h1 : DegreeOnePrimesOffThinEstimate) (h0 : ThinSetClosureProperties) (hZ : Z_Cut) : FrobeniusDensityAnalytic := by
  intro L L' _ _ _ _ _ ⟨S0, E, _, _, _, f, hS0, hdown, hup⟩ S hS
  by_contra hcon
  have : Module.Finite L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hn : 0 < Module.finrank L L' := Module.finrank_pos
  set n := Module.finrank L L' with hn'
  let A : Set (HeightOneSpectrum (𝓞 L)) := {v ∈ D1 L | Ideal.absNorm v.asIdeal ∉ S ∪ S0}
  have hf : ∀ q : A, f q ≠ n := fun q hq => by
    obtain ⟨Q, hQ, hu, hN⟩ := (hup q q.2.1 fun h => q.2.2 (Or.inr h)).2 hq
    exact hcon ⟨_, Q, q.2.1, fun h => q.2.2 (Or.inl h), hQ, by rw [hu], hN⟩
  have key : ∀ s : ℝ, 1 < s → ∀ d, d ∣ n →
      HasSum (fun q : A => ((if f q ∣ n / d then d else 0 : ℕ) : ℝ) *
        (Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s))
      (primeIdealZetaSum {v ∈ D1 (E d) | Ideal.absNorm v.asIdeal ∉ S ∪ S0} s) := by
    intro s hs d hd
    let B : Set (HeightOneSpectrum (𝓞 (E d))) := {v ∈ D1 (E d) | Ideal.absNorm v.asIdeal ∉ S ∪ S0}
    have hπ : ∀ w : B, ∃ q : A, w.1.asIdeal.under (𝓞 L) = q.1.asIdeal ∧
        Ideal.absNorm q.1.asIdeal = Ideal.absNorm w.1.asIdeal := fun w => by
      obtain ⟨q, hq, hu, hN⟩ := hdown d hd w w.2.1
      exact ⟨⟨q, hq, hN ▸ w.2.2⟩, hu, hN⟩
    choose π hπ1 hπ2 using hπ
    have := hasSum_ncard_fibre_mul π (fun q => (Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s))
      (fun w => (Ideal.absNorm w.1.asIdeal : ℝ) ^ (-s)) (((hZ (E d)).1 s hs).subtype B)
      fun w => by rw [hπ2]
    rw [primeIdealZetaSum_def]
    convert this using 4 with q
    rw [← (hup q q.2.1 fun h => q.2.2 (Or.inr h)).1 d hd,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext w
    constructor
    · rintro ⟨hu, hN⟩
      have hw : w ∈ B := ⟨by change Nat.Prime _; rw [hN]; exact q.2.1, hN ▸ q.2.2⟩
      exact ⟨⟨w, hw⟩, Subtype.ext (HeightOneSpectrum.ext ((hπ1 ⟨w, hw⟩).symm.trans hu)), rfl⟩
    · rintro ⟨w, rfl, rfl⟩
      exact ⟨hπ1 w, (hπ2 w).symm⟩
  have hzero : ∀ s : ℝ, 1 < s → ∑ x ∈ n.divisorsAntidiagonal, (moebius x.1 : ℝ) * (x.2 : ℝ) *
      primeIdealZetaSum {v ∈ D1 (E x.1) | Ideal.absNorm v.asIdeal ∉ S ∪ S0} s = 0 := by
    intro s hs
    have := hasSum_sum (s := n.divisorsAntidiagonal) fun x hx =>
      (key s hs x.1 (Dvd.intro _ (Nat.mem_divisorsAntidiagonal.1 hx).1)).mul_left
        ((moebius x.1 : ℝ) * (x.2 : ℝ))
    refine this.unique ?_
    convert hasSum_zero with q
    have h2 := congrArg (· * ((n : ℝ) * (Ideal.absNorm q.1.asIdeal : ℝ) ^ (-s)))
      (sum_moebius_mul_indicator_dvd_eq_zero hn (hf q))
    simp only [zero_mul, Finset.sum_mul] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Nat.mem_divisorsAntidiagonal.1 hx
    have h3 : n / x.1 = x.2 := by
      rw [← hx1]
      exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul (hx1 ▸ hx2)))
    have h4 : (n : ℝ) = x.1 * x.2 := by rw [← hx1, Nat.cast_mul]
    rw [h3, h4]
    split_ifs
    · ring
    · simp
  have l1 := tendsto_finsetSum n.divisorsAntidiagonal fun x _ =>
    (h1 (E x.1) (S ∪ S0) (h0.2.1 _ _ hS (h0.1 _ hS0))).const_mul ((moebius x.1 : ℝ) * (x.2 : ℝ))
  have l2 := tendsto_nhds_unique l1 (tendsto_const_nhds (x := (0 : ℝ)).congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [← mul_div_assoc]
    rw [← Finset.sum_div, hzero s hs, zero_div]))
  simp only [mul_one] at l2
  rw [sum_moebius_mul_eq_totient_real hn] at l2
  exact (Nat.totient_pos.2 hn).ne' (by exact_mod_cast l2)
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
