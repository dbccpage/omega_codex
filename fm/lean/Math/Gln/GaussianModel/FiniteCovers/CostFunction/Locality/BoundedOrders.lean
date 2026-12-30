import Gln.GaussianModel.FiniteCovers.Square.GoodPrimes

noncomputable section
namespace FiniteCoverTheory.Plane
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Crossings MeasureTheory Set Filter Topology
open scoped Pointwise ENNReal

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) {α α' β Ψ : Z → ℝ} {h h' m a : ℝ} {v : L.Place} {κ : Measure Z}

theorem crossTail_eq_zero (p : IsOpenProfile α) (q : IsOpenProfile β) (o : IsOpenProfile Ψ) (one : 1 ∉ tsupport Ψ) (l : ∀ z, α z ≤ h)
    (l' : ∀ z, β z ≤ h') (big : ∀ x ∈ tsupport α, ∀ y ∈ tsupport β, Z.exp x * (h + h') < Ψ (x⁻¹ * y)) (lim : P.c.IsLimit v κ) :
    P.c.crossTail α β v (∫ z, Ψ z ∂κ) = 0 := by
  have n (z : Z) : 0 ≤ h / Z.exp z := div_nonneg ((p.1 1).trans (l 1)) (Z.exp_pos z).le
  have n' : 0 ≤ h' := (q.1 1).trans (l' 1)
  obtain ⟨B, C, b, c, x, y, -, -, z⟩ := Inside.bound (c := P.c) (B := fun z => h / Z.exp z) (C := fun _ => h')
    ⟨o, ⟨IsCompact.inv p.4, by fun_prop, n⟩, ⟨q.4, continuous_const, fun _ => n'⟩, fun x i y j =>
      Binomial.below (binomial (c := P.c)) (n x) (div_nonneg n' (Z.exp_pos x).le) (by simpa [mul_add, div_eq_inv_mul] using big _ i y j)⟩ one
  refine le_antisymm ((crossTail_mono p.profile q.profile b.1.1.profile c.1.1.profile (fun z => ?_) fun z => ?_).trans (z v κ lim).le)
    (crossTail_nonneg p.profile q.profile)
  · by_cases i : z ∈ tsupport α
    · have := x z⁻¹ (by simpa using i)
      rw [Flow.adj, div_eq_inv_mul, inv_inv] at this
      exact (l z).trans (lt_of_mul_lt_mul_left this (inv_pos.2 (Z.exp_pos _)).le).le
    · exact (image_eq_zero_of_notMem_tsupport i).trans_le (b.1.1.1 z)
  · by_cases i : z ∈ tsupport β
    exacts [(l' z).trans (y z i).le, (image_eq_zero_of_notMem_tsupport i).trans_le (c.1.1.1 z)]

theorem crossTail_measure (p : IsOpenProfile α) (q : IsOpenProfile β) {U : Set Z} (o : IsOpen U) (b : Bornology.IsBounded U) (one : 1 ∉ closure U)
    (n : 0 ≤ m) (l : ∀ z, α z ≤ h) (l' : ∀ z, β z ≤ h') (big : ∀ x ∈ tsupport α, ∀ y ∈ tsupport β, Z.exp x * (h + h') < m ∧ x⁻¹ * y ∈ U)
    (lim : P.c.IsLimit v κ) : P.c.crossTail α β v (κ.real U * m) = 0 := by
  simpa [o.measurableSet] using P.crossTail_eq_zero (Ψ := U.indicator fun _ => m) p q
    ⟨indicator_nonneg fun _ _ => n, o.lowerSemicontinuous_indicator n, ⟨m, forall_mem_range.2 (indicator_le_self' fun _ _ => n)⟩,
      (IsProfile.const o.measurableSet b n).3⟩ (fun i => one (closure_mono support_indicator_subset i)) l l'
    (fun x i y j => by simp [big x i y j]) lim

theorem crossTail_le_add (p : IsProfile α) (p' : IsProfile α') (q : IsProfile β) (l : α' ≤ α) :
    P.c.crossTail α β v a ≤ P.c.crossTail α' β v a + (mass α - mass α') := by
  obtain ⟨w, k⟩ := exists_nat_gt (max 0 (max (mass (α ⊔ β)) (mass (α' ⊔ β))))
  simp only [max_lt_iff, Nat.cast_pos] at k
  have := Graphs.excessAtDepth_le (P.K w β) (P.K w α') (P.K w β) (P.K w α) v a
  rw [excess_self₃, excess_eq_zero₂.2 (P.K_anti w p' p l)] at this
  nlinarith [P.mul_excessAt_eq_mass_sub_crossTail k.1 q p k.2.1.le v a, P.mul_excessAt_eq_mass_sub_crossTail k.1 q p' k.2.2.le v a, w.cast_nonneg (α := ℝ)]

theorem crossLen_le_lintegral (p : IsOpenProfile α) (q : IsOpenProfile β) (d : α ⊓ β = 0) (loc : P.c.IsLocal v κ) :
    .ofReal (P.c.crossLen α β v) ≤ ∫⁻ u, (∫⁻ z, .ofReal (Z.exp z * α z * β (z * u))) ∂κ := by
  have int {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (n : ∀ x, 0 ≤ f x) : .ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, .ofReal (f x) ∂μ := by
    by_cases i : Integrable f μ
    exacts [(ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ n)).le, by simp [integral_undef i]]
  by_cases i : IntegrableOn (P.c.crossTail α β v) (Ioi 0)
  swap; simp [Curve.crossLen, integral_undef i]
  obtain ⟨f, af, hf⟩ := exists_inner P.c.square p
  obtain ⟨g, ag, hg⟩ := exists_inner P.c.square q
  refine le_of_tendsto (ENNReal.tendsto_ofReal (intervalIntegral_tendsto_integral_Ioi 0 i tendsto_id)) ?_
  filter_upwards [eventually_ge_atTop 0] with a n
  rw [intervalIntegral.integral_of_le (by exact n)]
  refine le_of_tendsto' (ENNReal.tendsto_ofReal (af.crossTo (c := P.c) ag n v)) fun k => ?_
  have x := (hf k).2; have y := (hg k).2
  have w : Zeros.Within univ (f k) := ⟨x.2, x.1.3, x.1.1, subset_univ _⟩
  have w' : Zeros.Within (tsupport (f k))ᶜ (g k) := ⟨y.2, y.1.3, y.1.1, (disjoint_of_within x y d).subset_compl_left⟩
  obtain ⟨b, z⟩ := loc.bounded w w'
  have : crossTo P.c (f k) (g k) v a ≤ P.c.crossLen (f k) (g k) v := by
    rw [crossLen_eq x.1 y.1 (crossTail_of_le x.1 y.1 z (le_max_right a b))]
    exact setIntegral_mono_set (antitone_crossTail x.1 y.1).intervalIntegrable.1 (ae_of_all _ fun _ => crossTail_nonneg x.1 y.1)
      (Ioc_subset_Ioc_right (le_max_left ..)).eventuallyLE
  have pos (u z) : 0 ≤ Z.exp z * f k z * g k (z * u) := mul_nonneg (mul_nonneg (Z.exp_pos z).le (x.1.1 z)) (y.1.1 _)
  grw [this, loc.len w w', int _ _ fun u => integral_nonneg (pos u)]
  refine lintegral_mono fun u => (int _ _ (pos u)).trans (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (x.le p z) (Z.exp_pos z).le) (y.le q _) (y.1.1 _) (mul_nonneg (Z.exp_pos z).le (p.1 z))

end FiniteCoverTheory.Plane
