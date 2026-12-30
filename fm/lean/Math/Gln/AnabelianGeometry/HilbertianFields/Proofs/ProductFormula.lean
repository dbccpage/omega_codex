import Gln.AnabelianGeometry.HilbertianFields.RootlessEquivalenceStatement
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Filter Topology

theorem log_add_sum_nonneg_of_productFormula_key {K V : Type} [Field K] (v : V → AbsoluteValue K ℝ) (β : V → ℝ)
    (x : K) (hx : x ≠ 0) (hfin : {p | v p x ≠ 1}.Finite) (hprod : ∏ᶠ p, v p x ^ β p = 1)
    (p0 : V) (u : V → ℝ) (T : Finset V) (hu0 : ∀ p, 0 ≤ u p) (huT : ∀ p, p ∉ T → u p = 0)
    (hle : ∀ p, β p * Real.log (v p x) ≤ u p) :
    0 ≤ β p0 * Real.log (v p0 x) + ∑ p ∈ T, u p := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Finset V, W = insert p0 (hfin.toFinset ∪ T) := ⟨_, rfl⟩
  have hsub : Function.mulSupport (fun p => v p x ^ β p) ⊆ (W : Set V) := by
    intro p hp
    have : v p x ≠ 1 := by
      intro h
      apply hp
      simp [h]
    simp [hW, this]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at hprod
  have hpos : ∀ p, 0 < v p x := fun p => (v p).pos hx
  have hlog : ∑ p ∈ W, β p * Real.log (v p x) = 0 := by
    have h := congrArg Real.log hprod
    rw [Real.log_prod, Real.log_one] at h
    · rw [← h]
      exact Finset.sum_congr rfl fun p _ => (Real.log_rpow (hpos p) _).symm
    · exact fun p _ => (Real.rpow_pos_of_pos (hpos p) _).ne'
  have hp0 : p0 ∈ W := by simp [hW]
  rw [← Finset.add_sum_erase W _ hp0] at hlog
  have h1 : ∑ p ∈ W.erase p0, β p * Real.log (v p x) ≤ ∑ p ∈ W.erase p0, u p :=
    Finset.sum_le_sum fun p _ => hle p
  have h2 : ∑ p ∈ W.erase p0, u p ≤ ∑ p ∈ W, u p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun p _ _ => hu0 p
  have h3 : ∑ p ∈ T, u p = ∑ p ∈ W, u p :=
    Finset.sum_subset (by intro p hp; simp [hW, hp]) fun p _ hp => huT p hp
  linarith

theorem hilbertianProductFormula_of_liouvilleBound (h1 : HilbertianFields.HilbertianOfRootlessHilbertian) (h2 : HilbertianFields.RootlessHilbertianOfLiouvilleBound) (h3 : HilbertianFields.RootSpanAbsoluteValueBound) : HilbertianFields.HilbertianProductFormula := by
  classical
  intro K V _ v β hβ hnt hpf
  obtain ⟨p0, hp0⟩ := hnt
  obtain ⟨a, ha0, ha1⟩ := hp0.exists_abv_lt_one
  apply h1
  have hapos : ∀ p, 0 < v p a := fun p => (v p).pos ha0
  have hU : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  refine h2 ℕ K Unit (hyperfilter ℕ) (fun j => a ^ j) (fun _ => v p0) (fun j => pow_ne_zero _ ha0) ?_ ?_
  · intro _
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (hapos p0).le ha1).mono_left hU
    simpa [map_pow] using this
  intro g
  obtain ⟨Ta, hTa⟩ : ∃ Ta : Finset V, Ta = (hpf a ha0).1.toFinset := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : V → ℝ, s = fun p => β p * Real.log (max 1 (v p a)) := ⟨_, rfl⟩
  have hs0 : ∀ p, 0 ≤ s p := fun p => by
    rw [hs]
    exact mul_nonneg (hβ p).le (Real.log_nonneg (le_max_left _ _))
  have hsT : ∀ p, p ∉ Ta → s p = 0 := fun p hp => by
    have : v p a = 1 := by simpa [hTa] using hp
    simp [hs, this]
  have hL : 0 < - Real.log (v p0 a) := by
    have := Real.log_neg (hapos p0) ha1
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (((g : ℝ) * (∑ p ∈ Ta, s p) + 1) / (β p0 * (- Real.log (v p0 a))))
  have hN' : (g : ℝ) * (∑ p ∈ Ta, s p) + 1 ≤ N * (β p0 * (- Real.log (v p0 a))) :=
    (div_le_iff₀ (mul_pos (hβ p0) hL)).1 hN
  refine ⟨N, fun Δ hΔ hB => ?_⟩
  obtain ⟨B0, hB0⟩ := hB ()
  obtain ⟨B, hBf, hB1, hBe⟩ :=
    h3 ℕ K V (hyperfilter ℕ) (fun j => a ^ j) g v (fun x hx => (hpf x hx).1) Δ hΔ
  obtain ⟨T, hT⟩ : ∃ T : Finset V, T = hBf.toFinset ∪ Ta := ⟨_, rfl⟩
  have hST : ∑ p ∈ Ta, s p = ∑ p ∈ T, s p :=
    Finset.sum_subset (by intro p hp; simp [hT, hp]) fun p _ hp => hsT p hp
  have hev : ∀ᶠ j : ℕ in (hyperfilter ℕ : Filter ℕ),
      β p0 * Real.log B0 + ∑ p ∈ T, β p * Real.log (B p) < (j : ℝ) :=
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop _).filter_mono hU
  filter_upwards [hB0, hBe, hev] with j j0 j1 j2
  by_contra hne
  have hpos : ∀ p, 0 < v p (Δ j) := fun p => (v p).pos hne
  have key := log_add_sum_nonneg_of_productFormula_key v β (Δ j) hne (hpf _ hne).1 (hpf _ hne).2 p0
    (fun p => β p * Real.log (B p) + (j : ℝ) * g * s p) T
    (fun p => add_nonneg (mul_nonneg (hβ p).le (Real.log_nonneg (hB1 p)))
      (mul_nonneg (by positivity) (hs0 p)))
    (fun p hp => by
      have hp' : p ∉ hBf.toFinset ∧ p ∉ Ta := by simpa [hT, not_or] using hp
      have hb : B p = 1 := by simpa using hp'.1
      simp [hb, hsT p hp'.2])
    (fun p => by
      have hm : (0 : ℝ) < max 1 (v p a) := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hb : 0 < B p := lt_of_lt_of_le one_pos (hB1 p)
      have e1 : max 1 (v p (a ^ j)) ≤ max 1 (v p a) ^ j := by
        rw [map_pow]
        exact max_le (one_le_pow₀ (le_max_left _ _))
          (pow_le_pow_left₀ (hapos p).le (le_max_right _ _) j)
      have e2 : v p (Δ j) ≤ B p * (max 1 (v p a) ^ j) ^ g :=
        (j1 p).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) e1 g) hb.le)
      have e3 := Real.log_le_log (hpos p) e2
      rw [Real.log_mul hb.ne' (by positivity), Real.log_pow, Real.log_pow] at e3
      have e4 := mul_le_mul_of_nonneg_left e3 (hβ p).le
      simp only [hs]
      linarith)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hST] at key
  have j0' : v p0 (Δ j) ≤ B0 * (v p0 a ^ j) ^ N := by simpa [map_pow] using j0
  have hw : 0 < (v p0 a ^ j) ^ N := pow_pos (pow_pos (hapos p0) _) _
  have hB0pos : 0 < B0 := (pos_iff_pos_of_mul_pos (lt_of_lt_of_le (hpos p0) j0')).2 hw
  have e3 := Real.log_le_log (hpos p0) j0'
  rw [Real.log_mul hB0pos.ne' hw.ne', Real.log_pow, Real.log_pow] at e3
  have e4 := mul_le_mul_of_nonneg_left e3 (hβ p0).le
  have e5 := mul_le_mul_of_nonneg_left hN' (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  linarith

end HilbertianFields.HilbertianProofs
