import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.PlaceLimit.Derivative

namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
  AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.W82.Ff Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Field F] [Algebra (RatFunc (Qb p)) F] [FiniteDimensional (RatFunc (Qb p)) F]
  [Algebra (Qb p) F] [IsScalarTower (Qb p) (RatFunc (Qb p)) F]
  {n : ℕ} (G : GaussField₂ p n) (b : Place (Qb p) F) (𝒰 : Ultrafilter ℕ) (io : ℕ → (F →+* G.CC))
  (hov : ∀ᶠ N in (𝒰 : Filter ℕ), ∀ s : Qb p, io N (algebraMap (Qb p) F s) = G.io (algebraMap (Qb p) ℂ_[p] s))
  (hlim : ∀ z, b.1.valuation z < 1 → Tendsto (fun N => io N z) 𝒰 (𝓝 0))
  {m : ℕ} (ι : Fin m ↪ Fin n) (hU : (𝒰 : Filter ℕ) ≤ atTop)
  (hbd : ∀ z ∈ b.1, ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖io N z‖ ≤ C)
include hov hlim hU hbd

theorem exists_ord_lt_leading_order (Gf : Fin n → F) (hne : ∃ j, Gf (ι j) ≠ 0)
    (hz : ∀ᶠ N in (𝒰 : Filter ℕ), ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (Gf l)) = 0) :
    ∃ l, Gf l ≠ 0 ∧ ∀ j, Gf (ι j) ≠ 0 → AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf l) < AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf (ι j)) := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨j0, hj0m, hj0⟩ := Finset.exists_min_image (Finset.univ.filter fun j => Gf (ι j) ≠ 0)
    (fun j => AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf (ι j))) ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne.choose_spec⟩⟩
  have hyp427 : Gf (ι j0) ≠ 0 := (Finset.mem_filter.1 hj0m).2
  have hmin : ∀ l, Gf l ≠ 0 → AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf (ι j0)) ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf l) := fun l hl => by
    obtain ⟨j, hj, hle⟩ := hc l hl
    exact (hj0 j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)).trans hle
  have hf : ∀ l, Gf l / Gf (ι j0) ∈ b.1 := fun l => by
    by_cases hl : Gf l = 0
    · rw [hl, zero_div]; exact zero_mem _
    · rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.mem_iff_ord, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_div b hl hyp427]; linarith [hmin l hl]
  have hz' : ∀ᶠ N in (𝒰 : Filter ℕ),
      ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (Gf l / Gf (ι j0))) = 0 := by
    filter_upwards [hz] with N hN
    have e : ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (Gf l / Gf (ι j0))) =
        (∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (Gf l))) / io N (Gf (ι j0)) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by rw [map_div₀]; ring
    rw [e, hN, zero_div]
  have k := valuation_lt_one_of_eventually_sum_eq_zero G b 𝒰 io hov hlim ι hU hbd _ hf hz' j0
  rw [div_self hyp427, map_one] at k
  exact lt_irrefl _ k

theorem exists_leading_order_bound (Gf : Fin n → F) (hne : ∃ j, Gf (ι j) ≠ 0)
    (hz : ∀ᶠ N in (𝒰 : Filter ℕ), ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (Gf l)) = 0)
    (hpole : ∀ l, Gf l ≠ 0 → -1 ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf l)) :
    ∃ (j0 : Fin m) (l0 : Fin n) (nA e : ℕ), Gf (ι j0) ≠ 0 ∧ Gf l0 ≠ 0 ∧ l0 ∉ Set.range ι ∧ 1 ≤ e ∧
      AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf (ι j0)) = nA ∧ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf l0) = (nA : ℤ) - e ∧
      (∀ j, Gf (ι j) ≠ 0 → (nA : ℤ) ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf (ι j))) ∧
      ∀ l, l ∉ Set.range ι → Gf l ≠ 0 → (nA : ℤ) - e ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf l) := by
  classical
  obtain ⟨l1, hl1, hlt⟩ := exists_ord_lt_leading_order G b 𝒰 io hov hlim ι hU hbd Gf hne hz
  have hl1n : l1 ∉ Set.range ι := fun ⟨j, hj⟩ => by
    have k := hlt j (by rw [hj]; exact hl1)
    rw [hj] at k
    exact lt_irrefl _ k
  obtain ⟨j0, hj0m, hj0⟩ := Finset.exists_min_image (Finset.univ.filter fun j => Gf (ι j) ≠ 0)
    (fun j => AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf (ι j))) ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne.choose_spec⟩⟩
  have hyp427 : Gf (ι j0) ≠ 0 := (Finset.mem_filter.1 hj0m).2
  obtain ⟨l0, hl0m, hl0⟩ := Finset.exists_min_image (Finset.univ.filter fun l => l ∉ Set.range ι ∧ Gf l ≠ 0)
    (fun l => AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf l)) ⟨l1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl1n, hl1⟩⟩
  obtain ⟨hl0n, hl0ne⟩ := (Finset.mem_filter.1 hl0m).2
  have h1 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf l0) < AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf (ι j0)) :=
    (hl0 l1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl1n, hl1⟩)).trans_lt (hlt j0 hyp427)
  have h2 := hpole l0 hl0ne
  refine ⟨j0, l0, (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf (ι j0))).toNat, (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf (ι j0)) - AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf l0)).toNat,
    hyp427, hl0ne, hl0n, by omega, by omega, by omega, fun j hj => ?_, fun l hl hl' => ?_⟩
  · have := hj0 j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩); omega
  · have := hl0 l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, hl'⟩); omega

end
end
end AbsoluteGrothendieck.W82.En
