import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscSeries

open Filter Topology

namespace ArtinSoluble.P.Disc

variable {p : ℕ} [hp : Fact p.Prime] {C σ ι : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [Fintype σ]
  {X : Set (Chars p σ)} {y z : Chars p σ → C} {u : PadicAlgCl p}

variable (p) in
theorem exists_norm_gt {r : ℝ} (h : r < 1) : ∃ u : PadicAlgCl p, r < ‖u‖ ∧ ‖u‖ < 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ‖(p : PadicAlgCl p)‖ by simp [hp.out.ne_zero]) h
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (n := n)
    (Nat.pos_of_ne_zero fun e => by simpa [e] using hn.trans norm_p_lt)
  exact ⟨u, lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (by rwa [← norm_pow, hu]),
    lt_of_pow_lt_pow_left₀ n zero_le_one (by rw [← norm_pow, hu, one_pow]; exact norm_p_lt)⟩

variable (u) in
theorem exists_rescale (a : MvPowerSeries σ C) : ∃ b : MvPowerSeries σ C, (∀ m, ‖b.coeff m‖ = ‖a.coeff m‖ * ‖u‖ ^ m.degree) ∧
    ∀ χ χ' : Chars p σ, coord χ = u • coord χ' → ev a χ = ev b χ' := by
  obtain ⟨b, hb⟩ : ∃ b : MvPowerSeries σ C, ∀ m, b.coeff m = a.coeff m * algebraMap _ C u ^ m.degree :=
    ⟨fun m => a.coeff m * algebraMap _ C u ^ m.degree, fun _ => rfl⟩
  exact ⟨b, by simp [hb], fun χ χ' e => by
    simp [ev_eq, hb, mon, e, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum, mul_assoc]⟩

theorem holOn_iff : HolOn X y ↔ ∀ u : PadicAlgCl p, 0 < ‖u‖ → ‖u‖ < 1 →
    ∃ a : MvPowerSeries σ C, Bdd a ∧ ∀ χ ∈ X, ∀ χ' : Chars p σ, coord χ = u • coord χ' → y χ = ev a χ' := by
  refine ⟨fun h u u0 u1 => ?_, fun h r r0 r1 => ?_⟩
  · obtain ⟨a, h1, h2⟩ := h _ u0 u1
    obtain ⟨b, b1, b2⟩ := exists_rescale u a
    obtain ⟨M, hM⟩ := Tendsto.bddAbove_range_of_cofinite h1
    exact ⟨b, ⟨M, fun m => hM ⟨m, (b1 m).symm⟩⟩, fun χ hχ χ' e =>
      (h2 χ hχ fun s => by simpa [e] using mul_le_of_le_one_right u0.le (coord_lt χ' s).le).trans (b2 _ _ e)⟩
  obtain ⟨u, lt, u1⟩ := exists_norm_gt p r1
  have u0 := r0.trans lt
  have q : ‖u‖⁻¹ * r < 1 := (inv_mul_lt_one₀ u0).2 lt
  obtain ⟨a, ⟨M, hM⟩, h2⟩ := h u u0 u1
  obtain ⟨b, b1, b2⟩ := exists_rescale u⁻¹ a
  refine ⟨b, ?_, fun χ hχ le => ?_⟩
  · have deg : Tendsto (fun m : σ →₀ ℕ => m.degree) cofinite atTop :=
      tendsto_atTop.2 fun n => (Finsupp.finite_of_degree_le n).subset fun m (h : ¬ n ≤ m.degree) => (not_le.1 h).le
    simp only [ConvOn, b1, mul_assoc, ← mul_pow, norm_inv]
    exact isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of ⟨M, by simpa using hM⟩)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) q).comp deg)
  obtain ⟨χ', e, -⟩ := unique_char (u⁻¹ • coord χ) fun s => (norm_mul_le_of_le (norm_inv u).le (le s)).trans_lt q
  exact (h2 χ hχ χ' (by rw [e, smul_inv_smul₀ (norm_pos_iff.1 u0)])).trans (b2 _ _ e)

theorem holOn_ev {a : MvPowerSeries σ C} (h : Bdd a) : HolOn X (ev a) := holOn_iff.2 fun u u0 u1 =>
  let ⟨b, b1, b2⟩ := exists_rescale u a
  ⟨b, h.imp fun _ h m => (b1 m).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ u0.le u1.le)).trans (h m)),
    fun χ _ => b2 χ⟩

theorem holOn_congr (h : HolOn X y) (e : ∀ χ ∈ X, z χ = y χ) : HolOn X z :=
  fun r a b => (h r a b).imp fun _ h => ⟨h.1, fun χ hχ k => (e χ hχ).trans (h.2 χ hχ k)⟩

variable [CompleteSpace C]

variable (C X) in
def hol : Subalgebra C (Chars p σ → C) where
  carrier := {y | HolOn X y}
  algebraMap_mem' c := holOn_congr (holOn_ev (a := .C c) ⟨‖c‖, fun m => by
    classical rw [MvPowerSeries.coeff_C]; split_ifs <;> simp⟩) (by simp)
  add_mem' h k := holOn_iff.2 fun u u0 u1 => by
    obtain ⟨a, ⟨M, a1⟩, a2⟩ := holOn_iff.1 h u u0 u1
    obtain ⟨b, ⟨N, b1⟩, b2⟩ := holOn_iff.1 k u u0 u1
    exact ⟨a + b, ⟨M + N, fun m => norm_add_le_of_le (a1 m) (b1 m)⟩, fun χ h χ' e => by
      rw [add_ev ⟨M, a1⟩ ⟨N, b1⟩, Pi.add_apply, a2 χ h χ' e, b2 χ h χ' e]⟩
  mul_mem' h k := holOn_iff.2 fun u u0 u1 => by
    classical
    have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
    obtain ⟨a, ⟨M, a1⟩, a2⟩ := holOn_iff.1 h u u0 u1
    obtain ⟨b, ⟨N, b1⟩, b2⟩ := holOn_iff.1 k u u0 u1
    refine ⟨a * b, ⟨|M * N|, fun m => ?_⟩, fun χ h χ' e => by rw [mul_ev ⟨M, a1⟩ ⟨N, b1⟩, Pi.mul_apply, a2 χ h χ' e, b2 χ h χ' e]⟩
    rw [MvPowerSeries.coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (abs_nonneg _) fun _ _ => (norm_mul_le_of_le (a1 _) (b1 _)).trans (le_abs_self _)

theorem holOn_tsum {c : ι → C} (c1 : ∀ i, ‖c i‖ ≤ 1) (c0 : Tendsto c cofinite (𝓝 0)) {y : ι → Chars p σ → C}
    (h : ∀ r : ℝ, 0 < r → r < 1 → ∃ M : ℝ, ∀ i, ∃ a : MvPowerSeries σ C, (∀ n, ‖a.coeff n‖ * r ^ n.degree ≤ M) ∧
      ∀ ξ ∈ X, (∀ j, ‖coord ξ j‖ ≤ r) → y i ξ = ev a ξ) : HolOn X fun ξ => ∑' i, c i * y i ξ := holOn_iff.2 fun u u0 u1 => by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  choose M a a1 a2 using h _ u0 u1
  choose b b1 b2 using fun i => exists_rescale u (a i)
  simp only [← b1] at a1
  have le (i m) : ‖c i * (b i).coeff m‖ ≤ |1 * M| := (norm_mul_le_of_le (c1 i) (a1 i m)).trans (le_abs_self _)
  have hs (m) : Summable fun i => c i * (b i).coeff m :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (c0.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨M, (a1 · m)⟩))
  obtain ⟨s, hs⟩ : ∃ s : MvPowerSeries σ C, ∀ m, HasSum (fun i => c i * (b i).coeff m) (s.coeff m) := Classical.skolem.1 hs
  refine ⟨s, ⟨_, fun m => norm_hasSum_le (hs m) (abs_nonneg _) (le · m)⟩, fun χ hχ χ' e =>
    ((hasSum_ev_of_coeff (a := fun i => c i • b i) (abs_nonneg _) le hs χ').congr_fun fun i => ?_).tsum_eq⟩
  rw [ev_smul, ← b2 i _ _ e, a2 i χ hχ fun s => by simpa [e] using mul_le_of_le_one_right u0.le (coord_lt χ' s).le]

end ArtinSoluble.P.Disc
