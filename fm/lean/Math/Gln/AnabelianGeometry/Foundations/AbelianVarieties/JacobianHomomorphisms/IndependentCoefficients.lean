import Mathlib

noncomputable section

namespace PadicSections.G.IntegralPowerRationalForm

open Classical

open Submodule

theorem intPow {l : ℕ} [Fact l.Prime] (x : ℚ_[l]) : ∃ k : ℕ, ‖(l : ℚ_[l]) ^ k * x‖ ≤ 1 := by
  have hl : ‖(l : ℚ_[l])‖ < 1 := by
    rw [Padic.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / (‖x‖ + 1) by positivity) hl
  refine ⟨k, ?_⟩
  rw [norm_mul, norm_pow]
  have h1 : ‖(l : ℚ_[l])‖ ^ k * (‖x‖ + 1) < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hk; linarith
  nlinarith [norm_nonneg x, pow_nonneg (norm_nonneg (l : ℚ_[l])) k]

theorem famInd {l : ℕ} [Fact l.Prime] (s : Finset ℚ_[l]) :
    ∃ (r : ℕ) (c : Fin (r + 1) → ℚ_[l]), c 0 = 1 ∧ LinearIndependent ℚ c ∧ (∀ t, ‖c t‖ ≤ 1) ∧
      ∀ x ∈ s, x ∈ span ℚ (Set.range c) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ => 1, rfl, ?_, fun _ => by simp, by simp⟩
    show LinearIndependent ℚ (fun _ : Fin 1 => (1 : ℚ_[l]))
    exact linearIndependent_unique_iff.2 one_ne_zero
  | insert x s _ ih =>
    obtain ⟨r, c, h0, hli, hn, hs⟩ := ih
    by_cases hx : x ∈ span ℚ (Set.range c)
    · refine ⟨r, c, h0, hli, hn, ?_⟩
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hx
      · exact hs y hy
    · obtain ⟨k, hk⟩ := intPow x
      set y : ℚ_[l] := (l : ℚ_[l]) ^ k * x with hy
      have hlk : ((l : ℚ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
      have hxy : x = ((l : ℚ) ^ k)⁻¹ • y := by
        rw [hy, Rat.smul_def]; push_cast
        rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hlk), one_mul]
      have hyn : y ∉ span ℚ (Set.range c) := by
        intro h; apply hx; rw [hxy]; exact Submodule.smul_mem _ _ h
      refine ⟨r + 1, Fin.snoc c y, ?_, ?_, ?_, ?_⟩
      · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact h0
      · exact (linearIndependent_finSnoc).2 ⟨hli, hyn⟩
      · intro t
        refine Fin.lastCases ?_ (fun i => ?_) t
        · rw [Fin.snoc_last]; exact hk
        · rw [Fin.snoc_castSucc]; exact hn i
      · have hsub : span ℚ (Set.range c) ≤ span ℚ (Set.range (Fin.snoc c y : Fin (r + 2) → ℚ_[l])) := by
          apply span_mono
          rintro _ ⟨i, rfl⟩
          exact ⟨Fin.castSucc i, Fin.snoc_castSucc _ _ _⟩
        have hyin : y ∈ span ℚ (Set.range (Fin.snoc c y : Fin (r + 2) → ℚ_[l])) :=
          subset_span ⟨Fin.last _, Fin.snoc_last _ _⟩
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · rw [hxy]; exact Submodule.smul_mem _ _ hyin
        · exact hsub (hs z hz)

theorem ratForm {l : ℕ} [Fact l.Prime] (m : ℕ) (b : Fin m → ℚ_[l]) :
    ∃ n₁ : ℤ, n₁ ≠ 0 ∧ ∃ (r : ℕ) (c : Fin (r + 1) → ℤ_[l]) (N : Fin m → Fin (r + 1) → ℤ),
      c 0 = 1 ∧ LinearIndependent ℤ c ∧
        ∀ j, (n₁ : ℚ_[l]) * b j = ∑ t, (N j t : ℚ_[l]) * (c t : ℚ_[l]) := by
  obtain ⟨r, c, h0, hli, hn, hs⟩ := famInd (Finset.univ.image b)
  have hq : ∀ j, ∃ q : Fin (r + 1) → ℚ, ∑ t, q t • c t = b j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hs (b j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  choose q hq using hq
  set n₁ : ℤ := ∏ j, ∏ t, ((q j t).den : ℤ) with hn₁
  have hn₁0 : n₁ ≠ 0 := by
    rw [hn₁, Finset.prod_ne_zero_iff]; intro j _
    rw [Finset.prod_ne_zero_iff]; intro t _
    exact_mod_cast (q j t).den_nz
  have hdv : ∀ j t, ((q j t).den : ℤ) ∣ n₁ := fun j t =>
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)).trans (Finset.dvd_prod_of_mem (fun j => ∏ t, ((q j t).den : ℤ)) (Finset.mem_univ j))
  let N : Fin m → Fin (r + 1) → ℤ := fun j t => (q j t).num * (n₁ / (q j t).den)
  have hN : ∀ j t, ((N j t : ℤ) : ℚ) = (n₁ : ℚ) * q j t := by
    intro j t
    obtain ⟨e, he⟩ := hdv j t
    have hd : ((q j t).den : ℤ) ≠ 0 := by exact_mod_cast (q j t).den_nz
    have : n₁ / ((q j t).den : ℤ) = e := by rw [he]; exact Int.mul_ediv_cancel_left e hd
    simp only [N, this]
    rw [he]; push_cast
    have h2 : (q j t) * ((q j t).den : ℚ) = (q j t).num := Rat.mul_den_eq_num _
    rw [← h2]; ring
  let c' : Fin (r + 1) → ℤ_[l] := fun t => ⟨c t, hn t⟩
  refine ⟨n₁, hn₁0, r, c', N, ?_, ?_, ?_⟩
  · apply Subtype.ext; simp [c', h0]
  · have hZ : LinearIndependent ℤ c := LinearIndependent.restrict_scalars' (R := ℤ) hli
    apply LinearIndependent.of_comp (PadicInt.Coe.ringHom (p := l)).toAddMonoidHom.toIntLinearMap
    exact hZ
  · intro j
    rw [← hq j, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Rat.smul_def]
    have : ((N j t : ℤ) : ℚ_[l]) = (((N j t : ℤ) : ℚ) : ℚ_[l]) := by push_cast; rfl
    rw [this, hN j t]; push_cast; simp [c']; ring

end PadicSections.G.IntegralPowerRationalForm
