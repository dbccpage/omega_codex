import Mathlib

namespace AbsoluteGrothendieck.ConfigurationProductFibres.A
open Filter Topology

theorem a_floor {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {γ : G} (hγ : 0 < γ)
    (hb : ∀ a : G, ∃ n : ℕ, |a| ≤ n • γ) (a : G) : ∃ r : ℤ, r • γ ≤ a ∧ a < (r + 1) • γ := by
  obtain ⟨n, hn⟩ := hb a
  obtain ⟨h1, h2⟩ := abs_le.1 hn
  obtain ⟨r, hr, hm⟩ := Int.exists_greatest_of_bdd (P := fun z : ℤ => z • γ ≤ a)
    ⟨n, fun z hz => by
      have : z • γ ≤ (n : ℤ) • γ := by rw [natCast_zsmul]; exact hz.trans h2
      exact (zsmul_le_zsmul_iff_left hγ).1 this⟩
    ⟨-n, by show (-(n : ℤ)) • γ ≤ a; rw [neg_zsmul, natCast_zsmul]; exact h1⟩
  refine ⟨r, hr, lt_of_not_ge fun h => ?_⟩
  have := hm _ h
  omega

theorem a_holder {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {γ : G} (hγ : 0 < γ)
    (hb : ∀ a : G, ∃ n : ℕ, |a| ≤ n • γ) : ∃ φ : G →+ ℝ, Monotone φ ∧ φ γ = 1 := by
  choose f hf1 hf2 using a_floor hγ hb
  have hle : ∀ (r : ℤ) a, r • γ ≤ a → r ≤ f a := fun r a h => by
    have := (zsmul_lt_zsmul_iff_left hγ).1 (h.trans_lt (hf2 a))
    omega
  have hge : ∀ (r : ℤ) a, a ≤ r • γ → f a ≤ r := fun r a h =>
    (zsmul_le_zsmul_iff_left hγ).1 ((hf1 a).trans h)
  have hmono : ∀ a b, a ≤ b → f a ≤ f b := fun a b h => hle _ _ ((hf1 a).trans h)
  have hadd1 : ∀ a b, f a + f b ≤ f (a + b) := fun a b =>
    hle _ _ (by rw [add_zsmul]; exact add_le_add (hf1 a) (hf1 b))
  have hadd2 : ∀ a b, f (a + b) ≤ f a + f b + 2 := fun a b =>
    hge _ _ (by
      rw [show f a + f b + 2 = (f a + 1) + (f b + 1) by ring, add_zsmul]
      exact (add_lt_add (hf2 a) (hf2 b)).le)
  let u : G → ℕ → ℝ := fun a n => (f ((n + 1) • a) : ℝ) / (n + 1)
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hconv : ∀ a, ∃ x : ℝ, Tendsto (u a) U (𝓝 x) := by
    intro a
    obtain ⟨N, hN⟩ := hb a
    obtain ⟨h1, h2⟩ := abs_le.1 hN
    have hmem : ∀ n, u a n ∈ Set.Icc (-(N : ℝ)) N := by
      intro n
      have hn : (0 : ℝ) < n + 1 := by positivity
      have e1 : (-((n + 1 : ℕ) * N : ℤ)) ≤ f ((n + 1) • a) := hle _ _ (by
        rw [neg_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul, ← smul_neg]
        exact nsmul_le_nsmul_right h1 _)
      have e2 : f ((n + 1) • a) ≤ ((n + 1 : ℕ) * N : ℤ) := hge _ _ (by
        rw [mul_zsmul, natCast_zsmul, natCast_zsmul]
        exact nsmul_le_nsmul_right h2 _)
      have e1' : (-(((n : ℝ) + 1) * N)) ≤ f ((n + 1) • a) := by exact_mod_cast e1
      have e2' : (f ((n + 1) • a) : ℝ) ≤ ((n : ℝ) + 1) * N := by exact_mod_cast e2
      constructor
      · rw [le_div_iff₀ hn]; linarith
      · rw [div_le_iff₀ hn]; linarith
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -(N : ℝ)) (b := N)).ultrafilter_le_nhds (U.map (u a))
      (by rw [le_principal_iff]; exact mem_map.2 (Eventually.of_forall hmem))
    exact ⟨x, hx⟩
  choose φ hφ using hconv
  have h0 : Tendsto (fun n : ℕ => (2 : ℝ) / (n + 1)) U (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (2 : ℝ) / (n + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    exact this.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  have hA : ∀ a b, φ (a + b) = φ a + φ b := by
    intro a b
    apply le_antisymm
    · have := le_of_tendsto_of_tendsto' (hφ (a + b)) (((hφ a).add (hφ b)).add h0) fun n => by
        have hn : (0 : ℝ) < n + 1 := by positivity
        have e : (f ((n + 1) • a + (n + 1) • b) : ℝ) ≤ f ((n + 1) • a) + f ((n + 1) • b) + 2 := by
          exact_mod_cast hadd2 _ _
        simp only [u, smul_add]
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right e hn.le
      simpa using this
    · refine le_of_tendsto_of_tendsto' ((hφ a).add (hφ b)) (hφ (a + b)) fun n => ?_
      have hn : (0 : ℝ) < n + 1 := by positivity
      have e : (f ((n + 1) • a) : ℝ) + f ((n + 1) • b) ≤ f ((n + 1) • a + (n + 1) • b) := by
        exact_mod_cast hadd1 _ _
      simp only [u, smul_add]
      rw [← add_div]
      exact div_le_div_of_nonneg_right e hn.le
  refine ⟨AddMonoidHom.mk' φ hA, fun a b h => ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto' (hφ a) (hφ b) fun n => ?_
    have hn : (0 : ℝ) < n + 1 := by positivity
    have e : (f ((n + 1) • a) : ℝ) ≤ f ((n + 1) • b) := by
      exact_mod_cast hmono _ _ (nsmul_le_nsmul_right h _)
    exact div_le_div_of_nonneg_right e hn.le
  · have e : u γ = fun _ => 1 := by
      funext n
      have hn : (0 : ℝ) < n + 1 := by positivity
      have e1 : f ((n + 1) • γ) = (n + 1 : ℕ) :=
        le_antisymm (hge _ _ (by rw [natCast_zsmul])) (hle _ _ (by rw [natCast_zsmul]))
      simp only [u, e1]
      push_cast
      exact div_self hn.ne'
    have := hφ γ
    rw [e] at this
    exact tendsto_nhds_unique this tendsto_const_nhds

end AbsoluteGrothendieck.ConfigurationProductFibres.A
