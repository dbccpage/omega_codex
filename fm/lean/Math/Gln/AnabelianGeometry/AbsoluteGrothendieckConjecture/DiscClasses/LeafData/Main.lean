import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.LeafData.ExponentialQuotient

namespace AbsoluteGrothendieck.DiscClassDeformation.ExistsDiscData
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

theorem leaf_data_properties (p : ℕ) [Fact p.Prime] : BCd p := by
  intro _ hO M CC _ _ _ _ _ io β w r hT hG
  classical
  have hr : ∀ i, 0 < r i := fun i => (hG i).1
  have hr' : ∀ i, 0 ≤ r i := fun i => (hr i).le
  have hl : Lin io β := fun i => (hT.2.2 i).2.1
  have hL := W71.Fn.fn_padic io hT.1
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have cf : ∀ f : padicComplexPowerSeries p M.h, Tate f → isContinuousInForm io β r fun γ => onL io γ f :=
    fun f hf => (hO CC io 0 M.h β r f hT.1 hl (additiveBoundedGenericRadii_of_tangent_of_generic M hT hG) hf).2
  have cz : ∀ f : padicIntMvPowerSeries p M.h, isContinuousInForm io β r fun γ => onL io γ (zA p f) := fun f => cf _ (zA_mem_H f)
  obtain ⟨j, hj⟩ := exists_tangentForm_ne_zero M hT 0
  obtain ⟨k, hk⟩ := exists_norm_prime_pow_nsmul_le (r := fun i => 2 * r i) hL (fun i => by have := hr i; positivity)
    (fun (_ : Unit) i => β i (M.δ j)) (c := expConvergenceRadius p / 2 * expConvergenceRadius p) (by positivity)
  have h0 : ((p ^ k : ℕ) • fun i => β i (M.δ j)) 0 ≠ 0 := by
    rw [Pi.smul_apply, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (pow_pos (Fact.out : p.Prime).pos k).ne') hj
  let H : (Fin 1 → (Fin M.h → ℤ_[p]) → CC) → PS 0 CC := fun γ => (st_W ((p ^ k : ℕ) • fun i => γ i (M.δ j)))⁻¹ *
    onL io γ (zA p (∑ n ∈ Finset.range (p ^ k), th p (M.δ j) ^ n))
  have cH : isContinuousInForm io β r H := isContinuousInForm_mul hr' hl (isContinuousInForm_inv_expQuotient hL hr hl _ _ h0 (hk ())) (cz _)
  let hh : (Fin 1 → (Fin M.h → ℤ_[p]) → CC) → Fin M.R → PS 0 CC := fun γ i => if i = j then H γ else 0
  have ch : ∀ i, isContinuousInForm io β r fun γ => hh γ i := fun i => by
    by_cases hi : i = j
    · simpa [hh, hi] using cH
    · simpa [hh, hi] using isContinuousInForm_zero
  have cU : ∀ x : Fin M.f × Fin M.R, isContinuousInForm io β r fun γ => ∑ l, hh γ l * onL io γ (zA p (st_u M l x.1 x.2)) :=
    fun x => by simpa [hh] using isContinuousInForm_mul hr' hl cH (cz (st_u M j x.1 x.2))
  have sd : ∀ γ : Fin 1 → (Fin M.h → ℤ_[p]) → CC, M.Tan io γ w → Gen γ r →
      ‖((p ^ k : ℕ) • fun i => γ i (M.δ j)) 0‖ = ‖((p ^ k : ℕ) • fun i => β i (M.δ j)) 0‖ →
      StD (M.lf io γ w) r (hh γ) fun k i => ∑ l, hh γ l * onL io γ (zA p (st_u M l k i)) := fun γ t g e => by
    obtain ⟨a1, a2⟩ := st_V hL hr (y := (p ^ k : ℕ) • fun i => γ i (M.δ j))
      (norm_pos_iff.1 (e ▸ norm_pos_iff.2 h0)) fun i => by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        rw [e]; exact hk () 0
    refine st_mk M t g _ (fun i => ?_) ?_
    · by_cases hi : i = j
      · simp only [hh, if_pos hi]
        exact ⟨_, HLe_Le_mul hr' a2 (hle_leafRestriction_zA_one hT.1 (fun i => (t.2.2 i).2.1) hr _)⟩
      · simp only [hh, if_neg hi]
        exact ⟨0, HLe_zero⟩
    · simp only [hh, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, H]
      rw [leafModule_d_eq_exp_sub_one M t, map_sum, onL_sum]
      simp only [map_pow, onL_pow, tan_th M t]
      rw [mul_assoc, geom_sum_mul, ← expSeries_nsmul, ← X_mul_expQuotient_eq_exp_sub_one, mul_left_comm, mul_comm _⁻¹, a1, mul_one]
  obtain ⟨K, hK⟩ := hasNearComponents_uniform_of_finite (io := io) (β := β) (r := r)
    (ι := (Fin M.R × Fin M.R) ⊕ (Fin M.R ⊕ Fin M.R) ⊕ (Fin M.f × Fin M.R) ⊕ (Fin M.f × Fin M.R))
    (Sum.elim (fun x γ => onL io γ (M.T x.1 x.2)) (Sum.elim
      (Sum.elim (fun i γ => onL io γ (zA p (th p (M.δ i) - 1))) fun i γ => hh γ i)
      (Sum.elim (fun x γ => onL io γ (zA p (M.ρ x.1 x.2)))
        fun x γ => ∑ l, hh γ l * onL io γ (zA p (st_u M l x.1 x.2))))) (by
      rintro (x | (i | i) | x | x)
      · exact cf _ fun ρ hρ => M.T_hol ρ hρ _ _
      · exact cz _
      · exact ch i
      · exact cz _
      · exact cU x)
  refine ⟨K, fun ε hε => ?_⟩
  obtain ⟨η, a1, a2⟩ := hK ε hε
  have hn := norm_pos_iff.2 h0
  have hr0 := hr 0
  refine ⟨min η (min (‖((p ^ k : ℕ) • fun i => β i (M.δ j)) 0‖ / 2) (expConvergenceRadius p / 2 / r 0)), by positivity,
    fun β1 t1 hb => ?_⟩
  have g1 : Gen β1 r := fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨hr0, (hG 0).2.1, fun a ha => (hG 0).2.2 a ?_⟩
    have h1 : ‖β1 0 a - β 0 a‖ ≤ expConvergenceRadius p / 2 / r 0 := (hb 0 a).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hr0] at h1
    rw [← ha, st_norm_eq (x := β 0 a) (y := β1 0 a)]
    rw [norm_sub_rev]
    nlinarith
  have a3 := a2 β1 (fun i => (t1.2.2 i).2.1) fun i a => (hb i a).trans (min_le_left _ _)
  exact ⟨_, _, _, _, sd β hT hG rfl, sd β1 t1 g1 (st_norm_eq ((st_near (M.δ j) _ hb 0).trans_lt
      ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))))),
    fun i l => a3 (Sum.inl (i, l)), fun i => ⟨a3 (Sum.inr (Sum.inl (Sum.inl i))), a3 (Sum.inr (Sum.inl (Sum.inr i)))⟩,
    fun l i => ⟨a3 (Sum.inr (Sum.inr (Sum.inl (l, i)))), a3 (Sum.inr (Sum.inr (Sum.inr (l, i))))⟩⟩

end
end AbsoluteGrothendieck.DiscClassDeformation.ExistsDiscData
