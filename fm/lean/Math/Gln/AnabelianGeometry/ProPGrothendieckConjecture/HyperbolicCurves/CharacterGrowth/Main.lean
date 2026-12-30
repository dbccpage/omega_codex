import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.DeterminantVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.Growth

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open PowerSeries Filter ProPGrothendieck.SeriesGrowthTranscendence
section
variable {p h : ℕ} {C : Type} [NormedField C] [IsUltrametricDist C] [CharZero C] [Algebra SeriesGrowthTranscendence.Ab C]

theorem exists_sy_eq_mul_sub_mul {R : Type} [CommRing R] (i j : Ix h) (a b : R) : ∃ v : Ix h → R, ∀ u, sy u v = u i * a - u j * b := by
  have e : ∀ (i : Ix h) (a : R), ∃ v : Ix h → R, ∀ u, sy u v = u i * a := by
    rintro (i | i) a
    · exact ⟨Pi.single (.inr i) a, fun u => by simp [sy, Pi.single_apply]⟩
    · exact ⟨Pi.single (.inl i) (-a), fun u => by simp [sy, Pi.single_apply]⟩
  obtain ⟨v, hv⟩ := e i a
  obtain ⟨w, hw⟩ := e j b
  exact ⟨v - w, fun u => by rw [← hv, ← hw, symplectic_eq_dotProduct_pairingDual, symplectic_eq_dotProduct_pairingDual, symplectic_eq_dotProduct_pairingDual, map_sub, dotProduct_sub]⟩

omit [IsUltrametricDist C] [CharZero C] in
theorem monomialCharacter_nsmul (b : Ix h → ℕ) (ζ : Ix h → SeriesGrowthTranscendence.Ab) (k : ℕ) : monomialCharacter C (k • b) ζ = monomialCharacter C b ζ ^ k := by
  induction k with
  | zero => simp [monomialCharacter]
  | succ k ih => rw [succ_nsmul, monomialCharacter_add, ih, pow_succ]

theorem growth_one_monomialCharacter_smul_exp (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) {α : Ix h → C} (hα : ‖α‖ ≤ 1) (n : ℕ) (b : Ix h → ℕ) {β u : C}
    (hβ : ‖β‖ ≤ 1) (hu : u = ∑ i, (b i : C) * α i + (p : C) ^ (n + 2) * β) : GermsBoundedOnDisc p α 1 n 1 fun ζ => monomialCharacter C b ζ • ex u := by
  intro a k
  have e : tr p α n a ((fun ζ => monomialCharacter C b ζ • ex u) ^ k) = ex ((p : C) ^ (n + 2) * β) ^ k * tr p α n (a + k • b) 1 := by
    rw [tr_eq_expSeries_mul_sum hp, tr_eq_expSeries_mul_sum hp, expSeries_pow, ← mul_assoc, ← expSeries_add₂]
    simp only [Pi.pow_apply, smul_pow, monomialCharacter_add, monomialCharacter_nsmul, expSeries_pow, smul_smul, Pi.one_apply]
    rw [← Finset.sum_smul, ← Finset.sum_smul, mul_smul_comm, mul_smul_comm, mul_one, ← expSeries_add₂, hu]
    congr 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  rw [e, mul_comm (1 : ℝ)]
  exact series_bounded_mul (by positivity) (series_bounded_pow (by positivity) (bd_ex_q hp hn n hβ) k) (bounded_tr_one hp hn hα n _)

theorem exists_growth_prod_sub_one (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) {α : Ix h → C} (hα : ‖α‖ ≤ 1) (n : ℕ) {ι : Type} (s : Finset ι)
    (W : ι → (Ix h → SeriesGrowthTranscendence.Ab) → C⟦X⟧) (hW : ∀ l, GermsBoundedOnDisc p α 1 n 1 (W l)) : ∃ L, GermsBoundedOnDisc p α L n 1 (∏ l ∈ s, (W l - 1)) := by
  have g := (growthClosure_holds p h C hp hn α n hα).2
  have o : GermsBoundedOnDisc p α 1 n 1 1 := fun a k => by simpa using bounded_tr_one hp hn hα n a
  refine Finset.prod_induction _ (fun F => ∃ L, GermsBoundedOnDisc p α L n 1 F) ?_ ⟨1, o⟩ fun l _ => ?_
  · rintro F F' ⟨L, x⟩ ⟨L', x'⟩
    obtain ⟨L₀, z, -⟩ := (g _ _ _ zero_le_one x).2.2.2 _ _ _ zero_le_one x'
    exact ⟨L₀, by simpa using z⟩
  · obtain ⟨L₀, -, z⟩ := (g _ _ _ zero_le_one (hW l)).2.2.2 _ _ _ zero_le_one o
    exact ⟨L₀, by simpa using z⟩
end

theorem tendsto_rpow_div_rpow_zero {p : ℕ} (hp : 1 < p) (c : ℝ) {θ : ℝ} (hθ : θ < 1) :
    Tendsto (fun n : ℕ => c * (p : ℝ) ^ (n * θ) * 1 * 1 / (p : ℝ) ^ (n * 1)) atTop (nhds 0) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ) ^ θ / p) (by positivity)
    ((div_lt_one hp0).2 (by simpa using Real.rpow_lt_rpow_of_exponent_lt hp1 hθ))).const_mul c
  rw [mul_zero] at hl
  refine hl.congr fun n => ?_
  rw [mul_comm (n : ℝ), Real.rpow_mul_natCast hp0.le, div_pow]
  ring

theorem exists_sum_eq_sum_appr_add_pow_mul {p h : ℕ} [Fact p.Prime] {α : Ix h → ℂ_[p]} (hα : ‖α‖ ≤ 1) (x : Ix h → ℤ_[p]) (m : ℕ) :
    ∃ β : ℂ_[p], ‖β‖ ≤ 1 ∧ ∑ i, zC p (x i) * α i = ∑ i, (((x i).appr m : ℕ) : ℂ_[p]) * α i + (p : ℂ_[p]) ^ m * β := by
  choose γ hγ using fun i => Ideal.mem_span_singleton.1 (PadicInt.appr_spec m (x i))
  refine ⟨∑ i, zC p (γ i) * α i, ?_, ?_⟩
  · have := norm_sum_mul_le_ultrametric Finset.univ (fun i => zC p (γ i) * α i) (w := 1) (M := 1) zero_le_one zero_le_one fun i _ => by
      rw [mul_one, norm_mul]
      refine mul_le_one₀ ?_ (norm_nonneg _) ((norm_le_pi_norm α i).trans hα)
      exact (norm_algebraMap' ℂ_[p] (γ i : ℚ_[p])).trans_le (γ i).2
    simpa using this
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg (zC p) (hγ i)
    rw [map_sub, map_mul, map_pow, map_natCast, map_natCast] at this
    linear_combination α i * this

theorem charGrowth_holds : RowVanishingOffWalls := by
  intro p h s _ _ α y Φ θ c F n _ hα hθ R hw H
  have hp : p.Prime := Fact.out
  have hn : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  have h1T : ∀ m, (1 : Ix h → SeriesGrowthTranscendence.Ab) ∈ PrimePowerTorsionTuples p m := fun m i => by simp
  have key : ∀ i j, α i ≠ 0 → F i j 1 = 0 := by
    intro i j hi
    let u : Fin s → ℂ_[p] := fun l => ∑ i, zC p (n l i) * α i
    let W : ℕ → Fin s → (Ix h → SeriesGrowthTranscendence.Ab) → ℂ_[p]⟦X⟧ := fun m l ζ => monomialCharacter ℂ_[p] (fun i => (n l i).appr (m + 2)) ζ • ex (u l)
    let G : ℕ → (Ix h → SeriesGrowthTranscendence.Ab) → ℂ_[p]⟦X⟧ := fun m => F i j * (dd α · i) * ∏ l, (W m l - 1)
    have c0 : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p (m + 2), constantCoeff (G m ζ) = 0 := by
      intro m ζ hζ
      simp only [G, Pi.mul_apply, Finset.prod_apply, map_mul, map_prod]
      by_cases hb : ∀ l, ∏ i, ζ i ^ (n l i).appr (m + 2) ≠ 1
      · refine mul_eq_zero_of_left ?_ _
        obtain ⟨v, hv⟩ := exists_sy_eq_mul_sub_mul i j (algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] (ζ j) - 1) (algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] (ζ i) - 1)
        have t := R.tor _ ζ hζ i v (H _ ζ hζ hb v (by rw [hv]; ring))
        have a := congrArg (coeff 0) (R.alt _ ζ hζ i i)
        rw [map_neg] at a
        rw [hv] at t
        rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_zero_dd]
        linear_combination (algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] (ζ j) - 1) / 2 * a - t
      · push Not at hb
        obtain ⟨l, hl⟩ := hb
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ l) ?_)
        simp only [W, monomialCharacter, hl, map_one, one_smul, Pi.sub_apply, Pi.one_apply, map_sub]
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_expSeries₂]
        simp
    have g1 : ∀ m, G m 1 = F i j 1 * dd α 1 i * ∏ l, (ex (u l) - 1) := fun m => by
      simp [G, W, monomialCharacter, Finset.prod_apply]
    let Q : ℂ_[p]⟦X⟧ → ℂ_[p]⟦X⟧ := fun f => PowerSeries.mk fun k => coeff (k + 1) f
    have hQ : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p (m + 2), G m ζ = X ^ 1 * Q (G m ζ) := fun m ζ hζ => by
      have := eq_X_mul_shift_add_const (G m ζ)
      rwa [c0 m ζ hζ, map_zero, add_zero, ← pow_one X] at this
    have hB : ∀ m : ℕ, Bd (p ^ 2 : ℝ)⁻¹ (c * (p : ℝ) ^ (m * θ) * 1 * 1 / (p : ℝ) ^ (m * 1)) (Q (G 0 1)) := by
      intro m
      have g := growthClosure_holds p h ℂ_[p] hp hn α m hα
      have h0 := det_gr_nonneg (R.gr i j m)
      obtain ⟨L, x⟩ := exists_growth_prod_sub_one hp hn hα m Finset.univ (W m) fun l => by
        obtain ⟨β, hβ, e⟩ := exists_sum_eq_sum_appr_add_pow_mul hα (n l) (m + 2)
        exact growth_one_monomialCharacter_smul_exp hp hn hα m _ hβ e
      obtain ⟨L₁, x₁, -⟩ := (g.2 _ _ _ h0 (R.gr i j m)).2.2.2 _ _ _ zero_le_one (g.1 i)
      obtain ⟨L₂, x₂, -⟩ := (g.2 _ _ _ (by positivity) x₁).2.2.2 _ _ _ zero_le_one x
      have z := (g.2 _ _ _ (by positivity) x₂).2.2.1 1 (fun ζ => Q (G m ζ)) (hQ m)
      have := (g.2 _ _ _ (by positivity) z).1 1 (h1T _)
      rwa [g1, ← g1 0] at this
    have hG0 : Q (G 0 1) = 0 := by
      ext k
      have := ge_of_tendsto' (tendsto_rpow_div_rpow_zero hp.one_lt c hθ) fun m => hB m k
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have h2 : (0 : ℝ) < ((p ^ 2 : ℝ)⁻¹) ^ k := by positivity
      have := nonpos_of_mul_nonpos_left this h2
      simpa using this
    have z := hQ 0 1 (h1T _)
    rw [hG0, mul_zero, g1] at z
    have hx : ∏ l, (ex (u l) - 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ h0 => hw l (show u l = 0 by
      have := congrArg (coeff 1) h0
      simpa [coeff_expSeries₂, coeff_one] using this)
    exact (mul_eq_zero.1 ((mul_eq_zero.1 z).resolve_right hx)).resolve_right (dd_one_ne_zero hi)
  have hj : ∀ i j, α i ≠ 0 → α i * y j = α j * y i := fun i j hi => by
    rw [← sub_eq_zero, ← (R.one i j).2, key i j hi, map_zero]
  intro i j
  by_cases hi : α i = 0
  · by_cases hk : α j = 0
    · rw [hi, hk, zero_mul, zero_mul]
    · exact (hj j i hk).symm
  · exact hj i j hi
end ProPGrothendieck.HyperbolicCurves
