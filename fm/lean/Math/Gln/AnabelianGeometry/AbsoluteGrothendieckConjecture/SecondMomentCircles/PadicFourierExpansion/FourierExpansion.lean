import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PadicFourierExpansion.AdditiveCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PadicFourierExpansion.LevelsAndCells

namespace AbsoluteGrothendieck.SecondMomentDistributions.D
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime] {e : ℚ_[p] → ℂ_[p]}

theorem d_e_sum (he : IsAddCharWithIntegerKernel p e) {α : Type} (s : Finset α) (a : α → ℚ_[p]) :
    e (∑ i ∈ s, a i) = ∏ i ∈ s, e (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d_e_zero he]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, he.1, ih]

theorem d_sum_zmod (n : ℕ) (F : ℕ → ℂ_[p]) :
    ∑ d : ZMod (p ^ n), F d.val = ∑ j ∈ Finset.range (p ^ n), F j := by
  classical
  rw [← Finset.sum_image (f := F) (s := Finset.univ) (g := ZMod.val)
    (fun a _ b _ h => ZMod.val_injective _ h)]
  congr 1
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨d, rfl⟩; exact ZMod.val_lt d
  · intro hj; exact ⟨(j : ZMod (p ^ n)), ZMod.val_natCast_of_lt hj⟩

theorem d_char_sum (he : IsAddCharWithIntegerKernel p e) (n : ℕ) (z : ℤ_[p]) :
    ∑ d : ZMod (p ^ n), e ((((d.val : ℕ)) : ℚ_[p]) * ((z : ℚ_[p]) / (p : ℚ_[p]) ^ n)) =
      if ‖z‖ ≤ InvPrimePow₂ p n then ((p ^ n : ℕ) : ℂ_[p]) else 0 := by
  rw [d_sum_zmod n (fun j => e ((j : ℚ_[p]) * ((z : ℚ_[p]) / (p : ℚ_[p]) ^ n)))]
  have hp0 : (p : ℚ_[p]) ^ n ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ‖(p : ℚ_[p]) ^ n * ((z : ℚ_[p]) / (p : ℚ_[p]) ^ n)‖ ≤ 1 := by
    rw [mul_div_cancel₀ _ hp0]; exact z.2
  rw [(addCharIntegerKernelFacts_holds (p := p) e he).2.2.2.2 n _ h1]
  have hiff : ‖(z : ℚ_[p]) / (p : ℚ_[p]) ^ n‖ ≤ 1 ↔ ‖z‖ ≤ InvPrimePow₂ p n := by
    rw [norm_div, Padic.norm_p_pow, div_le_one (zpow_pos hpR _)]
    rfl
  by_cases h : ‖z‖ ≤ InvPrimePow₂ p n
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

theorem d_step (he : IsAddCharWithIntegerKernel p e) {ι : Type} [Fintype ι] {n : ℕ} (δ y : ι → ZMod (p ^ n))
    (x : Lat p ι) :
    e (-(∑ i, (((δ i).val : ℕ) : ℚ_[p]) * (((y i).val : ℕ) : ℚ_[p])) / (p : ℚ_[p]) ^ n) *
      e ((∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) / (p : ℚ_[p]) ^ n) =
    ∏ i, e ((((δ i).val : ℕ) : ℚ_[p]) *
      (((x i - d_lift y i : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n)) := by
  rw [← he.1, ← d_e_sum he]
  congr 1
  simp only [d_lift, PadicInt.coe_sub, PadicInt.coe_natCast]
  have : ∀ i, (((δ i).val : ℕ) : ℚ_[p]) *
      ((((x i : ℚ_[p])) - (((y i).val : ℕ) : ℚ_[p])) / (p : ℚ_[p]) ^ n) =
      (((δ i).val : ℕ) : ℚ_[p]) * (x i : ℚ_[p]) / (p : ℚ_[p]) ^ n -
        (((δ i).val : ℕ) : ℚ_[p]) * (((y i).val : ℕ) : ℚ_[p]) / (p : ℚ_[p]) ^ n :=
    fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_div]
  ring

theorem d_prod_char (he : IsAddCharWithIntegerKernel p e) {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (y : ι → ZMod (p ^ n)) (x : Lat p ι) :
    ∏ i, ∑ d : ZMod (p ^ n), e ((((d.val : ℕ)) : ℚ_[p]) *
      (((x i - d_lift y i : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n)) =
      if y = d_res n x then (p : ℂ_[p]) ^ (Fintype.card ι * n) else 0 := by
  simp_rw [d_char_sum he]
  by_cases hy : y = d_res n x
  · rw [if_pos hy]
    have hx : x ∈ cell p n (d_lift y) := (d_mem_cell_lift y x).2 hy.symm
    rw [Finset.prod_congr rfl (fun i _ => if_pos (hx i)), Finset.prod_const, Finset.card_univ]
    push_cast
    rw [← pow_mul, mul_comm]
  · rw [if_neg hy]
    have : ¬ ∀ i, ‖x i - d_lift y i‖ ≤ InvPrimePow₂ p n := fun h =>
      hy ((d_mem_cell_lift y x).1 h).symm
    push Not at this
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (not_le.2 hi))

theorem d_fourier_pt (he : IsAddCharWithIntegerKernel p e) {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (g : Lat p ι → ℂ_[p]) (hg : Lev p g n) (x : Lat p ι) :
    ∑ δ : ι → ZMod (p ^ n), (((p : ℂ_[p]) ^ (Fintype.card ι * n))⁻¹ *
      ∑ y : ι → ZMod (p ^ n), g (fun i => (((y i).val : ℕ) : ℤ_[p])) *
        e (-(∑ i, (((δ i).val : ℕ) : ℚ_[p]) * (((y i).val : ℕ) : ℚ_[p])) / (p : ℚ_[p]) ^ n)) *
      e ((∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) / (p : ℚ_[p]) ^ n) =
      g x := by
  set c : ℂ_[p] := (p : ℂ_[p]) ^ (Fintype.card ι * n) with hcdef
  have hc : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  calc _ = ∑ δ : ι → ZMod (p ^ n), ∑ y : ι → ZMod (p ^ n), c⁻¹ * (g (d_lift y) *
        (e (-(∑ i, (((δ i).val : ℕ) : ℚ_[p]) * (((y i).val : ℕ) : ℚ_[p])) / (p : ℚ_[p]) ^ n) *
        e ((∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) / (p : ℚ_[p]) ^ n))) := by
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [show d_lift y = fun i => (((y i).val : ℕ) : ℤ_[p]) from rfl]; ring
    _ = ∑ y : ι → ZMod (p ^ n), c⁻¹ * g (d_lift y) * ∏ i, ∑ d : ZMod (p ^ n),
          e ((((d.val : ℕ)) : ℚ_[p]) *
            (((x i - d_lift y i : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Fintype.prod_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [d_step he]; ring
    _ = ∑ y : ι → ZMod (p ^ n), c⁻¹ * g (d_lift y) * (if y = d_res n x then c else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [d_prod_char he]
    _ = c⁻¹ * g (d_lift (d_res n x)) * c := by
          rw [Finset.sum_eq_single (d_res n x)]
          · rw [if_pos rfl]
          · intro b _ hb; rw [if_neg hb, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = g x := by
          rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
          exact (hg _ _ ((d_mem_cell_lift _ x).2 rfl)).symm

theorem existsLevelCharacters_holds : ExistsLevelCharacters p := by
  intro e he ι _ n δ
  set F : Lat p ι → ℂ_[p] := fun x =>
    e ((∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) / (p : ℚ_[p]) ^ n) with hF
  have hp0 : (p : ℚ_[p]) ^ n ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlev : Lev p F n := by
    intro x y hxy
    have hsplit : (∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) / (p : ℚ_[p]) ^ n =
        (∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((y i : ℤ_[p]) : ℚ_[p])) / (p : ℚ_[p]) ^ n +
        ∑ i, (((δ i).val : ℕ) : ℚ_[p]) * (((x i - y i : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n) := by
      simp only [PadicInt.coe_sub]
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hint : ‖∑ i, (((δ i).val : ℕ) : ℚ_[p]) *
        (((x i - y i : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ n)‖ ≤ 1 := by
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro i _
      rw [norm_mul]
      apply mul_le_one₀ (by rw [← PadicInt.coe_natCast]; exact PadicInt.norm_le_one _) (norm_nonneg _)
      rw [norm_div, Padic.norm_p_pow, div_le_one (zpow_pos hpR _)]
      exact hxy i
    simp only [hF]
    rw [hsplit, he.1, (he.2 _).2 hint, mul_one]
  have hlc : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    exact ⟨cell p n x, (d_cell_clopen n x).isOpen, fun i => by simp,
      fun x' hx' => hlev x' x hx'⟩
  refine ⟨⟨F, hlc⟩, fun x => rfl, ?_, ?_⟩
  · show F 0 = 1
    simp only [hF, Pi.zero_apply, PadicInt.coe_zero, mul_zero, Finset.sum_const_zero, zero_div]
    exact d_e_zero he
  · intro x y
    show F (x + y) = F x * F y
    simp only [hF, Pi.add_apply, PadicInt.coe_add, mul_add, Finset.sum_add_distrib, add_div]
    exact he.1 _ _

theorem d_fourier_fun (he : IsAddCharWithIntegerKernel p e) {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (g : LocallyConstant (Lat p ι) ℂ_[p]) (hg : Lev p g n)
    (χ : (ι → ZMod (p ^ n)) → LocallyConstant (Lat p ι) ℂ_[p])
    (hχ : ∀ δ x, χ δ x =
      e ((∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) / (p : ℚ_[p]) ^ n)) :
    g = ∑ δ, (((p : ℂ_[p]) ^ (Fintype.card ι * n))⁻¹ *
      ∑ y : ι → ZMod (p ^ n), g (fun i => (((y i).val : ℕ) : ℤ_[p])) *
        e (-(∑ i, (((δ i).val : ℕ) : ℚ_[p]) * (((y i).val : ℕ) : ℚ_[p])) / (p : ℚ_[p]) ^ n)) •
      χ δ := by
  ext x
  rw [d_sum_apply]
  simp only [LocallyConstant.smul_apply, smul_eq_mul, hχ]
  exact (d_fourier_pt he n g hg x).symm

theorem levelFourierExpansion_holds : LevelFourierExpansion p := by
  intro e he ι _ _ μ n g hg χ hχ
  conv_lhs => rw [d_fourier_fun he n g hg χ hχ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [map_smul, smul_eq_mul]

theorem d_norm_p_C : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

theorem fourierBoundCellRestriction_holds : FourierBoundCellRestriction p := by
  intro ι _ μ B N a g hg hμ ψ hψ0 hψ
  classical
  obtain ⟨e, he⟩ := d_D1_thm (p := p)
  have hB : 0 ≤ B := by
    have := hμ 1 rfl (fun x y => (mul_one 1).symm)
    exact (norm_nonneg _).trans this
  choose χ hχ using fun δ : ι → ZMod (p ^ N) => existsLevelCharacters_holds (p := p) e he ι N δ
  have hgN : Lev p g N := d_ind_cell_lev hg
  rw [base_res_apply]
  conv_lhs => rw [d_fourier_fun he N g hgN χ (fun δ => (hχ δ).1)]
  rw [Finset.sum_mul, map_sum]
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro δ _
  rw [smul_mul_assoc, map_smul, smul_eq_mul, norm_mul, norm_mul]
  have h1 : ‖(((p : ℂ_[p]) ^ (Fintype.card ι * N))⁻¹)‖ = (p : ℝ) ^ (Fintype.card ι * N) := by
    rw [norm_inv, norm_pow, d_norm_p_C, inv_pow, inv_inv]
  have h2 : ‖∑ y : ι → ZMod (p ^ N), g (fun i => (((y i).val : ℕ) : ℤ_[p])) *
      e (-(∑ i, (((δ i).val : ℕ) : ℚ_[p]) * (((y i).val : ℕ) : ℚ_[p])) / (p : ℚ_[p]) ^ N)‖ ≤ 1 := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro y _
    rw [norm_mul, d_e_norm he, mul_one]
    exact d_ind_norm_le hg _
  have h3 : ‖μ (χ δ * ψ)‖ ≤ B := by
    apply hμ
    · rw [LocallyConstant.mul_apply, (hχ δ).2.1, hψ0, one_mul]
    · intro x y
      rw [LocallyConstant.mul_apply, LocallyConstant.mul_apply, LocallyConstant.mul_apply,
        (hχ δ).2.2, hψ]
      ring
  rw [h1]
  calc (p : ℝ) ^ (Fintype.card ι * N) * _ * ‖μ (χ δ * ψ)‖ ≤
        (p : ℝ) ^ (Fintype.card ι * N) * 1 * B := by
        gcongr
    _ = _ := by ring

end
end AbsoluteGrothendieck.SecondMomentDistributions.D
