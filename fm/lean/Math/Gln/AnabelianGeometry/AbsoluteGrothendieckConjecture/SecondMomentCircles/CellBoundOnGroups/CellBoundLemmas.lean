import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.CellBoundOnGroups.IntermediateStatements

namespace AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
open AbsoluteGrothendieck.SecondMomentDistributions Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem norm_add_small {a b : ℤ_[p]} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  apply le_antisymm
  · exact (PadicInt.nonarchimedean a b).trans (max_le le_rfl h.le)
  · have e : a = (a + b) + -b := by ring
    have := PadicInt.nonarchimedean (a + b) (-b)
    rw [← e, norm_neg] at this
    rcases le_max_iff.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (not_le.2 h)

theorem norm_gt_one {x : ℤ_[p]} (h : InvPrimePow₂ p 1 < ‖x‖) : ‖x‖ = 1 := by
  have hx : x ≠ 0 := by
    rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.2 (Pn_pos₂ p 1).le)
  rw [norm_eq_invPrimePow_valuation p x hx] at h ⊢
  rcases Nat.eq_zero_or_pos x.valuation with h0 | h0
  · rw [h0]; simp [InvPrimePow₂]
  · exact absurd h (not_lt.2 (Pn_le_Pn_of_le p h0))

theorem padicInt_dvd_of_norm_le₂ {a b : ℤ_[p]} (ha : a ≠ 0) (hab : ‖b‖ ≤ ‖a‖) : a ∣ b := by
  have ha' : (a : ℚ_[p]) ≠ 0 := fun h0 => ha (PadicInt.ext (by rw [h0]; rfl))
  have hn : ‖(b : ℚ_[p]) / a‖ ≤ 1 := by
    rw [norm_div, ← PadicInt.norm_def, ← PadicInt.norm_def]
    exact div_le_one_of_le₀ hab (norm_nonneg _)
  let c : ℤ_[p] := ⟨(b : ℚ_[p]) / a, hn⟩
  have hcoe : (c : ℚ_[p]) = (b : ℚ_[p]) / a := rfl
  refine ⟨c, PadicInt.ext ?_⟩
  rw [PadicInt.coe_mul, hcoe]
  field_simp

theorem norm_linearForm_le_invPrimePow {ι : Type} [Fintype ι] (l : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (r : Lat p ι) (k : ℕ)
    (h : ∀ i, ‖r i‖ ≤ InvPrimePow₂ p k) : ‖l r‖ ≤ InvPrimePow₂ p k := by
  classical
  rw [LinearMap.pi_apply_eq_sum_univ l r]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Pn_pos₂ p k).le fun i _ => ?_
  calc ‖r i • l (fun j => if i = j then 1 else 0)‖
        = ‖r i‖ * ‖l (fun j => if i = j then 1 else 0)‖ := by rw [smul_eq_mul, norm_mul]
    _ ≤ InvPrimePow₂ p k * 1 := mul_le_mul (h i) (PadicInt.norm_le_one (p := p) _) (norm_nonneg _)
        (Pn_pos₂ p k).le
    _ = InvPrimePow₂ p k := mul_one _

theorem poly_insert [DecidableEq ℤ_[p]] {M : Type} [AddCommGroup M] [Module ℤ_[p] M]
    (Φ : Module.End ℤ_[p] M)
    (S : Finset ℤ_[p]) (a : ℤ_[p]) (h : aeval Φ (∏ v ∈ S, (X - C v)) = 0) :
    aeval Φ (∏ v ∈ insert a S, (X - C v)) = 0 := by
  by_cases ha : a ∈ S
  · rwa [Finset.insert_eq_of_mem ha]
  · rw [Finset.prod_insert ha, map_mul, h, mul_zero]

theorem normC_nat (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  have := PadicComplex.norm_extends' p (n : ℚ_[p])
  simpa using this

theorem normC_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [normC_nat, Padic.norm_p]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem ishom_mono {V V' : Subgroup F} {lm : F → ℤ_[p]} (hlm : IsHom p V lm) (hle : V' ≤ V) :
    IsHom p V' lm :=
  ⟨hlm.1.mono hle, fun x hx y hy => hlm.2 x (hle hx) y (hle hy)⟩

theorem abelianisationChart_conj {Q : Dist p F} {V : Subgroup F} {h : ℕ} {π : F → Lat p (Fin h)}
    {μ : Dist p (Lat p (Fin h))} (hc : IsAbelianisationChart p Q V h π μ) {g x : F} (hg : g ∈ V)
    (hx : x ∈ V) : π (g * x * g⁻¹) = π x := by
  rw [hc.1 _ (V.mul_mem hg hx) _ (V.inv_mem hg), hc.1 _ hg _ hx, abelianisationChart_inv p hc hg]
  abel

end Group

end
end AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
