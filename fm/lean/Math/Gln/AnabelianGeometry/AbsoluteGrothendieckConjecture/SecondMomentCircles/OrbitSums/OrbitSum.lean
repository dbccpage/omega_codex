import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.OrbitSums

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem orb_norm_nat (k : ℕ) : ‖(k : ℂ_[p])‖ = ‖(k : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) k, norm_algebraMap']

theorem orb_norm_sum_le {α : Type} (s : Finset α) (g : α → ℂ_[p]) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖g i‖ ≤ C) : ‖∑ i ∈ s, g i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hC]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

theorem stabiliserOrbitSumBound_holds : StabiliserOrbitSumBound p := by
  intro G X _ _ _ _ f R e hR hinv hf hst
  classical
  have := Fintype.ofFinite G
  have hdec : ∑ x, f x =
      ∑ ω : MulAction.orbitRel.Quotient G X, ∑ y : MulAction.orbit G ω.out, f y := by
    exact (Fintype.sum_equiv (MulAction.selfEquivSigmaOrbits G X) f (fun s => f s.2)
      (fun _ => rfl)).trans (Fintype.sum_sigma
        (fun s : (Σ ω : MulAction.orbitRel.Quotient G X, MulAction.orbit G ω.out) => f s.2))
  have hterm : ∀ x0 : X, ∑ y : MulAction.orbit G x0, f y =
      (Fintype.card (MulAction.orbit G x0) : ℂ_[p]) * f x0 := by
    intro x0
    have : ∀ y : MulAction.orbit G x0, f y = f x0 := by
      rintro ⟨y, g, rfl⟩
      exact hinv g x0
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast hp.out.pos) e
  rw [hdec]
  apply orb_norm_sum_le p _ _ _ (by positivity)
  intro ω _
  rw [hterm, norm_mul, orb_norm_nat]
  set x0 := ω.out
  by_cases h0 : f x0 = 0
  · rw [h0, norm_zero, mul_zero]; positivity
  have hcard := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x0
  have hs := hst x0 h0
  rw [Nat.card_eq_fintype_card (α := MulAction.stabilizer G x0)] at hs
  have hG : ‖((Nat.card G : ℕ) : ℚ_[p])‖ = ‖((Fintype.card (MulAction.orbit G x0) : ℕ) : ℚ_[p])‖ *
      ‖((Fintype.card (MulAction.stabilizer G x0) : ℕ) : ℚ_[p])‖ := by
    rw [← norm_mul, ← Nat.cast_mul, hcard, Nat.card_eq_fintype_card]
  have hspos : 0 < ‖((Fintype.card (MulAction.stabilizer G x0) : ℕ) : ℚ_[p])‖ :=
    lt_of_lt_of_le (zpow_pos (by exact_mod_cast hp.out.pos) _) hs
  have ho : ‖((Fintype.card (MulAction.orbit G x0) : ℕ) : ℚ_[p])‖ ≤
      (p : ℝ) ^ e * ‖((Nat.card G : ℕ) : ℚ_[p])‖ := by
    rw [hG]
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ e * ‖((Fintype.card (MulAction.stabilizer G x0) : ℕ) : ℚ_[p])‖ := by
      have : (p : ℝ) ^ e * (p : ℝ) ^ (-(e : ℤ)) = 1 := by
        rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ hpos.ne']
      rw [← this]
      exact mul_le_mul_of_nonneg_left hs hpos.le
    nlinarith [norm_nonneg ((Fintype.card (MulAction.orbit G x0) : ℕ) : ℚ_[p])]
  calc ‖((Fintype.card (MulAction.orbit G x0) : ℕ) : ℚ_[p])‖ * ‖f x0‖
      ≤ ((p : ℝ) ^ e * ‖((Nat.card G : ℕ) : ℚ_[p])‖) * R :=
        mul_le_mul ho (hf x0) (norm_nonneg _) (by positivity)
    _ = R * (p : ℝ) ^ e * ‖((Nat.card G : ℕ) : ℚ_[p])‖ := by ring

theorem freeOrbitSumBound_holds : FreeOrbitSumBound p := by
  intro G X _ _ _ _ f R hR hinv hf hst
  have := stabiliserOrbitSumBound_holds p G X f R 0 hR hinv hf (fun x hx => by
    rw [hst x hx, Subgroup.card_bot]; simp)
  simpa using this

end
end AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums
