import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.OrbitSums.LatticeLinearMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.LatticeDistributions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.PrincipalUnits

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem orb_cell_clopen {ι : Type} [Finite ι] (n : ℕ) (a : Lat p ι) : IsClopen (cell p n a) := by
  have h : cell p n a = ⋂ i, (fun x : Lat p ι => x i) ⁻¹' Metric.closedBall (a i) (InvPrimePow₂ p n) := by
    ext x
    simp [cell, Set.mem_iInter, dist_eq_norm]
  rw [h]
  exact isClopen_iInter_of_finite fun i =>
    (IsUltrametricDist.isClopen_closedBall (a i)
      (zpow_pos (by exact_mod_cast hp.out.pos) _).ne').preimage (continuous_apply i)

open Classical in
theorem orb_ind_val {ι : Type} (n : ℕ) (g : LocallyConstant (Lat p ι) ℂ_[p])
    (a : ι → ZMod (p ^ n)) (hg : IsInd p g (cell p n (orb_lift p n a))) (x : Lat p ι) :
    g x = if orb_red p n x = a then 1 else 0 := by
  by_cases h : orb_red p n x = a
  · rw [if_pos h]; exact (hg x).1 ((orb_mem_cell_iff p n a x).2 h)
  · rw [if_neg h]; exact (hg x).2 (fun hx => h ((orb_mem_cell_iff p n a x).1 hx))

theorem latticeOrbitBound_of_principalUnitSeparation (hIND : TopologicalExistenceClaim p) (hD2 : D2_Cut p) (hSEP : SeparationProperty p) : LatticeOrbitBound p := by
  intro ι _ μ b N Ψ l u κ n k₀ R f hb hbN hΨ hμb hμΨ hl hu hκ hlev hfb hfΨ hf1 hfx hk hR
  classical
  set B : Lat p ι →ₗ[ℤ_[p]] Lat p ι := b • LinearMap.id with hBdef
  have hBx : ∀ x, B x = b • x := fun x => rfl
  have hPn1 : InvPrimePow₂ p 1 < 1 := by
    simp only [InvPrimePow₂, Nat.cast_one, zpow_neg, zpow_one]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hb1 : ‖b - 1‖ < 1 := by
    have h2 : (p : ℝ) ^ (-2 : ℤ) ≤ InvPrimePow₂ p 1 := by
      have := invPrimePow_le_of_exponent_le p (show 1 ≤ 2 by norm_num)
      simpa [InvPrimePow₂] using this
    exact lt_of_le_of_lt (le_trans hb h2) hPn1
  have hB : ∀ x i, ‖B x i - x i‖ < 1 := by
    intro x i
    rw [hBx]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show b * x i - x i = (b - 1) * x i by ring, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) hb1
  have hμB : Inv p μ B := fun f' g' h => hμb f' g' (fun x => by rw [h x, hBx])
  have hfB : ∀ x, f (B x) = f x := fun x => by rw [hBx, hfb]
  choose g hg using fun a : ι → ZMod (p ^ n) =>
    hIND (Lat p ι) (cell p n (orb_lift p n a)) (orb_cell_clopen p n (orb_lift p n a))
  set F : (ι → ZMod (p ^ n)) → ℂ_[p] := fun a => f (orb_lift p n a) * μ (g a) with hFdef
  have hsum : μ f = ∑ a, F a := hD2 ι μ n f hlev g hg
  have hf_red : ∀ y, f (orb_lift p n (orb_red p n y)) = f y :=
    fun y => hlev _ _ (orb_lift_red p n y)
  have hFinv : ∀ (A : Lat p ι →ₗ[ℤ_[p]] Lat p ι) (hA : ∀ x i, ‖A x i - x i‖ < 1),
      (∀ x, f (A x) = f x) → Inv p μ A → ∀ a, F (orb_ind p n A a) = F a := by
    intro A hA hfA hμA a
    simp only [hFdef]
    congr 1
    · unfold orb_ind
      rw [hf_red, hfA]
    · symm
      apply hμA
      intro x
      rw [orb_ind_val p n (g a) a (hg a), orb_ind_val p n _ _ (hg _), ← orb_ind_red]
      by_cases hx : orb_red p n x = a <;> simp [hx, (orb_ind_inj p n A hA).eq_iff]
  set σ := orb_perm p n B hB with hσdef
  set τ := orb_perm p n Ψ hΨ with hτdef
  have hcomm : Commute σ τ := by
    show σ * τ = τ * σ
    apply Equiv.ext
    intro a
    show orb_ind p n B (orb_ind p n Ψ a) = orb_ind p n Ψ (orb_ind p n B a)
    calc orb_ind p n B (orb_ind p n Ψ a) = orb_red p n (B (Ψ (orb_lift p n a))) :=
          orb_ind_red p n B _
      _ = orb_red p n (Ψ (B (orb_lift p n a))) := by rw [hBx, hBx, map_smul]
      _ = orb_ind p n Ψ (orb_ind p n B a) := (orb_ind_red p n Ψ _).symm
  have hBpow : ∀ (s : ℕ) (y : Lat p ι), (B ^ s) y = b ^ s • y := by
    intro s
    induction s with
    | zero => intro y; simp
    | succ s ih =>
      intro y
      rw [pow_succ' B s, Module.End.mul_apply, ih, hBx, smul_smul, ← pow_succ']
  have hΨpow : ∀ (j : Fin 2) (t : ℕ) (y : Lat p ι), l j ((Ψ ^ t) y) = u j ^ t * l j y := by
    intro j t
    induction t with
    | zero => intro y; simp
    | succ t ih =>
      intro y
      rw [pow_succ' Ψ t, Module.End.mul_apply, hl, ih]
      ring
  have hfix : ∀ a, F a ≠ 0 → ∀ s t : ℕ, (σ ^ s * τ ^ t) a = a →
      p ^ (n - (k₀ + κ + N)) ∣ s ∧ p ^ (n - (k₀ + κ + N)) ∣ t := by
    intro a hFa s t hst
    have hfa : f (orb_lift p n a) ≠ 0 := left_ne_zero_of_mul hFa
    have h1 : (σ ^ s * τ ^ t) a = orb_red p n ((B ^ s) ((Ψ ^ t) (orb_lift p n a))) := by
      rw [Equiv.Perm.mul_apply, hσdef, hτdef, orb_perm_pow, orb_perm_pow]
      conv_lhs => rw [← orb_red_lift p n a]
      rw [orb_ind_iter, orb_ind_iter]
    have hcong : ∀ i, ‖(B ^ s) ((Ψ ^ t) (orb_lift p n a)) i - orb_lift p n a i‖ ≤ InvPrimePow₂ p n := by
      have : orb_red p n ((B ^ s) ((Ψ ^ t) (orb_lift p n a))) = orb_red p n (orb_lift p n a) := by
        rw [← h1, hst, orb_red_lift]
      exact (orb_red_eq_iff p n _ _).1 this
    have hunitProdClose : ∀ j, ‖b ^ s * u j ^ t - 1‖ ≤ InvPrimePow₂ p (n - k₀) := by
      intro j
      have e1 : l j ((B ^ s) ((Ψ ^ t) (orb_lift p n a)) - orb_lift p n a) =
          (b ^ s * u j ^ t - 1) * l j (orb_lift p n a) := by
        rw [map_sub, hBpow, map_smul, hΨpow, smul_eq_mul]
        ring
      have h2 : ‖l j ((B ^ s) ((Ψ ^ t) (orb_lift p n a)) - orb_lift p n a)‖ ≤ InvPrimePow₂ p n :=
        orb_form_cong p (l j) _ n (fun i => by simpa using hcong i)
      rw [e1, norm_mul] at h2
      have hlx := (hfx (orb_lift p n a) hfa).1 j
      have hpos : 0 < InvPrimePow₂ p k₀ := zpow_pos (by exact_mod_cast hp.out.pos) _
      have hsplit : InvPrimePow₂ p n = InvPrimePow₂ p (n - k₀) * InvPrimePow₂ p k₀ := by
        rw [← invPrimePow_add]
        congr 1
        omega
      rw [hsplit] at h2
      have h3 : ‖b ^ s * u j ^ t - 1‖ * InvPrimePow₂ p k₀ ≤ InvPrimePow₂ p (n - k₀) * InvPrimePow₂ p k₀ :=
        le_trans (mul_le_mul_of_nonneg_left hlx (norm_nonneg _)) h2
      exact le_of_mul_le_mul_right h3 hpos
    obtain ⟨ht, hs⟩ := hSEP b (u 0) (u 1) N κ (n - k₀) s t hb (hu 0) (hu 1) hbN hκ
      (hunitProdClose 0) (hunitProdClose 1)
    exact ⟨(pow_dvd_pow p (by omega)).trans hs, (pow_dvd_pow p (by omega)).trans ht⟩
  have hFR : ∀ a, ‖F a‖ ≤ R := by
    intro a
    simp only [hFdef]
    rw [norm_mul]
    by_cases h0 : f (orb_lift p n a) = 0
    · rw [h0, norm_zero, zero_mul]
      exact hR
    · have := (hfx _ h0).2 (g a) (hg a)
      calc ‖f (orb_lift p n a)‖ * ‖μ (g a)‖ ≤ 1 * R :=
            mul_le_mul (hf1 _) this (norm_nonneg _) zero_le_one
        _ = R := one_mul R
  have key := commutingPermOrbitSumBound_holds p (ι → ZMod (p ^ n)) σ τ n (k₀ + κ + N) F R hR hcomm
    (orb_perm_period p n B hB) (orb_perm_period p n Ψ hΨ)
    (fun a => hFinv B hB hfB hμB a) (fun a => hFinv Ψ hΨ hfΨ hμΨ a) hFR hfix
  rw [hsum]
  convert key using 1

end
end AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums
