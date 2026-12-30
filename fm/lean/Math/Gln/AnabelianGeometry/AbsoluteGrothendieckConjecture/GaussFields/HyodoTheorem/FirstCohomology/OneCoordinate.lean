import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.Coboundaries

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem exists_coboundary_of_vanish_on_subgroup [CharZero CC] (S : gaussFieldSetting p CC) {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
    {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (hK : isKummerData S ε r κ) (m0 : ℕ)
    (c : isometricAutFixing S.FF → CC) (hc : ∀ σ τ, c (σ * τ) = σ.1 (c τ) + c σ)
    (hc0 : ∀ σ ∈ kummerCongruenceSubgroup S κ m0, c σ = 0) : ∃ x : CC, ∀ σ, c σ = σ.1 x - x := by
  classical
  have : NeZero (p ^ m0) := ⟨(pow_pos (Fact.out : p.Prime).pos m0).ne'⟩
  let q : isometricAutFixing S.FF → (Fin S.g → ZMod (p ^ m0)) := fun σ j => PadicInt.toZModPow m0 (κ j σ)
  have hqmul : ∀ σ τ, q (σ * τ) = q σ + q τ := by
    intro σ τ; funext j; simp only [q, Pi.add_apply, isKummerData_kappa_mul S hK, map_add]
  have hqinv : ∀ σ, q σ⁻¹ = -q σ := by
    intro σ; funext j; simp only [q, Pi.neg_apply, isKummerData_kappa_inv S hK, map_neg]
  have hcos : ∀ σ τ, q σ = q τ → c σ = c τ := by
    intro σ τ h
    have hm : σ⁻¹ * τ ∈ kummerCongruenceSubgroup S κ m0 := by
      intro j
      have := congrFun (hqmul σ⁻¹ τ) j
      rw [hqinv, h] at this
      simpa [q] using this
    have e := hc σ (σ⁻¹ * τ)
    rw [mul_inv_cancel_left, hc0 _ hm, map_zero, zero_add] at e
    exact e.symm
  let A : Finset (Fin S.g → ZMod (p ^ m0)) := Finset.univ.filter fun a => ∃ σ, q σ = a
  have hA : ∀ a, a ∈ A ↔ ∃ σ, q σ = a := by intro a; simp [A]
  have hrep : ∀ a, ∃ σ, a ∈ A → q σ = a := by
    intro a
    by_cases ha : a ∈ A
    · obtain ⟨σ, hσ⟩ := (hA a).1 ha; exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h => absurd h ha⟩
  choose rep hrep using hrep
  set Sm : CC := ∑ a ∈ A, c (rep a) with hSm
  have hn : (A.card : CC) ≠ 0 := by
    have : 0 < A.card := Finset.card_pos.2 ⟨q 1, (hA _).2 ⟨1, rfl⟩⟩
    exact_mod_cast this.ne'
  refine ⟨-Sm / A.card, fun σ => ?_⟩
  have hshift : ∑ a ∈ A, c (σ * rep a) = Sm := by
    rw [hSm]
    refine Finset.sum_nbij' (fun a => q σ + a) (fun a => a - q σ) (fun a ha => ?_) (fun a ha => ?_)
      (fun a _ => by simp) (fun a _ => by simp) (fun a ha => ?_)
    · obtain ⟨τ, hτ⟩ := (hA a).1 ha
      exact (hA _).2 ⟨σ * τ, by rw [hqmul, hτ]⟩
    · obtain ⟨τ, hτ⟩ := (hA a).1 ha
      exact (hA _).2 ⟨σ⁻¹ * τ, by rw [hqmul, hqinv, hτ]; ring⟩
    · apply hcos
      have h1 := hrep a ha
      have h2 := hrep (q σ + a) ((hA _).2 ⟨σ * rep a, by rw [hqmul, h1]⟩)
      rw [hqmul, h1, h2]
  have hsum : ∑ a ∈ A, c (σ * rep a) = σ.1 Sm + (A.card : CC) * c σ := by
    rw [hSm, map_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hc]; push_cast; ring
  rw [hshift] at hsum
  have hσn : σ.1 (A.card : CC) = A.card := isometricAutFixing_nat σ _
  rw [map_div₀, map_neg, hσn]
  field_simp
  linear_combination -hsum


section asm

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem kummerCongruenceSubgroup_conj [CharZero CC] (S : gaussFieldSetting p CC) {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
    {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (hK : isKummerData S ε r κ) (m0 : ℕ)
    (g σ : isometricAutFixing S.FF) (i : Fin S.g) : κ i (g⁻¹ * σ * g) = κ i σ := by
  rw [isKummerData_kappa_mul S hK, isKummerData_kappa_mul S hK, isKummerData_kappa_inv S hK]; ring

theorem cocycle_coeff_fixed_descent [CharZero CC] (S : gaussFieldSetting p CC) {ε : ℕ → CC}
    {r : Fin S.g → ℕ → CC} {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (hK : isKummerData S ε r κ)
    (m0 : ℕ) (hUq : kummerCoeffUniqueAt S m0) (β : Fin S.g → CC) (c : isometricAutFixing S.FF → CC)
    (hc : ∀ σ τ, c (σ * τ) = σ.1 (c τ) + c σ)
    (hcG : ∀ σ ∈ kummerCongruenceSubgroup S κ m0, c σ = ∑ j, β j * S.zp (κ j σ))
    (hβ : ∀ j, ∀ σ ∈ kummerCongruenceSubgroup S κ m0, σ.1 (β j) = β j) (g : isometricAutFixing S.FF) (j : Fin S.g) :
    g.1 (β j) = β j := by
  have hconj : ∀ σ ∈ kummerCongruenceSubgroup S κ m0, g⁻¹ * σ * g ∈ kummerCongruenceSubgroup S κ m0 := by
    intro σ hσ i
    rw [kummerCongruenceSubgroup_conj S hK m0]; exact hσ i
  have h := hUq ε r κ hK (fun j => g.1 (β j) - β j) (c g) (fun j σ hσ => ?_) (fun ρ hρ => ?_) j
  · exact sub_eq_zero.1 h
  · have e : σ.1 (g.1 (β j)) = g.1 ((g⁻¹ * σ * g).1 (β j)) := by
      rw [← isometricAutFixing_mul_apply, ← isometricAutFixing_mul_apply]; congr 1; group
    rw [map_sub, e, hβ j _ (hconj σ hσ), hβ j σ hσ]
  · have hσ := hconj ρ hρ
    have e1 := hc ρ g
    have e2 := hc g (g⁻¹ * ρ * g)
    have e3 : g * (g⁻¹ * ρ * g) = ρ * g := by group
    rw [e3] at e2
    rw [hcG _ hσ, hcG ρ hρ] at *
    have e4 : g.1 (∑ j, β j * S.zp (κ j (g⁻¹ * ρ * g))) =
        ∑ j, g.1 (β j) * S.zp (κ j ρ) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, isometricAutFixing_apply_zp, kummerCongruenceSubgroup_conj S hK m0]
    rw [e4] at e2
    have e5 : ∑ j, (g.1 (β j) - β j) * S.zp (κ j ρ) =
        ∑ j, g.1 (β j) * S.zp (κ j ρ) - ∑ j, β j * S.zp (κ j ρ) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [e5]
    linear_combination e1 - e2

end asm

theorem cocycleSplittingOneCoordOfInputs_thm : cocycleSplittingOneCoordOfInputs.{u} := by
  intro p _ CC _ _ _ _ _ S m0 C hC hGoo hyp86 hGa hUq hAx
  intro ε r κ hK b t ht hbt hbc hb
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨x0, hx0, hbx0⟩ := hGoo ε r κ hK b t ht (fun σ _ => hbt σ) hbc hb
  have hb1t : ∀ σ : isometricAutFixing S.FF, ‖b σ - (σ.1 x0 - x0)‖ ≤ (p : ℝ) * t := by
    intro σ
    have ht' : t ≤ (p : ℝ) * t := by nlinarith
    exact norm_sub_le_of_le_of_le_ultrametric ((hbt σ).trans ht')
      (norm_sub_le_of_le_of_le_ultrametric (by rw [isometricAutFixing_norm]; exact hx0) hx0)
  have hb1c := isKrullContinuous_sub hbc (isKrullContinuous_cob S x0)
  have hb1 : ∀ σ τ : isometricAutFixing S.FF, b (σ * τ) - ((σ * τ).1 x0 - x0) =
      σ.1 (b τ - (τ.1 x0 - x0)) + (b σ - (σ.1 x0 - x0)) := by
    intro σ τ; rw [hb σ τ, map_sub, isometricAutFixing_mul_apply, map_sub]; ring
  have hb1G : ∀ σ ∈ kummerKernel S κ, b σ - (σ.1 x0 - x0) = 0 := fun σ hσ => by
    rw [hbx0 σ hσ, sub_self]
  obtain ⟨β, x1, hβ, hx1, hGa'⟩ := hGa ε r κ hK (fun σ => b σ - (σ.1 x0 - x0)) ((p : ℝ) * t)
    (by positivity) hb1t hb1c hb1 hb1G
  set c : isometricAutFixing S.FF → CC := fun σ => b σ - (σ.1 x0 - x0) - (σ.1 x1 - x1) with hcdef
  have hc : ∀ σ τ, c (σ * τ) = σ.1 (c τ) + c σ := by
    intro σ τ; simp only [hcdef]; rw [hb1 σ τ]; simp only [map_sub, isometricAutFixing_mul_apply]; ring
  have hcG : ∀ σ ∈ kummerCongruenceSubgroup S κ m0, c σ = ∑ j, β j * S.zp (κ j σ) := by
    intro σ hσ; simp only [hcdef]; rw [hGa' σ hσ]; ring
  have hfix := cocycle_coeff_fixed_descent S hK m0 hUq β c hc hcG (fun j => (hβ j).1)
  have hβF : ∀ j, β j ∈ S.FF := by
    intro j
    obtain ⟨x'', hx''F, hx''⟩ := hAx (β j) 0 (fun σ => by rw [hfix σ j, sub_self, norm_zero])
    rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at hx''
    rw [hx'']; exact hx''F
  set c2 : isometricAutFixing S.FF → CC := fun σ => c σ - ∑ j, β j * S.zp (κ j σ) with hyp377
  have hc2 : ∀ σ τ, c2 (σ * τ) = σ.1 (c2 τ) + c2 σ := by
    intro σ τ
    simp only [hyp377]
    have this : ∀ j, β j * S.zp (κ j (σ * τ)) =
        σ.1 (β j * S.zp (κ j τ)) + β j * S.zp (κ j σ) := by
      intro j
      rw [isKummerData_kappa_mul S hK, map_mul, hfix σ j, isometricAutFixing_apply_zp, map_add]; ring
    have e1 : σ.1 (c τ - ∑ j, β j * S.zp (κ j τ)) =
        σ.1 (c τ) - ∑ j, σ.1 (β j * S.zp (κ j τ)) := by rw [map_sub, map_sum]
    rw [e1, hc σ τ, Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib]
    ring
  have hc20 : ∀ σ ∈ kummerCongruenceSubgroup S κ m0, c2 σ = 0 := fun σ hσ => by
    simp only [hyp377]; rw [hcG σ hσ, sub_self]
  obtain ⟨x2, hx2⟩ := exists_coboundary_of_vanish_on_subgroup S hK m0 c2 hc2 hc20
  set X : CC := x0 + x1 + x2 with hX
  have hbX : ∀ σ : isometricAutFixing S.FF, b σ = ∑ j, β j * S.zp (κ j σ) + (σ.1 X - X) := by
    intro σ
    have := hx2 σ
    simp only [hyp377, hcdef] at this
    rw [hX, map_add, map_add]
    linear_combination this
  have hpC : (p : ℝ) ^ (C + 1) = (p : ℝ) ^ C * p := by
    rw [Real.rpow_add hp0, Real.rpow_one]
  have hpC3 : (p : ℝ) ^ (C + 3) = (p : ℝ) ^ C * (p : ℝ) ^ 3 := by
    rw [Real.rpow_add hp0, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpC1 : (1 : ℝ) ≤ (p : ℝ) ^ C := Real.one_le_rpow hp1.le hC
  have hβb : ∀ j, ‖β j‖ ≤ (p : ℝ) ^ (C + 1) * t := by
    intro j; rw [hpC]; have := (hβ j).2; linarith [this, show (p : ℝ) ^ C * ((p : ℝ) * t) = (p : ℝ) ^ C * p * t by ring]
  have ht1 : t ≤ (p : ℝ) ^ (C + 1) * t := by
    rw [hpC]; nlinarith [mul_le_mul_of_nonneg_right hpC1 ht, hp1.le]
  have hdX : ∀ σ : isometricAutFixing S.FF, ‖σ.1 X - X‖ ≤ (p : ℝ) ^ (C + 1) * t := by
    intro σ
    have e : σ.1 X - X = b σ - ∑ j, β j * S.zp (κ j σ) := by rw [hbX σ]; ring
    rw [e]
    refine norm_sub_le_of_le_of_le_ultrametric ((hbt σ).trans ht1) (norm_sum_le_of_forall_le_ultrametric₂ _ _ (by positivity) fun j _ => ?_)
    exact norm_mul_le_of_le_of_le_one₂ (hβb j) (gaussFieldSetting_norm_zp_le_one S _) (by positivity)
  obtain ⟨x'', hx''F, hx''⟩ := hAx X _ hdX
  refine ⟨β, X - x'', fun j => ⟨hβF j, ?_⟩, ?_, fun σ => ?_⟩
  · refine (hβb j).trans ?_
    rw [hpC, hpC3]
    have : (p : ℝ) ≤ (p : ℝ) ^ 3 := by nlinarith
    have h0 : 0 ≤ (p : ℝ) ^ C := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h0]
  · refine hx''.trans (le_of_eq ?_)
    rw [hpC, hpC3]; ring
  · rw [hbX σ, map_sub, isometricAutFixing_fix σ hx''F]; ring

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
