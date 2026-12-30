import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.WhittakerTranslate
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.CoefficientDecay
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
open Cv
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
open B2 Filter Topology
theorem cnt (I : Finset (Fin (k + 1))) : I.card.choose 2 + (Finset.univ.filter fun x : Fin (k + 1) × Fin (k + 1) => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I).card = ∑ i ∈ I, (k - i) := by
  have e1 : (Finset.univ.filter fun x : Fin (k + 1) × Fin (k + 1) => x.1 < x.2 ∧ x.1 ∈ I).card = ∑ i ∈ I, (k - i) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := I) (fun x hx => by simp at hx; exact hx.2)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : k - i = (Finset.Ioi i).card := by simp
    rw [this]
    refine Finset.card_nbij' Prod.snd (fun j => (i, j)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h; simp at h ⊢; exact h.2 ▸ h.1.1
    · intro j h; simp at h ⊢; exact ⟨h, hi⟩
    · rintro ⟨a, b⟩ h; simp at h ⊢; exact h.2.symm
    · intro j h; rfl
  rw [← e1, ← Finset.card_filter_add_card_filter_not (fun x : Fin (k + 1) × Fin (k + 1) => x.2 ∈ I) (s := Finset.univ.filter fun x => x.1 < x.2 ∧ x.1 ∈ I),
    ← Finset.card_product_filter_lt]
  congr 2
  · ext x; simp; tauto
  · ext x; simp; tauto

theorem loc_zero {x : P ka K} (p : WhittakerTranslatePremises) {π : Kˣ} {ψ : AddChar K Om} (hF : Lo.Fr x.1 π ψ) (G : GL (Fin (k + 1)) K → Om) (h1 : Lo.IsLeftWhittakerEquivariant ψ G) (h2 : Lo.IsRightIntegralInvariant₄ x.1 G)
    (io : Om →+* ℂ) (b : Om) (hb : (Nat.card (Lo.κ x.1) : ℝ) ^ (k + 1) ≤ ‖io b‖ ^ 2) (h3 : ∀ a, a (Fin.last k) < 0 → G (Lo.pw π a) = 0)
    (h4 : ∀ a, 0 ≤ a (Fin.last k) → ∑ j ∈ Finset.range (k + 1 + 1), (b⁻¹ ^ j * ((-1) ^ j * (Nat.card (Lo.κ x.1) : Om) ^ j.choose 2)) * Lo.LocalHeckeOperator₄ x.1 π j G (Lo.pw π a) = 0)
    (h5 : ∀ c, Tendsto (fun m : ℕ => ‖io (G (Lo.pw π (Pi.single 0 (m : ℤ)) * c))‖ ^ 2 * ((Nat.card (Lo.κ x.1) : ℝ) ^ k / Nat.card (Lo.κ x.1)) ^ m) atTop (𝓝 0)) (c) : G c = 0 := by
  have := hF.1
  have hP := p.pi K x.1 π Om ψ k hF G h1 h2
  have hQ : 0 < Nat.card (Lo.κ x.1) := Nat.card_pos
  generalize Nat.card (Lo.κ x.1) = Q at *
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hb0 : io b ≠ 0 := by
    intro e; rw [e] at hb; simp at hb; exact absurd hb (not_le.2 (by positivity))
  let w : Fin (k + 1) → ℂ := fun i => (Q : ℂ) ^ (k - i) / io b
  have hw : ∀ i, w i ≠ 0 := fun i => div_ne_zero (pow_ne_zero _ (by exact_mod_cast hQ.ne')) hb0
  have key := u_zero (fun a => io (G (Lo.pw π a)) * ∏ i, w i ^ a i) (fun a ha => by simp [(hP a).1 ha]) ?_ ?_
  · obtain ⟨n, a, h, hh, hn, rfl⟩ := (p.iw K x.1 π Om ψ (k + 1) hF c).1
    rw [h2 _ _ hh, h1 _ _ hn]
    refine mul_eq_zero_of_right _ ?_
    by_cases ha : Antitone a
    · rcases lt_or_ge (a (Fin.last k)) 0 with e | e
      · exact h3 a e
      · have := (mul_eq_zero.1 (key a ha e)).resolve_right (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hw i))
        simpa using this
    · exact (hP a).1 ha
  · intro a ha hl
    have := congrArg (fun z => io z * ∏ i, w i ^ a i) (h4 a hl)
    simp only [(hP a).2 ha, map_zero, zero_mul, map_sum, Finset.mul_sum, Finset.sum_mul] at this
    rw [wS, Finset.filter_true_of_mem (fun _ _ => Nat.zero_le _), Finset.sum_powerset, Finset.card_fin, ← this]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun I hI => ?_
    obtain rfl := (Finset.mem_powersetCard.1 hI).2
    have e : ∏ i, w i ^ (a + fun j => if j ∈ I then 1 else 0 : Fin (k + 1) → ℤ) i = (∏ i, w i ^ a i) * ((Q : ℂ) ^ (∑ i ∈ I, (k - i)) / io b ^ I.card) := by
      simp only [Pi.add_apply, zpow_add₀ (hw _), Finset.prod_mul_distrib]
      congr 1
      have : ∀ i, w i ^ (if i ∈ I then 1 else 0 : ℤ) = if i ∈ I then w i else 1 := fun i => by split_ifs <;> simp
      simp only [this, Finset.prod_ite_mem, Finset.univ_inter, w, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    rw [e, ← cnt]
    simp only [map_mul, map_pow, map_inv₀, map_neg, map_one, map_natCast]
    ring
  · intro a
    have e : ∀ m : ℕ, ∏ i, w i ^ (Pi.single 0 (m : ℤ) + a : Fin (k + 1) → ℤ) i = w 0 ^ m * ∏ i, w i ^ a i := by
      intro m
      simp only [Pi.add_apply, zpow_add₀ (hw _), Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]; simp
    simp only [e, ← mul_assoc, diagonalPow_add]
    rw [← zero_mul (∏ i, w i ^ a i)]
    refine Tendsto.mul_const _ ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have t := (h5 (Lo.pw π a)).sqrt
    rw [Real.sqrt_zero] at t
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => Real.le_sqrt_of_sq_le ?_) t
    rw [norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm m 2, pow_mul]
    gcongr
    simp only [w, norm_div, norm_pow, Complex.norm_natCast, Fin.val_zero, Nat.sub_zero, div_pow]
    rw [div_le_div_iff₀ (by positivity) hQ']
    calc _ = (Q : ℝ) ^ k * Q ^ (k + 1) := by ring
      _ ≤ _ := by gcongr
end PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
