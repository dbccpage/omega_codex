import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.NearIdentityAutomorphisms.FiniteExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.NearIdentityAutomorphisms.GaussFieldEmbedding

noncomputable section

namespace AbsoluteGrothendieck.W80.NearIdentityAutomorphisms

open Polynomial AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC]

theorem surjective_of_near_identity_half (L : Subfield CC) (hL : IsClosed (L : Set CC)) (φ : L →+* L)
    (h : ∀ f : L, ‖(φ f : CC) - f‖ ≤ 1 / 2 * ‖(f : CC)‖) : Function.Surjective φ := by
  have : CompleteSpace L := hL.completeSpace_coe
  intro y
  have hc : ContractingWith (1 / 2) fun x : L => x - φ x + y := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have h1 := h (a - b)
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, norm_sub_rev]
    rw [map_sub] at h1
    push_cast at h1 ⊢
    have e : (b : CC) - φ b + y - (a - φ a + y) = φ a - φ b - (a - b) := by ring
    rw [e]; exact h1
  have h2 : hc.fixedPoint _ - φ (hc.fixedPoint _) + y = hc.fixedPoint _ := hc.fixedPoint_isFixedPt
  exact ⟨hc.fixedPoint _, by linear_combination -h2⟩

theorem norm_lift_sub_le_div_norm (S : gaussFieldSetting p CC) (ψ : S.FF0 →+* CC) {η : ℝ} (h0 : 0 ≤ η) (hd : η < ‖S.de‖)
    (hψ : ∀ a, ‖ψ a - a‖ ≤ η * ‖(a : CC)‖) {r : CC} (hr : ‖r - S.x‖ ≤ η) (φ : S.FF →+* S.FF)
    (hφ : ∀ (q : S.FF0[X]) (f : S.FF), (f : CC) = aeval S.x q → (φ f : CC) = eval₂ ψ r q)
    (hC : ∀ f : S.FF, (f : CC) ∈ S.C' → φ f = f) (f : S.FF) :
    ‖(φ f : CC) - f‖ ≤ η / ‖S.de‖ * ‖(f : CC)‖ := by
  have h1 : η ≤ 1 := hd.le.trans (gaussFieldSetting_norm_de_le_one S)
  have hd0 : 0 < ‖S.de‖ := h0.trans_lt hd
  have hx := norm_x_le_one S
  let d : S.FF := ⟨S.de, de_eq_aeval_derivative_minpoly S ▸ gaussField_aeval_mem S _⟩
  have hB : ‖(φ d : CC) - S.de‖ ≤ η := by
    rw [hφ _ d (de_eq_aeval_derivative_minpoly S), de_eq_aeval_derivative_minpoly S]; exact norm_perturbed_eval_sub_aeval_le ψ h0 h1 hψ hx hr _ (norm_derivative_minpoly_coeff_le_one S)
  have hn : ‖(φ d : CC)‖ = ‖S.de‖ := by
    have := norm_add_eq_left_of_norm_lt (hB.trans_lt hd)
    rwa [add_sub_cancel] at this
  have key : ∀ z : S.FF, ‖(z : CC)‖ ≤ 1 → ‖(φ z : CC) - z‖ ≤ η / ‖S.de‖ := by
    intro z hz
    obtain ⟨q, hq, hqe⟩ := euler_lemma_integral_polynomial S z z.2 hz
    have hA := norm_perturbed_eval_sub_aeval_le ψ h0 h1 hψ hx hr q hq
    rw [← hφ q (d * z) hqe.symm, hqe, map_mul, Subfield.coe_mul] at hA
    have e : (φ d : CC) * (φ z - z) = (φ d * φ z - S.de * z) + -((φ d - S.de) * z) := by ring
    rw [le_div_iff₀ hd0, mul_comm, ← hn, ← norm_mul, e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hA ?_)
    rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans hB
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨l, hl, hn⟩ := valueGroupEqConstantsAt_holds S f f.2 (by simpa using hf)
  have hl0 : l ≠ 0 := by
    intro h; rw [h, norm_zero, norm_eq_zero] at hn; exact hf (by simpa using hn)
  let l' : S.FF := ⟨l, mem_FF_of_mem_FF0 S _ (C'_le_FF0 S hl)⟩
  have hl' : l' ≠ 0 := fun h => hl0 (congrArg Subtype.val h)
  have hk := key (f / l') (by
    rw [Subfield.coe_div, norm_div, hn]; exact (div_self (norm_ne_zero_iff.2 hl0)).le)
  rw [map_div₀, hC l' hl, Subfield.coe_div, Subfield.coe_div, ← sub_div, norm_div,
    div_le_iff₀ (norm_pos_iff.2 hl0)] at hk
  rw [hn]; exact hk

theorem exists_near_identity_automorphism (S : gaussFieldSetting p CC) (t : Fin S.g → CC) {δ : ℝ} (h0 : 0 ≤ δ) (h2 : δ ≤ 1 / 2)
    (ht : ∀ j, ‖t j - S.y j‖ ≤ δ * ‖S.de‖ ^ 2) (htF : ∀ j, t j ∈ S.FF) :
    ∃ ph : S.FF ≃+* S.FF, (∀ f : S.FF, ‖(ph f : CC) - f‖ ≤ δ * ‖(f : CC)‖) ∧
      (∀ f : S.FF, (f : CC) ∈ S.C' → ph f = f) ∧
      ∀ (j : Fin S.g) (f : S.FF), (f : CC) = S.y j → (ph f : CC) = t j := by
  have hd1 := gaussFieldSetting_norm_de_le_one S
  have hd0 : 0 < ‖S.de‖ := norm_pos_iff.2 (de_ne_zero_of_charZero S)
  have hq : 0 < ‖S.de‖ ^ 2 := by positivity
  have hla : δ * ‖S.de‖ ^ 2 < ‖S.de‖ ^ 2 := by nlinarith
  have hl0 : 0 ≤ δ * ‖S.de‖ ^ 2 := by positivity
  obtain ⟨ψ, a1, a2, a3⟩ := exists_moved_gaussField_embedding S t hl0 (hla.trans_le (pow_le_one₀ hd0.le hd1)) ht htF
  obtain ⟨r, r1, r2, r3⟩ := exists_near_root_of_perturbed_minpoly S ψ hl0 hla a1
  obtain ⟨φ, hφ⟩ := exists_ringHom_extending_at_root S ψ (fun a => (a1 a).2) r r1 r2
  have e : δ * ‖S.de‖ ^ 2 / ‖S.de‖ = δ * ‖S.de‖ := by field_simp
  rw [e] at r3
  have h00 : ∀ (f : S.FF) (h : (f : CC) ∈ S.FF0), (φ f : CC) = ψ ⟨f, h⟩ := fun f h => by
    rw [hφ (C ⟨f, h⟩) f (by rw [aeval_C]; rfl), eval₂_C]
  have hC : ∀ f : S.FF, (f : CC) ∈ S.C' → φ f = f := fun f hf => Subtype.ext (by
    rw [h00 f (C'_le_FF0 S hf)]; exact a2 _ hf)
  have hb := norm_lift_sub_le_div_norm S ψ (η := δ * ‖S.de‖) (by positivity) (by nlinarith) (fun a => (a1 a).1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) h0) (norm_nonneg _)))
    r3 φ hφ hC
  rw [mul_div_cancel_right₀ _ hd0.ne'] at hb
  have hs := surjective_of_near_identity_half S.FF (isClosed_FF S) φ fun f =>
    (hb f).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  refine ⟨RingEquiv.ofBijective φ ⟨φ.injective, hs⟩, hb, hC, fun j f hf => ?_⟩
  have hm : (f : CC) ∈ S.FF0 := hf ▸ mem_FF0_of_mem_gaussRationalFunctionField S _ (gaussVariable_mem_gaussRationalFunctionField S j)
  exact (h00 f hm).trans (a3 j _ hf)

end AbsoluteGrothendieck.W80.NearIdentityAutomorphisms
