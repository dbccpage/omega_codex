import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.FundamentalInequality
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.MinpolyCoefficients
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem LtL_red_mul {i : Fin M.n} {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (x * y) = M.red i x * M.red i y := by
  rw [reduction_eq_residueMap M i (mul_mem hx hy), reduction_eq_residueMap M i hx, reduction_eq_residueMap M i hy, ← map_mul]
  rfl

theorem LtL_red_pow {i : Fin M.n} {x : F} (hx : x ∈ M.V i) (N : ℕ) :
    M.red i (x ^ N) = M.red i x ^ N := by
  rw [reduction_eq_residueMap M i (pow_mem hx N), reduction_eq_residueMap M i hx, ← map_pow]
  congr 1

theorem LtL_red_zero {i : Fin M.n} {x : F} (hx : (M.V i).valuation x < 1) :
    x ∈ M.V i ∧ M.red i x = 0 := by
  have hm : x ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 hx.le
  exact ⟨hm, by rw [reduction_eq_residueMap M i hm]; exact (residueMap_eq_zero_iff₃ M i _).2 hx⟩

theorem exists_weighted_lift_of_residue (hc : CharP κ l) (c : Fin M.n → Ω) (hc0 : ∀ i, c i ≠ 0) (β : ∀ i, M.Fb i)
    (i : Fin M.n) : ∃ f : F, (∀ j, algebraMap Ω F (c j) * f ∈ M.V j) ∧
      M.red i (algebraMap Ω F (c i) * f) = β i ∧
      ∀ j, j ≠ i → M.red j (algebraMap Ω F (c j) * f) = 0 := by
  obtain ⟨w, hwV, hwi, hwj⟩ := exists_lift_red_eq_single M hc β i
  obtain ⟨s, hsV, hs1, hsj⟩ := exists_approximate_idempotent M hc i
  have hcF : ∀ j, algebraMap Ω F (c j) ≠ 0 := fun j => (_root_.map_ne_zero _).2 (hc0 j)
  have hN : ∀ j, ∃ N : ℕ, j ≠ i → (M.V j).valuation s ^ N <
      (M.V j).valuation (algebraMap Ω F (c i) / algebraMap Ω F (c j)) := by
    intro j
    by_cases hj : j = i
    · exact ⟨0, fun h => absurd hj h⟩
    · obtain ⟨N, hN⟩ := exists_valuation_pow_lt_archimedean M j (div_ne_zero (hcF i) (hcF j)) (hsj j hj)
      exact ⟨N, fun _ => hN⟩
  choose N hN using hN
  set N0 := Finset.univ.sup N with hN0
  have hrs : M.red i s = 1 := by
    have h := (LtL_red_zero M hs1).2
    rw [reduction_eq_residueMap M i (sub_mem (hsV i) (one_mem _))] at h
    rw [reduction_eq_residueMap M i (hsV i), ← sub_eq_zero]
    have e : (⟨s - 1, sub_mem (hsV i) (one_mem _)⟩ : M.V i) = ⟨s, hsV i⟩ - 1 := rfl
    rw [e, map_sub, map_one] at h
    exact h
  have key : ∀ j, j ≠ i → (M.V j).valuation
      (algebraMap Ω F (c j) * ((algebraMap Ω F (c i))⁻¹ * (w * s ^ N0))) < 1 := by
    intro j hj
    have e : algebraMap Ω F (c j) * ((algebraMap Ω F (c i))⁻¹ * (w * s ^ N0)) =
        (algebraMap Ω F (c j) / algebraMap Ω F (c i)) * w * s ^ N0 := by
      rw [div_eq_mul_inv]; ring
    rw [e, map_mul, map_mul, map_pow]
    have hw1 : (M.V j).valuation w ≤ 1 := ((M.V j).valuation_le_one_iff _).2 (hwV j)
    have hsN : (M.V j).valuation s ^ N0 ≤ (M.V j).valuation s ^ N j :=
      pow_le_pow_right_of_le_one' (((M.V j).valuation_le_one_iff _).2 (hsV j))
        (Finset.le_sup (Finset.mem_univ j))
    have ha : 0 < (M.V j).valuation (algebraMap Ω F (c j) / algebraMap Ω F (c i)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (div_ne_zero (hcF j) (hcF i)))
    have h1 : (M.V j).valuation (algebraMap Ω F (c j) / algebraMap Ω F (c i)) *
        (M.V j).valuation (algebraMap Ω F (c i) / algebraMap Ω F (c j)) = 1 := by
      rw [← map_mul, div_mul_div_comm, mul_comm (algebraMap Ω F (c j)), div_self (mul_ne_zero (hcF i) (hcF j)), map_one]
    calc _ ≤ (M.V j).valuation (algebraMap Ω F (c j) / algebraMap Ω F (c i)) * 1 *
          (M.V j).valuation s ^ N j := mul_le_mul' (mul_le_mul_right hw1 _) hsN
      _ < (M.V j).valuation (algebraMap Ω F (c j) / algebraMap Ω F (c i)) *
          (M.V j).valuation (algebraMap Ω F (c i) / algebraMap Ω F (c j)) := by
        rw [mul_one]; exact mul_lt_mul_of_pos_left (hN j hj) ha
      _ = 1 := h1
  refine ⟨(algebraMap Ω F (c i))⁻¹ * (w * s ^ N0), ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst hj
      rw [mul_inv_cancel_left₀ (hcF j)]
      exact mul_mem (hwV j) (pow_mem (hsV j) _)
    · exact ((M.V j).valuation_le_one_iff _).1 (key j hj).le
  · rw [mul_inv_cancel_left₀ (hcF i), LtL_red_mul M (hwV i) (pow_mem (hsV i) _),
      LtL_red_pow M (hsV i), hwi, hrs, one_pow, mul_one]
  · intro j hj
    exact (LtL_red_zero M (key j hj)).2
end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem linearIndependent_weighted_lifts (c : Fin M.n → Ω) (d : Fin M.n → ℕ) (β : ∀ i, Fin (d i) → M.Fb i)
    (hβ : ∀ i, LinearIndependent κ⟮M.red i M.t⟯ (β i)) (f : (Σ i, Fin (d i)) → F)
    (hV : ∀ p j, algebraMap Ω F (c j) * f p ∈ M.V j)
    (h1 : ∀ p, M.red p.1 (algebraMap Ω F (c p.1) * f p) = β p.1 p.2)
    (h2 : ∀ p j, j ≠ p.1 → M.red j (algebraMap Ω F (c j) * f p) = 0) :
    LinearIndependent Ω⟮M.t⟯ f := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  have hgF : ∀ p, g p ≠ 0 → (g p : F) ≠ 0 := fun p hp h => hp (Subtype.ext h)
  have hrep : ∀ p, g p ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ ∃ P Q : Polynomial b.O, P.map b.r ≠ 0 ∧
      Q.map b.r ≠ 0 ∧ (g p : F) * aeval M.t (Q.map b.O.subtype) =
        algebraMap Ω F c * aeval M.t (P.map b.O.subtype) :=
    fun p hp => exists_primitive_fraction_form M p.1 (g p).2 (hgF p hp)
  choose! γ hγ0 P Q hP hQ hrel using hrep
  set S := Finset.univ.filter (fun p => g p ≠ 0) with hS
  have hSne : S.Nonempty := by obtain ⟨p, hp⟩ := hne; exact ⟨p, by simp [hS, hp]⟩
  obtain ⟨p0, hp0S, hmax⟩ := S.exists_max_image (fun p => ‖b.j (γ p)‖) hSne
  have hp0 : g p0 ≠ 0 := (Finset.mem_filter.1 hp0S).2
  set i0 := p0.1 with hi0
  set C0 := γ p0 with hC0
  have hC00 : C0 ≠ 0 := hγ0 p0 hp0
  have hC0F : algebraMap Ω F C0 ≠ 0 := (_root_.map_ne_zero _).2 hC00
  have hvC0 : (M.V i0).valuation (algebraMap Ω F C0) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact hC0F
  set e : _ → F := fun p => (g p : F) / algebraMap Ω F C0 with he
  have hemem : ∀ p, e p ∈ M.V i0 := by
    intro p
    by_cases hp : g p = 0
    · simp [he, hp]
    rw [← ValuationSubring.valuation_le_one_iff, he]
    simp only
    rw [map_div₀, valuation_eq_valuation_algebraMap_of_aeval_eq M i0 (hP p hp) (hQ p hp) (hrel p hp), ← map_div₀, ← map_div₀,
      valuation_algebraMap_le_one_iff_norm, map_div₀, norm_div]
    have h1 := hmax p (by simp [hS, hp])
    have h2 : 0 < ‖b.j C0‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 hC00)
    rw [div_le_one h2]; exact h1
  have heK : ∀ p, e p ∈ Ω⟮M.t⟯ := fun p => div_mem (g p).2 (IntermediateField.algebraMap_mem _ C0)
  have he0 : M.R i0 ⟨e p0, hemem p0⟩ ≠ 0 := by
    rw [residueMap_ne_zero_iff₂]
    simp only [he]
    rw [map_div₀, valuation_eq_valuation_algebraMap_of_aeval_eq M i0 (hP p0 hp0) (hQ p0 hp0) (hrel p0 hp0), div_self hvC0]
  have hsum0 : ∑ p, e p * (algebraMap Ω F (c i0) * f p) = 0 := by
    have h0 : ∑ p, (g p : F) * f p = 0 := by
      rw [← hg]; simp [IntermediateField.smul_def]
    have : ∑ p, e p * (algebraMap Ω F (c i0) * f p) =
        (algebraMap Ω F (c i0) / algebraMap Ω F C0) * ∑ p, (g p : F) * f p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [he]; ring
    rw [this, h0, mul_zero]
  have hVs : (∑ p, (⟨e p, hemem p⟩ : M.V i0) * ⟨_, hV p i0⟩) = 0 := by
    apply Subtype.ext; simpa using hsum0
  have hR := congrArg (M.R i0) hVs
  rw [map_sum, map_zero, Fintype.sum_sigma] at hR
  simp only [map_mul] at hR
  rw [Finset.sum_eq_single i0] at hR
  · have hd : ∀ k, M.red i0 (e ⟨i0, k⟩) ∈ κ⟮M.red i0 M.t⟯ :=
      fun k => reduction_mem_adjoin_reduction M i0 (heK _) (hemem _)
    have hrel2 : ∑ k, (⟨M.red i0 (e ⟨i0, k⟩), hd k⟩ : κ⟮M.red i0 M.t⟯) • β i0 k = 0 := by
      rw [← hR]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [IntermediateField.smul_def]
      simp only
      rw [← reduction_eq_residueMap M i0 (hemem _), ← reduction_eq_residueMap M i0 (hV _ i0)]
      rw [h1 ⟨i0, k⟩, smul_eq_mul]
    have := (Fintype.linearIndependent_iff.1 (hβ i0)) _ hrel2 p0.2
    apply he0
    have h3 := congrArg Subtype.val this
    simp only [ZeroMemClass.coe_zero] at h3
    rw [← reduction_eq_residueMap M i0 (hemem _)]
    exact h3
  · intro j _ hj
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [← reduction_eq_residueMap M i0 (hV _ i0), h2 ⟨j, k⟩ i0 (Ne.symm hj), mul_zero]
  · simp
end
end PadicSections.G.LocalCurveModels
