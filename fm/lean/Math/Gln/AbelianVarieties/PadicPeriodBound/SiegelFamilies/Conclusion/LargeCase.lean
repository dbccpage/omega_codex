import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.UnitCoordinates
import Gln.AbelianVarieties.MumfordTate.TateForms.FieldTheory.TranscendenceDegree.Tower

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open Z MvPolynomial
namespace Z
variable {g p : ℕ} [Fact p.Prime]

theorem shape {io : ℂ ≃+* ℂ_[p]} {x : CharacteristicVector₂ (g + g) → ℂ} {κ : ℂ} {δ : CharacteristicVector₂ (g + g) → CharacteristicVector₂ (g + g)} (k : κ ≠ 0) (n : ‖io ∘ (κ • x)‖ = 1)
    (h : ∀ β, ‖(io ∘ (κ • x)) (β + δ β + δ β)‖ = 1) (β β') : ‖io (x β')‖ ≤ ‖io (x (β + δ β + δ β))‖ := by
  have := (norm_le_pi_norm (io ∘ (κ • x)) β').trans (n.trans (h β).symm).le
  simp only [Function.comp, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul] at this
  exact le_of_mul_le_mul_left this (norm_pos_iff.2 (by simpa using k))

theorem first {r : ℕ} {σ : Type} {h : MP σ Qb} {l : Fin r → MP σ Qb} {j : Qb →+* ℂ_[p]} {y : σ → ℂ_[p]}
    (n : ‖fun i => ((Fin.cons h l : Fin (r + 1) → _) i).eval₂ j y‖ = 1) (k : ‖h.eval₂ j y‖ < 1 → ∀ i, ‖(l i).eval₂ j y‖ < 1) : 1 ≤ ‖h.eval₂ j y‖ := by
  by_contra! c
  exact n.not_lt ((pi_norm_lt_iff one_pos).2 (Fin.cases c (k c)))

theorem move (E : Type) [Field E] [Algebra E ℂ] {u : ℂ} (hu : Transcendental E u) {c : E} (hc : c ≠ 0) :
    ∃ σ : ℂ ≃+* ℂ, (∀ z : E, σ (algebraMap E ℂ z) = algebraMap E ℂ z) ∧ σ u = algebraMap E ℂ c * u := by
  have hi : AlgebraicIndependent E ((↑) : ({u} : Set ℂ) → ℂ) := algebraicIndependent_unique_type_iff.2 hu
  obtain ⟨s, hxs, hs⟩ := exists_isTranscendenceBasis_superset hi
  have e : ∀ a b : E, a * b = 1 → (aeval fun i : s => C a * X i).comp (aeval fun i : s => C b * X i) = AlgHom.id E (MP s E) := fun a b h => by
    ext i : 1
    simp [← mul_assoc, ← C_mul, mul_comm b, h]
  obtain ⟨σ, hσ⟩ := ext_basis E hs (AlgEquiv.ofAlgHom _ _ (e _ _ (mul_inv_cancel₀ hc)) (e _ _ (inv_mul_cancel₀ hc))).toRingEquiv
  exact ⟨σ, fun z => by simpa using hσ (C z), by simpa using hσ (X ⟨u, hxs rfl⟩)⟩

theorem p_lt : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem bdd_alg (io : ℂ ≃+* ℂ_[p]) (E : Type) [Field E] [Algebra E ℂ] {u : ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ z : E, σ (algebraMap E ℂ z) = algebraMap E ℂ z) → ‖io (σ u)‖ ≤ 1) : IsAlgebraic E u := by
  by_contra hu
  have u0 : 0 < ‖io u‖ := norm_pos_iff.2 fun e => hu (by rw [(map_eq_zero io).1 e]; exact isAlgebraic_zero)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one u0 (p_lt (p := p))
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨σ, h1, h2⟩ := move E hu (c := ((p : E) ^ N)⁻¹) fun e => by simpa [p0] using congrArg (algebraMap E ℂ) e
  have := h σ h1
  simp only [h2, map_mul, map_inv₀, map_pow, map_natCast, norm_mul, norm_inv, norm_pow] at this
  rw [inv_mul_le_iff₀ (pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) _), mul_one] at this
  exact this.not_gt hN

theorem exists_tr (p : ℕ) [Fact p.Prime] : ∃ t : ℚ_[p], Transcendental ℚ t ∧ ‖t‖ < 1 := by
  obtain ⟨t, ht⟩ : ∃ t : ℚ_[p], Transcendental ℚ t := by
    by_contra! h
    have := Algebraic.countable ℚ ℚ_[p]
    rw [Set.eq_univ_of_forall (s := {x | IsAlgebraic ℚ x}) fun x => not_not.1 (h x), Set.countable_univ_iff] at this
    exact Cardinal.aleph0_lt_continuum.not_ge ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans Cardinal.mk_le_aleph0)
  obtain ⟨q, hq⟩ := Padic.rat_dense (p := p) t one_pos
  exact ⟨t - q, fun h => ht (by simpa using h.add (isAlgebraic_algebraMap (R := ℚ) (A := ℚ_[p]) q)), hq⟩
end Z

theorem largeJoin_of (hK : Stk) (hX : SmoRow) : LargeJoin := by
  intro hD hP _ g
  have := fun (δ : CharacteristicVector₂ (g + g) → CharacteristicVector₂ (g + g)) (h : ∃ Ω, Sieg Ω ∧ ∀ β, nul Ω (β + δ β + δ β) ≠ 0) => forms hX hD hP δ h.choose_spec.1 h.choose_spec.2
  choose! l M h1 _ h3 using this
  refine ⟨Finset.univ.sup M, fun p _ io Ω hp s bp => ?_⟩
  have n0 : nul Ω ≠ 0 := fun h => (exists_thetaNull_ne_zero hK s).elim fun b hb => hb (congrFun h b)
  obtain ⟨κ₀, k0, e0, u0⟩ := scale io n0
  obtain ⟨b, hb⟩ := top (x := io ∘ (κ₀ • nul Ω)) (by rintro e; simp [e] at u0)
  choose δ hδ using fun β => bp β b
  have d1 : ∀ β, ‖(io ∘ (κ₀ • nul Ω)) (β + δ β + δ β)‖ = 1 := fun β => ((norm_le_pi_norm _ _).trans u0.le).antisymm (by
    rw [← u0, ← hb]
    simp only [Function.comp, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hδ β) (norm_nonneg _))
  have ex : ∃ Ω, Sieg Ω ∧ ∀ β, nul Ω (β + δ β + δ β) ≠ 0 := ⟨Ω, s, fun β e => by simpa [e] using d1 β⟩
  have H := h3 δ ex p io ((Finset.le_sup (Finset.mem_univ δ)).trans_lt hp)
  have H0 := H _ (mem_zeroSet_of_mem_nullCone ⟨_, s, _, rfl⟩ (smul_ne_zero k0 n0)) u0
  have a0 := (one_le_norm_eval_iff_coordinates_unit (jj io) δ u0).2 d1
  have a1 : ∀ i, ‖(l δ i).eval₂ (jj io) (io ∘ (κ₀ • nul Ω))‖ ≤ 1 := fun i => (norm_le_pi_norm _ i.succ).trans H0.le
  set y₀ := io ∘ (κ₀ • nul Ω)
  set e := Fintype.card (CharacteristicVector₂ (g + g))
  let t := fun i => C ((hh δ).eval₂ (jj io) y₀) * map (jj io) (l δ i) ^ e - C ((l δ i).eval₂ (jj io) y₀ ^ e) * map (jj io) (hh δ)
  have ht : ∀ i, (t i).IsHomogeneous e := fun i =>
    (IsHomogeneous.C_mul (by simpa using ((h1 δ ex i).map (jj io)).pow e) _).sub (((isHomogeneous_card_characteristics δ).map _).C_mul _)
  refine ⟨e, 1, t, Fintype.card_pos, one_pos, fun i => ⟨ht i, ?_⟩, fun x hx h β β' => ?_⟩
  · have : eval y₀ (t i) = 0 := by simp [t, mul_comm]
    rw [e0, ev_smul (ht i)] at this
    exact (mul_eq_zero.1 this).resolve_left (by simp [k0])
  · obtain ⟨κ, k, e1, u⟩ := scale io hx.1
    refine ⟨δ β, shape k u ((one_le_norm_eval_iff_coordinates_unit (jj io) δ u).1 (first (H _ (smul_mem_zeroSet_of_ne_zero hx k) u) fun c i => ?_)) β β'⟩
    have b1 : ‖eval (io ∘ (κ • x)) (t i)‖ < 1 := by
      rw [e1, norm_smul] at u
      rw [e1, ev_smul (ht i), norm_mul, norm_pow, ← one_pow e, ← u, mul_pow]
      exact mul_lt_mul_of_pos_left (by simpa using h i) (pow_pos (norm_pos_iff.2 (by simpa using k)) _)
    simp only [t, map_sub, map_mul, map_pow, eval_C, eval_map] at b1
    have b2 : ‖(l δ i).eval₂ (jj io) y₀ ^ e * (hh δ).eval₂ (jj io) (io ∘ (κ • x))‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact mul_lt_one_of_nonneg_of_lt_one_right (pow_le_one₀ (norm_nonneg _) (a1 i)) (norm_nonneg _) c
    have b3 := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt b1 b2)
    rw [sub_add_cancel, norm_mul, norm_pow] at b3
    by_contra! c'
    exact b3.not_ge (one_le_mul_of_one_le_of_one_le a0 (one_le_pow₀ c'))

end MumfordTateTateForms.LG.LevelRing
