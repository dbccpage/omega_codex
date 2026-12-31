import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximate.Liouville

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Taylor
open Filter Topology MvPolynomial Bound.Approximate

variable {p : ℕ} [Fact p.Prime] {σ : Type} {U : Filter ℕ} {t : σ → ℂ_[p]} {s : ℕ → σ → ℂ_[p]}
  {a b : ℕ → ℂ_[p]} {c : ℂ_[p]}

theorem exists_simple_root {B : Type} [CommRing B] (φ : B →+* ℂ_[p]) {Q : Polynomial B}
    (h0 : Q.map φ ≠ 0) (hc : (Q.map φ).IsRoot c) :
    ∃ Q : Polynomial B, (Q.map φ).eval c = 0 ∧ (Q.map φ).derivative.eval c ≠ 0 := by
  by_contra! h
  refine lt_irrefl _ ((Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative (t := c) h0).2
    fun m hm => ?_)
  clear hm
  induction m with
  | zero => exact hc
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rw [Polynomial.iterate_derivative_map] at ih ⊢
    exact h _ ih

theorem exists_simple_equation (h : IsAlgebraic (Algebra.adjoin ℤ (Set.range t)) c) :
    ∃ P : MvPolynomial (Option σ) ℤ, evalAt t c P = 0 ∧ evalAt t c (pderiv none P) ≠ 0 := by
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨Q₀, h0, hc⟩ := h
  obtain ⟨Q₁, e⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts
    (f := (aeval (R := ℤ) t).toRingHom) (Q₀.map (algebraMap _ _))).2 fun k => by
      rw [Polynomial.coeff_map]; exact (Q₀.coeff k).2)
  obtain ⟨Q, hQ⟩ := exists_simple_root (c := c) _
    (e ▸ (Polynomial.map_ne_zero_iff Subtype.val_injective).2 h0)
    (e ▸ (Polynomial.eval_map_algebraMap _ _).trans hc)
  use (optionEquivLeft ℤ σ).symm Q
  rwa [← eval_specialize, ← eval_specialize, specialize_pderiv, specialize, AlgEquiv.apply_symm_apply]

theorem tendsto_aeval (hs : ∀ i, Tendsto (s · i) U (𝓝 (t i))) (P : MvPolynomial σ ℤ) :
    Tendsto (fun j => aeval (s j) P) U (𝓝 (aeval t P)) := by
  simp only [aeval_def, eval₂_eq_eval_map]
  exact ((MvPolynomial.continuous_eval _).tendsto t).comp (tendsto_pi_nhds.2 hs)

theorem tendsto_evalAt (hs : ∀ i, Tendsto (s · i) U (𝓝 (t i))) (ha : Tendsto a U (𝓝 c))
    (P : MvPolynomial (Option σ) ℤ) : Tendsto (fun j => evalAt (s j) (a j) P) U (𝓝 (evalAt t c P)) :=
  tendsto_aeval (Option.forall.2 ⟨ha, hs⟩) P

theorem exists_tendsto_slope (hs : ∀ i, Tendsto (s · i) U (𝓝 (t i))) (ha : Tendsto a U (𝓝 c))
    (hb : Tendsto b U (𝓝 c)) (P : MvPolynomial (Option σ) ℤ) :
    ∃ w : ℕ → ℂ_[p], Tendsto w U (𝓝 (evalAt t c (pderiv none P))) ∧
      ∀ j, evalAt (s j) (a j) P - evalAt (s j) (b j) P = (a j - b j) * w j := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨fun _ => 0, by simpa using tendsto_const_nhds, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨w, hw, e⟩ := hP
    obtain ⟨w', hw', e'⟩ := hQ
    simp only [map_add]
    exact ⟨_, hw.add hw', fun j => by linear_combination e j + e' j⟩
  | mul_X P i hP =>
    obtain ⟨w, hw, e⟩ := hP
    simp only [pderiv_mul, map_add, map_mul, aeval_X]
    cases i with
    | none =>
      simp only [pderiv_X_self, map_one, mul_one, Option.elim_none]
      exact ⟨_, (hw.mul ha).add (tendsto_evalAt hs hb P), fun j => by linear_combination a j * e j⟩
    | some i =>
      simp only [pderiv_X_of_ne (Option.some_ne_none i), map_zero, mul_zero, add_zero, Option.elim_some]
      exact ⟨_, hw.mul (hs i), fun j => by linear_combination s j i * e j⟩

theorem eventually_eq_of_simple_root (hs : ∀ i, Tendsto (s · i) U (𝓝 (t i))) (ha : Tendsto a U (𝓝 c))
    (hb : Tendsto b U (𝓝 c)) {P : MvPolynomial (Option σ) ℤ} (hP : evalAt t c (pderiv none P) ≠ 0) :
    ∀ᶠ j in U, evalAt (s j) (a j) P = 0 → evalAt (s j) (b j) P = 0 → a j = b j := by
  obtain ⟨w, hw, e⟩ := exists_tendsto_slope hs ha hb P
  filter_upwards [hw.eventually_ne hP] with j hj h h'
  rw [← sub_eq_zero, ← mul_eq_zero_iff_right hj, ← e, h, h', sub_self]

end MainClauses.AnabelianReciprocity.ProP.Index.Taylor
