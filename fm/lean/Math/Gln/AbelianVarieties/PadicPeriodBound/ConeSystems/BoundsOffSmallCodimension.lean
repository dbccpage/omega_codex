import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeLatticeStatements

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems.Ga
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (n2 Rel Up Lo mx)
open Module
variable {ι κ κ' κ'' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype κ''] {E E' h h' : ℝ}

theorem n2_nonneg (v : ι → ℂ) : 0 ≤ n2 v := by unfold n2; positivity
theorem n2_zero : n2 (0 : ι → ℂ) = 0 := by simp [n2]
theorem normSq_neg_vector (v : ι → ℂ) : n2 (-v) = n2 v := by simp [n2]
theorem n2_add (v w : ι → ℂ) : n2 (v + w) ≤ 2 * n2 v + 2 * n2 w := by
  simp only [n2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v i) (w i)) 2
  rw [Pi.add_apply]
  nlinarith [sq_nonneg (‖v i‖ - ‖w i‖)]
theorem eq_zero {v : ι → ℂ} (h : n2 v ≤ 0) : v = 0 := funext fun i => by
  have := (Finset.single_le_sum (f := fun a => ‖v a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h
  simpa using le_antisymm this (sq_nonneg _)
theorem dim_inf {V V' : Submodule ℂ (ι → ℂ)} (a : (card ι : ℝ) ≤ finrank ℂ V + E) (b : (card ι : ℝ) ≤ finrank ℂ V' + E') :
    (card ι : ℝ) ≤ finrank ℂ (V ⊓ V' :) + (E + E') := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq V V'
  have l := (V ⊔ V').finrank_le
  rw [finrank_fintype_fun_eq_card] at l
  have : (finrank ℂ V + finrank ℂ V' : ℝ) ≤ card ι + finrank ℂ (V ⊓ V' :) := by exact_mod_cast (by omega)
  linarith
theorem dim_comap {V : Submodule ℂ (κ → ℂ)} (c : (ι → ℂ) →ₗ[ℂ] κ → ℂ) (a : (card κ : ℝ) ≤ finrank ℂ V + E) :
    (card ι : ℝ) ≤ finrank ℂ (V.comap c) + E := by
  have e := (V.mkQ ∘ₗ c).finrank_range_add_finrank_ker
  have l := (LinearMap.range (V.mkQ ∘ₗ c)).finrank_le
  have q := V.finrank_quotient_add_finrank
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at e
  rw [finrank_fintype_fun_eq_card] at e q
  have : (card ι + finrank ℂ V : ℝ) ≤ card κ + finrank ℂ (V.comap c) := by exact_mod_cast (by omega)
  linarith
variable {a a' : Matrix κ ι ℂ} {b : Matrix κ' ι ℂ} {c : Matrix κ'' ι ℂ}
theorem rel_mono (l : E ≤ E') (l' : h ≤ h') : Rel E h a b → Rel E' h' a b
  | ⟨V, x, y⟩ => ⟨V, by linarith, fun v hv => (y v hv).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (n2_nonneg _))⟩
theorem rel_trans : Rel E h a b → Rel E' h' b c → Rel (E + E') (h + h') a c
  | ⟨_, x, y⟩, ⟨_, x', y'⟩ => ⟨_, dim_inf x x', fun v hv => by
    rw [mul_add, Real.exp_add, mul_assoc]
    exact (y v hv.1).trans (mul_le_mul_of_nonneg_left (y' v hv.2) (Real.exp_pos _).le)⟩
theorem rel_comp (d : Matrix ι κ'' ℂ) : Rel E h a b → Rel E h (a * d) (b * d)
  | ⟨_, x, y⟩ => ⟨_, dim_comap d.mulVecLin x, fun v hv => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact y _ hv⟩
theorem four_le : (4 : ℝ) ≤ Real.exp 2 := by
  have := Real.add_one_le_exp 1
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
theorem rel_add : Rel E h a b → Rel E' h a' b → Rel (E + E') (h + 1) (a + a') b
  | ⟨_, x, y⟩, ⟨_, x', y'⟩ => ⟨_, dim_inf x x', fun v hv => by
    have := mul_le_mul_of_nonneg_right four_le (mul_nonneg (Real.exp_pos (2 * h)).le (n2_nonneg (b *ᵥ v)))
    rw [add_mulVec, mul_add, Real.exp_add, mul_one]
    linarith [n2_add (a *ᵥ v) (a' *ᵥ v), y v hv.1, y' v hv.2]⟩
theorem rel_neg : Rel E h a b → Rel E h (-a) b
  | ⟨V, x, y⟩ => ⟨V, x, fun v hv => by rw [neg_mulVec, normSq_neg_vector]; exact y v hv⟩
theorem rel_all (k : ∀ v, n2 (a *ᵥ v) ≤ Real.exp (2 * h) * n2 (b *ᵥ v)) : Rel 0 h a b := ⟨⊤, by simp, fun v _ => k v⟩
theorem all_rel : Rel 0 h a b → ∀ v, n2 (a *ᵥ v) ≤ Real.exp (2 * h) * n2 (b *ᵥ v)
  | ⟨V, x, y⟩, v => y v (by
    have : V = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm V.finrank_le (by
      rw [finrank_fintype_fun_eq_card]; rw [add_zero] at x; exact_mod_cast x))
    rw [this]; trivial)
theorem rel_zero : Rel 0 h (0 : Matrix κ ι ℂ) b := rel_all fun v => by
  rw [zero_mulVec, n2_zero]; exact mul_nonneg (Real.exp_pos _).le (n2_nonneg _)
theorem rel_near : Rel E (-1) (a - a') a → Rel E 1 a a'
  | ⟨V, x, y⟩ => ⟨V, x, fun v hv => by
    have e := n2_add ((a - a') *ᵥ v) (a' *ᵥ v)
    rw [← add_mulVec, sub_add_cancel] at e
    have k := y v hv
    have q : Real.exp (2 * -1) ≤ 1 / 4 := by
      rw [mul_neg, mul_one, Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) four_le
    replace k := k.trans (mul_le_mul_of_nonneg_right q (n2_nonneg (a *ᵥ v)))
    have := mul_le_mul_of_nonneg_right four_le (n2_nonneg (a' *ᵥ v))
    rw [mul_one]; exact le_trans (by linarith) this⟩
theorem lo_rank [DecidableEq ι] : Lo E h a → (card ι : ℝ) ≤ a.rank + E
  | ⟨V, x, y⟩ => by
    have i : Function.Injective (a.mulVecLin.rangeRestrict ∘ₗ V.subtype) := (injective_iff_map_eq_zero _).2 fun v e => by
      have := y v v.2
      rw [show a *ᵥ v.1 = 0 from congrArg Subtype.val e, n2_zero, mul_zero, one_mulVec] at this
      exact Subtype.ext (eq_zero this)
    have : (finrank ℂ V : ℝ) ≤ a.rank := by exact_mod_cast LinearMap.finrank_le_finrank_of_injective i
    linarith

theorem exists_proj (V : Submodule ℂ (ι → ℂ)) : ∃ p : (ι → ℂ) →ₗ[ℂ] V, (∀ v : V, p v = v) ∧ ∀ w, n2 (p w).1 ≤ n2 w := by
  let e := WithLp.linearEquiv 2 ℂ (ι → ℂ)
  let V' : Submodule ℂ (EuclideanSpace ℂ ι) := V.comap e.toLinearMap
  refine ⟨LinearMap.codRestrict V (e.toLinearMap ∘ₗ V'.starProjection.toLinearMap ∘ₗ e.symm.toLinearMap)
    fun w => V'.starProjection_apply_mem _, fun v => Subtype.ext ?_, fun w => ?_⟩
  · change e (V'.starProjection (e.symm v)) = v
    rw [Submodule.starProjection_eq_self_iff.2 (show e.symm v ∈ V' from v.2)]; rfl
  · have := pow_le_pow_left₀ (norm_nonneg _) (V'.norm_starProjection_apply_le (e.symm w)) 2
    rwa [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at this
theorem exists_ext [DecidableEq ι] (V : Submodule ℂ (ι → ℂ)) (g : V →ₗ[ℂ] κ → ℂ) (k : ∀ v, n2 (g v) ≤ Real.exp (2 * h) * n2 v.1) :
    ∃ u : Matrix κ ι ℂ, Up 0 h u ∧ ∀ v : V, u *ᵥ v = g v := by
  obtain ⟨p, x, y⟩ := exists_proj V
  refine ⟨LinearMap.toMatrix' (g ∘ₗ p), rel_all fun w => ?_, fun v => ?_⟩ <;> rw [LinearMap.toMatrix'_mulVec]
  · rw [one_mulVec]; exact (k _).trans (mul_le_mul_of_nonneg_left (y w) (Real.exp_pos _).le)
  · exact congrArg g (x v)
theorem exists_inv [DecidableEq ι] [DecidableEq κ] (a : Matrix κ ι ℂ) (h : ℝ) : ∃ (t : Matrix κ ι ℂ) (u : Matrix ι κ ℂ),
    Up 0 h t ∧ Up 0 h u ∧ ∀ E, Up E h a → Lo E h a → ∀ h', Up (E + E) h' (a - t) ∧ Up (E + E) h' (u * t - 1) := by
  let s : Set (Submodule ℂ (ι → ℂ)) := {V | ∀ v ∈ V, n2 (a *ᵥ v) ≤ Real.exp (2 * h) * n2 v ∧ n2 v ≤ Real.exp (2 * h) * n2 (a *ᵥ v)}
  have ne : s.Nonempty := ⟨⊥, fun v hv => by simp [(Submodule.mem_bot ℂ).1 hv, n2_zero]⟩
  let f := fun V : Submodule ℂ (ι → ℂ) => card ι - finrank ℂ V
  obtain ⟨V, hV, m⟩ : ∃ V ∈ s, ∀ V' ∈ s, f V ≤ f V' := ⟨_, Function.argminOn_mem f s ne, fun _ k => Function.argminOn_le f s k⟩
  have i : Function.Injective (a.mulVecLin ∘ₗ V.subtype) := (injective_iff_map_eq_zero _).2 fun v e => by
    have := (hV v v.2).2
    rw [show a *ᵥ v.1 = 0 from e, n2_zero, mul_zero] at this
    exact Subtype.ext (eq_zero this)
  obtain ⟨t, t₁, t₂⟩ := exists_ext V (a.mulVecLin ∘ₗ V.subtype) fun v => (hV v v.2).1
  let e := LinearEquiv.ofInjective _ i
  obtain ⟨u, u₁, u₂⟩ := exists_ext (h := h) _ (V.subtype ∘ₗ e.symm.toLinearMap) (e.surjective.forall.2 fun v => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]; exact (hV v v.2).2)
  refine ⟨t, u, t₁, u₁, ?_⟩
  rintro E ⟨V₁, x, y⟩ ⟨V₂, x', y'⟩ h'
  have d := dim_inf x x'
  have := m (V₁ ⊓ V₂) fun v hv => ⟨by simpa using y v hv.1, by simpa using y' v hv.2⟩
  have l := (V₁ ⊓ V₂).finrank_le
  rw [finrank_fintype_fun_eq_card] at l
  have : (finrank ℂ (V₁ ⊓ V₂ :) : ℝ) ≤ finrank ℂ V := by exact_mod_cast (by simp only [f] at this; omega)
  have z : ∀ v : ι → ℂ, 0 ≤ Real.exp (2 * h') * n2 v := fun v => mul_nonneg (Real.exp_pos _).le (n2_nonneg _)
  refine ⟨⟨V, by linarith, fun v hv => ?_⟩, V, by linarith, fun v hv => ?_⟩
  · rw [sub_mulVec, t₂ ⟨v, hv⟩]
    exact (congrArg n2 (sub_self _)).trans_le (n2_zero.trans_le (z _))
  · have := u₂ (e ⟨v, hv⟩)
    rw [sub_mulVec, ← mulVec_mulVec, t₂ ⟨v, hv⟩, one_mulVec]
    refine (congrArg n2 (sub_eq_zero.2 (this.trans ?_))).trans_le (n2_zero.trans_le (z _))
    simp

theorem rows {P : Type} [Fintype P] [DecidableEq ι] {t : P → Matrix κ ι ℂ} (k : ∀ p, Up E h (t p)) :
    ∃ (m : ℕ) (b : Matrix (Fin m) (ι × P × Bool) ℝ), (m : ℝ) ≤ 2 * card P * E ∧
      ∀ v, b *ᵥ v = 0 → euc _ (realMatrixOfComplexFamily t *ᵥ v) ≤ Real.exp (2 * h) * euc _ v := by
  choose V x y using k
  let n := fun p => finrank ℂ ((ι → ℂ) ⧸ V p)
  let c : ∀ p, Matrix (Fin (n p)) ι ℂ := fun p => LinearMap.toMatrix' ((finBasis ℂ _).equivFun.toLinearMap ∘ₗ (V p).mkQ)
  let e := Fintype.equivFin (Σ p, Fin (n p) × Bool)
  let d : Matrix (Σ p, Fin (n p) × Bool) (ι × (P × Bool)) ℝ := fun q => realMatrixOfComplexFamily (fun _ : P => c q.1) (q.2.1, q.1, q.2.2)
  refine ⟨_, fun i => d (e.symm i), ?_, fun v hv => ?_⟩
  · have : ∑ p, (n p : ℝ) ≤ ∑ _p : P, E := Finset.sum_le_sum fun p _ => by
      have q := (V p).finrank_quotient_add_finrank
      rw [finrank_fintype_fun_eq_card] at q
      have : (n p + finrank ℂ (V p) : ℝ) = card ι := by exact_mod_cast q
      linarith [x p]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    simp only [card_sigma, card_prod, card_fin, card_bool, ← Finset.sum_mul]
    push_cast; linarith
  rw [euclideanForm_eq_sum_normSq_complexVector, euclideanForm_eq_sum_normSq_complexVector, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [complexVector_realMatrixOfComplexFamily_mulVec]
  have z : c p *ᵥ cx v p = 0 := funext fun i => by
    have key : ∀ s, realOrImaginaryPart s ((c p *ᵥ cx v p) i) = 0 := fun s => by
      have := congrFun hv (e ⟨p, i, s⟩)
      rw [← realMatrixOfComplexFamily_mulVec (fun _ : P => c p) v i p s]
      simpa [mulVec, d] using this
    exact Complex.ext (key false) (key true)
  rw [LinearMap.toMatrix'_mulVec] at z
  simpa only [one_mulVec, n2] using y p _ ((Submodule.Quotient.mk_eq_zero _).1 ((finBasis ℂ _).equivFun.map_eq_zero_iff.1 z))

end PeriodBoundConeSystems.Ga
