import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctionRing

noncomputable section

namespace NonPolarizableAndCovers

open MvPolynomial

theorem FibreCard_eval_line {n : ℕ} (h : MvPolynomial (Fin n) ℂ) (x y : Fin n → ℂ) (z : ℂ) :
    (aeval (fun i => Polynomial.C (x i) + Polynomial.C (y i - x i) * Polynomial.X) h).eval z =
      eval (fun i => x i + (y i - x i) * z) h := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, aeval_X, map_mul, eval_X]
    simp

theorem FibreCard_pair {n : ℕ} (h : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (hx : x ∈ NonvanishingLocus₃ h)
    (y : Fin n → ℂ) (hy : y ∈ NonvanishingLocus₃ h) : ∃ t ⊆ NonvanishingLocus₃ h, x ∈ t ∧ y ∈ t ∧ IsPreconnected t := by
  set g : Polynomial ℂ := aeval (fun i => Polynomial.C (x i) + Polynomial.C (y i - x i) * Polynomial.X) h with hg
  set L : ℂ → Fin n → ℂ := fun z i => x i + (y i - x i) * z with hL
  have hgL : ∀ z, g.eval z = eval (L z) h := fun z => FibreCard_eval_line h x y z
  have hL0 : L 0 = x := by funext i; simp [L]
  have hL1 : L 1 = y := by funext i; simp [L]
  have hg0 : g ≠ 0 := by
    intro h0
    have := hgL 0
    rw [h0, Polynomial.eval_zero, hL0] at this
    exact hx this.symm
  have hZ : ({z | g.IsRoot z} : Set ℂ).Countable := (Polynomial.finite_setOfPred_isRoot hg0).countable
  have hS : IsPathConnected ({z | g.IsRoot z}ᶜ : Set ℂ) :=
    hZ.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have hLc : Continuous L := by
    apply continuous_pi; intro i
    exact continuous_const.add (continuous_const.mul continuous_id)
  refine ⟨L '' {z | g.IsRoot z}ᶜ, ?_, ⟨0, ?_, hL0⟩, ⟨1, ?_, hL1⟩,
    hS.isConnected.isPreconnected.image L hLc.continuousOn⟩
  · rintro _ ⟨z, hz, rfl⟩
    show eval (L z) h ≠ 0
    rw [← hgL]; exact hz
  · show ¬ g.IsRoot 0
    rw [Polynomial.IsRoot, hgL, hL0]; exact hx
  · show ¬ g.IsRoot 1
    rw [Polynomial.IsRoot, hgL, hL1]; exact hy

theorem isPreconnected_Uh {n : ℕ} (h : MvPolynomial (Fin n) ℂ) : IsPreconnected (NonvanishingLocus₃ h) :=
  isPreconnected_of_forall_pair (fun x hx y hy => FibreCard_pair h x hx y hy)

theorem FibreCard_locally_const {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (p : E → X)
    (hp : IsCoveringMap p) : IsLocallyConstant (fun x : X => Nat.card (p ⁻¹' {x})) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨_, U, hxU, hU, _, H, hH⟩ := hp x
  filter_upwards [hU.mem_nhds hxU] with x' hx'
  have key : ∀ w : p ⁻¹' U, ((H w).1 : X) = p w := hH
  refine Nat.card_congr
    { toFun := fun e => (H ⟨e.1, show p e.1 ∈ U by rw [e.2]; exact hx'⟩).2
      invFun := fun i => ⟨(H.symm (⟨x', hx'⟩, i)).1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have := key (H.symm (⟨x', hx'⟩, i))
    rw [Homeomorph.apply_symm_apply] at this
    exact this.symm
  · intro e
    apply Subtype.ext
    have hw : H ⟨e.1, show p e.1 ∈ U by rw [e.2]; exact hx'⟩ =
        (⟨x', hx'⟩, (H ⟨e.1, show p e.1 ∈ U by rw [e.2]; exact hx'⟩).2) := by
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      rw [key]; exact e.2
    show ((H.symm (⟨x', hx'⟩, (H ⟨e.1, _⟩).2)) : E) = e.1
    rw [← hw, Homeomorph.symm_apply_apply]
  · intro i
    simp

theorem fibreCard_const {n : ℕ} (h : MvPolynomial (Fin n) ℂ) {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)
    (hp : IsCoveringMap p) : ∃ d : ℕ, ∀ x, Nat.card (p ⁻¹' {x}) = d := by
  have : PreconnectedSpace (NonvanishingLocus₃ h) := Subtype.preconnectedSpace (isPreconnected_Uh h)
  by_cases hne : Nonempty (NonvanishingLocus₃ h)
  · obtain ⟨x0⟩ := hne
    exact ⟨Nat.card (p ⁻¹' {x0}), fun x =>
      (FibreCard_locally_const p hp).apply_eq_of_preconnectedSpace x x0⟩
  · exact ⟨0, fun x => (hne ⟨x⟩).elim⟩

end NonPolarizableAndCovers

end
