import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspidalPlacesStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.LeadingForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.OpenStabilizers

namespace AbsoluteGrothendieck.W82.CuspGroupNormaliser
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.CrossedProductTowers.E3
variable {X : Ctx p} {A : Arith X}

theorem no_lead (h : In p) (T : Pre A) (O : Place (Qb p) T.KK) (e : T.E) (he : Fix T.toPre0 O e) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) {y : X.F} (hl : Lead T.toPre0 O (conjugateSubgroup₄ (e : ArithSemidirectProduct₂ A) W) (kernelConj₂ (e : ArithSemidirectProduct₂ A) y)) :
    Lead T.toPre0 O W y := by
  intro w a1 w' a2 g g' a3 a4 a5 a6
  have := (h.h.gal X A T.toPre0 W hW).1
  obtain ⟨h1, Dx, hD, -⟩ := h.h.om X A T W hW
  obtain ⟨b1, b2⟩ := ((h1 w a1).2 g a3).2.2.2.2 e _ _ Dx hD (e3_tr_cond (e : ArithSemidirectProduct₂ A) W w)
  obtain ⟨c1, c2⟩ := ((h1 w' a2).2 g' a4).2.2.2.2 e _ _ Dx hD (e3_tr_cond (e : ArithSemidirectProduct₂ A) W w')
  have t : ∀ u : X.F → ℂ_[p], e3_tr (e : ArithSemidirectProduct₂ A) u (kernelConj₂ (e : ArithSemidirectProduct₂ A) y) = 0 ↔ u y = 0 := fun u => by
    rw [(e3_tr_cond (e : ArithSemidirectProduct₂ A) W u y _ (inl_kernelConj _ y)).2, mul_eq_zero, or_iff_right fun h0 => by
      have := e3_chi_mul (galoisComponent₂ (e : ArithSemidirectProduct₂ A)) (galoisComponent₂ (e : ArithSemidirectProduct₂ A))⁻¹
      rw [mul_inv_cancel, e3_chi_one, h0, zero_mul] at this
      exact one_ne_zero this]
    exact map_eq_zero (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (galoisComponent₂ (e : ArithSemidirectProduct₂ A)))
  obtain ⟨d1, d2⟩ := (G3.valuation_lt_iff_valuation_div_lt_one _ _ _).mp (hl _ b1 _ c1 _ _ b2 c2 ((t w).mpr a5) fun h0 => a6 ((t w').mp h0))
  rw [mul_div_mul_right _ _ (right_ne_zero_of_mul d1), ← map_div₀, valuation_lt_one_iff_eq_zero_or_inv_notMem₅, ← map_inv₀, ← he, map_eq_zero,
    ← valuation_lt_one_iff_eq_zero_or_inv_notMem₅] at d2
  exact (G3.valuation_lt_iff_valuation_div_lt_one _ _ _).mpr ⟨fun h0 => d1 (by rw [h0, map_zero, zero_mul]), d2⟩

theorem no_cont (f : ArithSemidirectProduct₂ A) : Continuous (semidirectConjOnKernel f) := by
  have h1 : Continuous (A.ρ1 f.right) := A.cont.comp (continuous_const.prodMk continuous_id)
  have h2 : (semidirectConjOnKernel f : X.F → X.F) = fun v => f.left * A.ρ1 f.right v * f.left⁻¹ := funext fun v => kernelConj_eq_left_mul_action_mul_inv f v
  rw [h2]
  fun_prop

theorem no_main (h : In p) (hsep : ∀ (X : Ctx p) (A : Arith X) (_ : 2 ≤ X.n) (c c' : Fin X.n) (t t' : X.F)
    (_ : Cyc (t * X.x c * t⁻¹) ≠ Cyc (t' * X.x c' * t'⁻¹)), ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧
      ∃ y ∈ Cyc (t * X.x c * t⁻¹) ⊓ W, ∃ y' ∈ Cyc (t' * X.x c' * t'⁻¹) ⊓ W, ∃ w ∈ WeightOneHomomorphisms A W, ∃ w' ∈ WeightOneHomomorphisms A W,
        w y = 0 ∧ w y' ≠ 0 ∧ w' y ≠ 0 ∧ w' y' = 0) : NormStatement p := by
  intro X A c t T O hn hP e he
  have h1 : ∀ f : ArithSemidirectProduct₂ A, ∃ t' : X.F, ∀ a ∈ Cyc (t * X.x c * t⁻¹), kernelConj₂ f a ∈ Cyc (t' * X.x c * t'⁻¹) := fun f => by
    obtain ⟨ε, e1, e2, e3⟩ := A.marked c
    obtain ⟨s, hs⟩ := e3 f.right
    refine ⟨f.left * A.ρ1 f.right t * s, fun a ha => ?_⟩
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le_of_mem ?_)
      (Subgroup.isClosed_topologicalClosure _) (map_mem_cyc_map₂ (semidirectConjOnKernel f) (no_cont f) ha)
    have e4 := conj_mem_cyc_conj_of_mem₄ (f.left * A.ρ1 f.right t * s) ((h.pow X (X.x c) _).1.mpr ⟨_, ε, e1, e2, rfl⟩ :
      ε (Multiplicative.ofAdd ((padicCyclotomicChar (f.right : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) ∈ Cyc (X.x c))
    change kernelConj₂ f _ ∈ Cyc _
    convert e4 using 1
    rw [kernelConj_eq_left_mul_action_mul_inv, map_mul, map_mul, map_inv, hs]
    group
  obtain ⟨t', h2⟩ := h1 (e : ArithSemidirectProduct₂ A)
  have hx := self_cyc (t * X.x c * t⁻¹)
  have hx1 : kernelConj₂ (e : ArithSemidirectProduct₂ A) (t * X.x c * t⁻¹) ≠ 1 := fun h0 => conj_ne_one_of_ne_one (cuspElement_ne_one X c) (by
    rw [← kernelConj_inv_kernelConj (e : ArithSemidirectProduct₂ A) (t * X.x c * t⁻¹), h0]
    exact map_one (semidirectConjOnKernel _))
  have h3 : ∀ b ∈ Cyc (t' * X.x c * t'⁻¹), kernelConj₂ (e : ArithSemidirectProduct₂ A)⁻¹ b ∈ Cyc (t * X.x c * t⁻¹) := fun b hb => by
    have h4 := map_mem_cyc_map₂ (semidirectConjOnKernel (e : ArithSemidirectProduct₂ A)⁻¹) (no_cont _) (h2 _ hx)
    rw [show semidirectConjOnKernel (e : ArithSemidirectProduct₂ A)⁻¹ (kernelConj₂ (e : ArithSemidirectProduct₂ A) (t * X.x c * t⁻¹)) = _ from kernelConj_inv_kernelConj _ _] at h4
    exact (h.cen X c t _ hx (conj_ne_one_of_ne_one (cuspElement_ne_one X c))).2.1 _ h4 (map_mem_cyc_map₂ (semidirectConjOnKernel (e : ArithSemidirectProduct₂ A)⁻¹) (no_cont _) hb)
  have h5 : Cyc (t * X.x c * t⁻¹) = Cyc (t' * X.x c * t'⁻¹) := by
    by_contra hne
    obtain ⟨W, b1, y, b2, y', b3, w, b4, w', b5, b6, b7, b8, b9⟩ := hsep X A hn c c t t' hne
    obtain ⟨g, hg⟩ := exists_characterDifferential h.h.gal h.h.om T b1 b4
    obtain ⟨g', hg'⟩ := exists_characterDifferential h.h.gal h.h.om T b1 b5
    have he' : Fix T.toPre0 O e⁻¹ := fun a => by
      rw [he (T.act e⁻¹ a), ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    have c1 := no_lead h T O e⁻¹ he' b1 (hP _ (isOpen_conj_and_conj_form_mem h.h.conj T _ b1 b4).1 _ ⟨h3 y' b3.1, by
      change kernelConj₂ _ (kernelConj₂ _ y') ∈ W
      rw [kernelConj_inv_kernelConj]
      exact b3.2⟩)
    exact lt_asymm (hP W b1 y b2 w b4 w' b5 g g' hg hg' b6 b8) (c1 w' b5 w b4 g' g hg' hg b9 b7)
  intro a ha
  rw [h5, W77.cj, ← kernelConj_eq_left_mul_action_mul_inv]
  exact h2 a ha

end
end AbsoluteGrothendieck.W82.CuspGroupNormaliser
