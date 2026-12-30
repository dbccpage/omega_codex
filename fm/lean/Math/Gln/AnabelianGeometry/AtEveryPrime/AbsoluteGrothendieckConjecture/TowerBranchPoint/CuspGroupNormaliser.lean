import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspGroupNormaliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.OpenStabilizers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FormKillingGenerator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NonzeroMultiplier
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspidalPlacesStatement


namespace AbsoluteGrothendieck.W82.CuspGroupNormaliser
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CrossedProductTowers.E3
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem no_lead_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (O : Place (Qb p) T.KK) (e : T.E) (he : FixAtEveryPrime T.toPre0AtEveryPrime O e) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) {y : X.F} (hl : LeadAtEveryPrime T.toPre0AtEveryPrime O (conjugateSubgroup₄AtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) W) (kernelConj₂AtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) y)) :
    LeadAtEveryPrime T.toPre0AtEveryPrime O W y := by
  intro w a1 w' a2 g g' a3 a4 a5 a6
  have := (h.h.gal X A T.toPre0AtEveryPrime W hW).1
  obtain ⟨h1, Dx, hD, -⟩ := h.h.om X A T W hW
  obtain ⟨b1, b2⟩ := ((h1 w a1).2 g a3).2.2.2.2 e _ _ Dx hD (e3_tr_cond_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) W w)
  obtain ⟨c1, c2⟩ := ((h1 w' a2).2 g' a4).2.2.2.2 e _ _ Dx hD (e3_tr_cond_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) W w')
  have t : ∀ u : X.F → ℂ_[p], e3_tr_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) u (kernelConj₂AtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) y) = 0 ↔ u y = 0 := fun u => by
    rw [(e3_tr_cond_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) W u y _ (inl_kernelConj_atEveryPrime _ y)).2, mul_eq_zero, or_iff_right fun h0 => by
      have := e3_chi_mul (galoisComponent₂AtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A)) (galoisComponent₂AtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A))⁻¹
      rw [mul_inv_cancel, e3_chi_one, h0, zero_mul] at this
      exact one_ne_zero this]
    exact map_eq_zero (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (galoisComponent₂AtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A)))
  obtain ⟨d1, d2⟩ := (G3.valuation_lt_iff_valuation_div_lt_one _ _ _).mp (hl _ b1 _ c1 _ _ b2 c2 ((t w).mpr a5) fun h0 => a6 ((t w').mp h0))
  rw [mul_div_mul_right _ _ (right_ne_zero_of_mul d1), ← map_div₀, valuation_lt_one_iff_eq_zero_or_inv_notMem₅, ← map_inv₀, ← he, map_eq_zero,
    ← valuation_lt_one_iff_eq_zero_or_inv_notMem₅] at d2
  exact (G3.valuation_lt_iff_valuation_div_lt_one _ _ _).mpr ⟨fun h0 => d1 (by rw [h0, map_zero, zero_mul]), d2⟩

theorem no_cont_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) : Continuous (semidirectConjOnKernelAtEveryPrime f) := by
  have h1 : Continuous (A.ρ1 f.right) := A.cont.comp (continuous_const.prodMk continuous_id)
  have h2 : (semidirectConjOnKernelAtEveryPrime f : X.F → X.F) = fun v => f.left * A.ρ1 f.right v * f.left⁻¹ := funext fun v => kernelConj_eq_left_mul_action_mul_inv_atEveryPrime f v
  rw [h2]
  fun_prop

theorem no_main_atEveryPrime (h : InAtEveryPrime p) (hsep : ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (_ : 2 ≤ X.n) (c c' : Fin X.n) (t t' : X.F)
    (_ : Cyc (t * X.x c * t⁻¹) ≠ Cyc (t' * X.x c' * t'⁻¹)), ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧
      ∃ y ∈ Cyc (t * X.x c * t⁻¹) ⊓ W, ∃ y' ∈ Cyc (t' * X.x c' * t'⁻¹) ⊓ W, ∃ w ∈ WeightOneHomomorphismsAtEveryPrime A W, ∃ w' ∈ WeightOneHomomorphismsAtEveryPrime A W,
        w y = 0 ∧ w y' ≠ 0 ∧ w' y ≠ 0 ∧ w' y' = 0) : NormStatementAtEveryPrime p := by
  intro X A c t T O hn hP e he
  have h1 : ∀ f : ArithSemidirectProduct₂AtEveryPrime A, ∃ t' : X.F, ∀ a ∈ Cyc (t * X.x c * t⁻¹), kernelConj₂AtEveryPrime f a ∈ Cyc (t' * X.x c * t'⁻¹) := fun f => by
    obtain ⟨ε, e1, e2, e3⟩ := A.marked c
    obtain ⟨s, hs⟩ := e3 f.right
    refine ⟨f.left * A.ρ1 f.right t * s, fun a ha => ?_⟩
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le_of_mem ?_)
      (Subgroup.isClosed_topologicalClosure _) (map_mem_cyc_map₂ (semidirectConjOnKernelAtEveryPrime f) (no_cont_atEveryPrime f) ha)
    have e4 := conj_mem_cyc_conj_of_mem₄ (f.left * A.ρ1 f.right t * s) ((h.pow X (X.x c) _).1.mpr ⟨_, ε, e1, e2, rfl⟩ :
      ε (Multiplicative.ofAdd ((padicCyclotomicChar (f.right : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) ∈ Cyc (X.x c))
    change kernelConj₂AtEveryPrime f _ ∈ Cyc _
    convert e4 using 1
    rw [kernelConj_eq_left_mul_action_mul_inv_atEveryPrime, map_mul, map_mul, map_inv, hs]
    group
  obtain ⟨t', h2⟩ := h1 (e : ArithSemidirectProduct₂AtEveryPrime A)
  have hx := self_cyc (t * X.x c * t⁻¹)
  have hx1 : kernelConj₂AtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) (t * X.x c * t⁻¹) ≠ 1 := fun h0 => conj_ne_one_of_ne_one_atEveryPrime (cuspElement_ne_one_atEveryPrime X c) (by
    rw [← kernelConj_inv_kernelConj_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) (t * X.x c * t⁻¹), h0]
    exact map_one (semidirectConjOnKernelAtEveryPrime _))
  have h3 : ∀ b ∈ Cyc (t' * X.x c * t'⁻¹), kernelConj₂AtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A)⁻¹ b ∈ Cyc (t * X.x c * t⁻¹) := fun b hb => by
    have h4 := map_mem_cyc_map₂ (semidirectConjOnKernelAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A)⁻¹) (no_cont_atEveryPrime _) (h2 _ hx)
    rw [show semidirectConjOnKernelAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A)⁻¹ (kernelConj₂AtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) (t * X.x c * t⁻¹)) = _ from kernelConj_inv_kernelConj_atEveryPrime _ _] at h4
    exact (h.cen X c t _ hx (conj_ne_one_of_ne_one_atEveryPrime (cuspElement_ne_one_atEveryPrime X c))).2.1 _ h4 (map_mem_cyc_map₂ (semidirectConjOnKernelAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A)⁻¹) (no_cont_atEveryPrime _) hb)
  have h5 : Cyc (t * X.x c * t⁻¹) = Cyc (t' * X.x c * t'⁻¹) := by
    by_contra hne
    obtain ⟨W, b1, y, b2, y', b3, w, b4, w', b5, b6, b7, b8, b9⟩ := hsep X A hn c c t t' hne
    obtain ⟨g, hg⟩ := exists_characterDifferential_atEveryPrime h.h.gal h.h.om T b1 b4
    obtain ⟨g', hg'⟩ := exists_characterDifferential_atEveryPrime h.h.gal h.h.om T b1 b5
    have he' : FixAtEveryPrime T.toPre0AtEveryPrime O e⁻¹ := fun a => by
      rw [he (T.act e⁻¹ a), ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    have c1 := no_lead_atEveryPrime h T O e⁻¹ he' b1 (hP _ (isOpen_conj_and_conj_form_mem_atEveryPrime h.h.conj T _ b1 b4).1 _ ⟨h3 y' b3.1, by
      change kernelConj₂AtEveryPrime _ (kernelConj₂AtEveryPrime _ y') ∈ W
      rw [kernelConj_inv_kernelConj_atEveryPrime]
      exact b3.2⟩)
    exact lt_asymm (hP W b1 y b2 w b4 w' b5 g g' hg hg' b6 b8) (c1 w' b5 w b4 g' g hg' hg b9 b7)
  intro a ha
  rw [h5, W77.cjAtEveryPrime, ← kernelConj_eq_left_mul_action_mul_inv_atEveryPrime]
  exact h2 a ha

end

end AbsoluteGrothendieck.W82.CuspGroupNormaliser
