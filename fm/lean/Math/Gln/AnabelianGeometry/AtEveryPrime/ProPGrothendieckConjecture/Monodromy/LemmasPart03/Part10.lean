import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.CanonicalFormsSeparatePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part10
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part10


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.E
open Filter Topology Function Module Polynomial ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
variable {p : ℕ} [Fact p.Prime] {κ F Γ : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] [IsAlgClosed F] [Group Γ] {r : ℕ} {C : Fin r → IntermediateField κ F}

set_option maxHeartbeats 800000 in
theorem curve_class_action_one_mul_atEveryPrime {ϖ : Γ → κ → κ} {σ : Γ →* Equiv.Perm (Fin r)} {a : Γ → Fin r → RingAut F} {ρ : Γ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)} (h : ∀ i, ∀ z ∈ C i, ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) (sy : ∀ e, AbsoluteGenusZero.IsCurvePermutingAction C (ϖ e) (σ e) (a e) (ρ e)) : 
    (∀ l, ρ 1 l = l) ∧ ∀ e' e l, ρ (e' * e) l = ρ e' (ρ e l) := by
  refine ⟨fun l => funext fun i => Subtype.ext (funext fun v => ?_), fun e' e l => funext ((σ e').surjective.forall.2 ((σ e).surjective.forall.2 fun i => Subtype.ext (funext fun v => ?_)))⟩
  · have y := sy 1
    rw [map_one σ] at y
    let t : Ge (C i) := ⟨.ofRingEquiv (f := (a 1 i).symm) fun z => (a 1 i).symm_apply_eq.2 (by simpa using h i z z.2 1 1), algEquiv_mem_geometric_group _⟩
    exact ((y i).2.2 l (t * v * t⁻¹) v fun z => ((a 1 i).apply_symm_apply _).symm).trans (conj_invariant_of_hasTopPowerWeightCofinally (mem_hasTopPowerWeightCofinally_of_mem_span (l i).2) ..)
  have y := sy (e' * e)
  rw [map_mul σ] at y
  obtain ⟨u', w'⟩ := exists_intertwining_geometric_element_atEveryPrime (sy e') (σ e i) v
  obtain ⟨u, w⟩ := exists_intertwining_geometric_element_atEveryPrime (sy e) i u'
  let t : Ge (C i) := ⟨.ofRingEquiv (f := ((a e i).trans (a e' (σ e i))).trans (a (e' * e) i).symm) fun z => (a (e' * e) i).symm_apply_eq.2 (h i z z.2 e e').symm, algEquiv_mem_geometric_group _⟩
  have ht z : a (e' * e) i (t.1 z) = a e' (σ e i) (a e i z) := (a _ i).apply_symm_apply _
  exact ((y i).2.2 l (t * u * t⁻¹) v (t.1.surjective.forall.2 fun z => by simp [ht, ← w]; exact w' _)).trans ((conj_invariant_of_hasTopPowerWeightCofinally (mem_hasTopPowerWeightCofinally_of_mem_span (l i).2) ..).trans (((sy e' _).2.2 _ u' v w').trans ((sy e i).2.2 l u u' w)).symm)

theorem finite_curve_classes_atEveryPrime [CharZero κ] [Algebra.IsAlgebraic ℚ κ] (h : ∀ i, Cv (C i) ∅) : Module.Finite ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C) :=
  have : ∀ i, Module.Finite ℂ_[p] (Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i))))) := fun i => by
    obtain ⟨_, z, -, -, b2⟩ := AbsoluteGenusZero.completeCurveMapsFreeValues_holds p κ F (C i) ⟨(IsAlgClosed.lift : κ →ₐ[ℚ] PadicAlgCl p).toRingHom⟩ (h i)
    exact .of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] z ∘ₗ Submodule.subtype _) fun u v e => Subtype.ext (b2.injOn (mem_hasTopPowerWeightCofinally_of_mem_span u.2) (mem_hasTopPowerWeightCofinally_of_mem_span v.2) e)
  inferInstance

end ProPGrothendieck.MonodromyTensorLemmas.E
