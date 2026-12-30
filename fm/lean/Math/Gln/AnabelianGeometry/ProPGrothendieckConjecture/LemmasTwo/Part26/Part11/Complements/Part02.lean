import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
open Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem multiplierWeight_of_finitelyGeneratedGroupWeights (wh : FinitelyGeneratedGroupWeights) : MultiplierWeightStatement := by
  intro p _ g K κ P E _ _ _ _ _ _ _ _ _ _ _ j π a b p2 xt hg pa lm
  obtain ⟨Q, E', _, _, _, _, _, _, r, φ, jq, πq, up, φc, φs, fj, fp, xq, pro, sf, fac⟩ := exists_proP_quotient_extension₂ (p := p) xt hg pa
  let Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := Q, g := g, a := r ∘ a, b := r ∘ b, odd := p2, pro := pro, sf := sf }
  obtain ⟨k', hk, -⟩ := k_act xq
  obtain ⟨μ, cμ, h2⟩ := exists_multiplier_actsOnSecondHomologyBy Y (jq := jq) (πq := πq) (k' := k') xq hk
  refine ⟨μ, ⟨cμ, fun e c hc l m cl cm => ?_⟩, placeWeight_hi Y xt xq hk up φc φs fj fp (wh p K κ P E _ j π (Sum.elim a b) p2 xt (fun V c m => k_gen pa V c (fun i => m (.inl i)) (fun i => m (.inr i)) (·.elim0)) lm) h2⟩
  obtain ⟨l', cl', el⟩ := fac l cl
  obtain ⟨m', cm', em⟩ := fac m cm
  have rc : ∀ x, k' (φ e) (r x) = r (c x) := fun x => xq.2.1 (by rw [← fj, hc, map_mul, map_mul, map_inv, fj, hk])
  have := (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul (r ∘ a) (r ∘ b) (k' (φ e)) _).1 (h2 (φ e)) l' m' cl' cm'
  rw [fp] at this
  simpa only [om, comp_apply, rc, el, em] using this
end ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
