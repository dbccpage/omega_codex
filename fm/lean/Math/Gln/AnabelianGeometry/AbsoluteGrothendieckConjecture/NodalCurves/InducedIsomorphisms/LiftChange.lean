import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.KummerTransport

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F E J F' E' J' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E]
  [TopologicalSpace E] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [Group E'] [TopologicalSpace E']
  {C : Cv p F E J} {C' : Cv p F' E' J'}
  {ι : F →* E} {ι' : F' →* E'} {ψ ψ1 : C.M ≃+* C'.M} {T T1 : Fx C.π ≃+* Fx C'.π} {Θ : E ≃* E'} {φ : F ≃* F'}
  {ε : ℕ → Qb p} {pr : E →* padicAbsGaloisGroup p} {pr' : E' →* padicAbsGaloisGroup p} {y : J → F} {y' : J' → F'} {h h' : ℤ_[p]} {g g' : ℕ}

theorem as_adj1 (hC' : C'.IsCurveGaloisGroup ε ι' pr' y' h' g') (hL : towerIsoInducesGroupIsos C C' ι ι' ψ T Θ φ) (d : F') :
    ∃ T2 : Fx C.π ≃+* Fx C'.π, towerIsoInducesGroupIsos C C' ι ι' ψ T2 (Θ.trans (MulAut.conj (ι' d))) (φ.trans (MulAut.conj d)) := by
  have := as_adj hC' hL d⁻¹
  rw [inv_inv d] at this
  exact ⟨_, this⟩

theorem curve_action_geometric_mul (hC : C.IsCurveGaloisGroup ε ι pr y h g) (d : F) (e : E) (z : C.M) : C.a (ι d * e) z = C.a e z := by
  have h3 := hC.2.2.2.2.2.2.2.2.1
  apply (algebraMap C.M (Fx C.π)).injective
  rw [← h3 (ι d * e) z, map_mul, RingAut.mul_apply, h3 e z]
  exact tower_action_kernel_fixes_base_field hC d _

theorem fieldIso_eq_of_conj_lift (hC' : C'.IsCurveGaloisGroup ε ι' pr' y' h' g') (d : F') (o : C.OverT C' ψ T) (s1 : ProPCurveIsomorphisms.Semi p 1 ψ1)
    (o1 : C.OverT C' ψ1 T1) (c1 : ∀ γ : E, C.ConjugatesAction C' T1 γ (ι' d * Θ γ * (ι' d)⁻¹))
    (u : ∀ T1 : Fx C.π ≃+* Fx C'.π, C.SemiT C' 1 T1 → (∀ γ : E, C.ConjugatesAction C' T1 γ (Θ γ)) → T1 = T) : ψ1 = ψ := by
  have o2 : C.OverT C' ψ1 (T1.trans (C'.Φ (ι' d⁻¹))) := fun z => by
    rw [RingEquiv.trans_apply, o1 z, tower_action_kernel_fixes_base_field hC']
  have e := u _ (tower_semilinear_of_semilinear_of_over s1 o2) fun γ z => by
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, c1 γ z, ← RingAut.mul_apply, ← RingAut.mul_apply,
      ← map_mul, ← map_mul, map_inv ι', mul_assoc (ι' d), inv_mul_cancel_left]
  refine RingEquiv.ext fun z => (algebraMap C'.M (Fx C'.π)).injective ?_
  rw [← o2, e, o]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
