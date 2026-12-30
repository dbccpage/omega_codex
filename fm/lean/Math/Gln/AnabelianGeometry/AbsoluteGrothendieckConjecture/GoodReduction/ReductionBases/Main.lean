import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.ReductionBases.Basis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.ReductionBases.LinearIndependence

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm)
open AbsoluteGrothendieck.ClassGroupPTorsion.C (poleDivisor₇)
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv)
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {κ : Type} [Field κ] [IsAlgClosed κ] {X : Cv k} {Y : Cv κ}
  (R : ReductionValuationRing X Y)

theorem on_on : On_Cut R := by
  classical
  intro s hs W hW
  obtain ⟨N, u, hu, hf⟩ := existsBasisWithReducedBasis_holds R s hs
  let w := Module.finBasis k W
  choose d hd q hr e using fun l : Fin (Module.finrank k W) => hf (w l : X.F)
  let o : R.O := ∏ l : Fin (Module.finrank k W), ⟨_, hd l⟩
  have ho : R.r o ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => hr l
  have ho0 := on_ne R o ho
  have eo : (o : X.F) = ∏ l : Fin (Module.finrank k W), aeval (s : X.F) (d l) := map_prod R.O.subtype _ _
  let E := LinearMap.range (Finsupp.linearCombination k fun p : ℕ × Fin N => ((s ^ p.1 * u p.2 : R.O) : X.F))
  have h1 : ∀ l : Fin (Module.finrank k W), (o : X.F) * (w l : X.F) ∈ E := fun l => by
    obtain ⟨n, -, e2⟩ := on_expand (s : X.F) (fun i : Fin N => (u i : X.F))
      fun i : Fin N => (∏ m ∈ Finset.univ.erase l, d m) * q l i
    have e3 : (o : X.F) * (w l : X.F) =
        ∑ i : Fin N, aeval (s : X.F) ((∏ m ∈ Finset.univ.erase l, d m) * q l i) * (u i : X.F) := by
      rw [eo, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), mul_assoc, e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_prod, mul_assoc]
    rw [e3, e2]
    exact E.sum_mem fun p _ => E.smul_mem _ ⟨Finsupp.single p 1, by simp⟩
  have h2 : W.map (LinearMap.mulLeft k (o : X.F)) ≤ E := by
    rintro _ ⟨f, hfW, rfl⟩
    have e4 := congrArg (fun z : W => (z : X.F)) (w.sum_repr ⟨f, hfW⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at e4
    rw [← e4, map_sum]
    exact E.sum_mem fun l _ => by
      rw [map_smul]
      exact E.smul_mem _ (h1 l)
  have h3 : Module.finrank k W = Module.finrank k (W.map (LinearMap.mulLeft k (o : X.F))) :=
    (Submodule.equivMapOfInjective (LinearMap.mulLeft k (o : X.F)) (mul_right_injective₀ ho0) W).finrank_eq
  obtain ⟨b, hb, hbW⟩ := on_ind R _ hu _ _ inferInstance h3.le h2
  let v : R.O := ⟨_, on_inv R o ho⟩
  have hv : R.r v ≠ 0 := fun h => by
    have h4 : o * v = 1 := Subtype.ext (mul_inv_cancel₀ ho0)
    have h5 := congrArg R.r h4
    rw [map_mul, h, mul_zero, map_one] at h5
    exact zero_ne_one h5
  have hb2 : LinearIndependent κ fun i : Fin (Module.finrank k W) => R.r (v * b i) := by
    simp only [map_mul]
    exact hb.map' (LinearMap.mulLeft κ (R.r v)) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ hv))
  refine ⟨fun i => v * b i, hb2, Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨f, hfW, e5⟩ := hbW i
    have e6 : (o : X.F)⁻¹ * (b i : X.F) = f := by
      rw [← e5, LinearMap.mulLeft_apply, inv_mul_cancel_left₀ ho0]
    show (o : X.F)⁻¹ * (b i : X.F) ∈ W
    rw [e6]
    exact hfW
  · rw [finrank_span_eq_card (on_indep R _ hb2), Fintype.card_fin]

end
end AbsoluteGrothendieck.ReductionOfPlaces
