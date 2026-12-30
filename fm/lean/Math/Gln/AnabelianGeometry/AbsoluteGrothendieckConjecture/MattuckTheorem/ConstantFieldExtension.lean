import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.ValuesAndClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.ConstantExtension.TorsionClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.ConstantExtension.Basic

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Cv k}
  {k' : Type} [Field k'] [IsAlgClosed k'] [CharZero k'] [Algebra k k'] {X' : Cv k'} {ι : X.F →+* X'.F}

theorem up_ev (hι : IsConstExt k k' ι) (u y : X.F) (p : k[X][X]) :
    aevalAeval (ι u) (ι y) (p.map (mapRingHom (algebraMap k k'))) = ι (aevalAeval u y p) := by
  have h : (aevalAeval (R := k') (ι u) (ι y)).toRingHom.comp (mapRingHom (mapRingHom (algebraMap k k'))) =
      ι.comp (aevalAeval (R := k) u y).toRingHom := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun c => ?_) ?_) ?_
    · simp [hι.const]
    · simp
    · simp
  exact RingHom.congr_fun h p

theorem up_val (hι : IsConstExt k k' ι) (W : Place k X.F) (f : X.F) (c : k) (h : Val W f c) :
    Val (FunctionFieldAdelesRiemannRoch.pt_up hι W) (ι f) (algebraMap k k' c) := by
  unfold Val
  rw [← hι.const, ← map_sub, valuation_lt_one_over_thm hι (FunctionFieldAdelesRiemannRoch.pt_up_over hι W)]
  exact h

theorem good_at_place_constantExtension (hι : IsConstExt k k' ι) (Z : Place k X.F) (u y : X.F) (h : Gd Z u y) :
    Gd (FunctionFieldAdelesRiemannRoch.pt_up hι Z) (ι u) (ι y) where
  u0 := by simpa using up_val hι Z u 0 h.u0
  y0 := by simpa using up_val hι Z y 0 h.y0
  ne := (_root_.map_ne_zero ι).2 h.ne
  eqn := by
    obtain ⟨G, g1, g2⟩ := h.eqn
    refine ⟨G.map (mapRingHom (algebraMap k k')), by rw [up_ev hι, g1, map_zero], ?_⟩
    have := map_mapRingHom_evalEval (algebraMap k k') (derivative G) 0 0
    rw [map_zero] at this
    rw [derivative_map, this]
    exact (_root_.map_ne_zero _).2 g2
  gen := fun f => by
    let e := aevalAeval (R := k') (ι u) (ι y)
    let M : IntermediateField k' X'.F :=
      { carrier := {f | ∃ p q : k'[X][X], e q ≠ 0 ∧ f * e q = e p}
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := fun ⟨p, q, h1, h2⟩ ⟨r, s, h3, h4⟩ => ⟨p * s + r * q, q * s, by
          rw [map_mul]; exact mul_ne_zero h1 h3, by rw [map_add, map_mul, map_mul, map_mul, ← h2, ← h4]; ring⟩
        mul_mem' := fun ⟨p, q, h1, h2⟩ ⟨r, s, h3, h4⟩ => ⟨p * r, q * s, by
          rw [map_mul]; exact mul_ne_zero h1 h3, by rw [map_mul, map_mul, ← h2, ← h4]; ring⟩
        algebraMap_mem' := fun c => ⟨algebraMap k' _ c, 1, by simp, by rw [map_one, mul_one, AlgHom.commutes]⟩
        inv_mem' := fun f ⟨p, q, h1, h2⟩ => by
          by_cases hf : f = 0
          · exact ⟨0, 1, by simp, by simp [hf]⟩
          · exact ⟨q, p, by rw [← h2]; exact mul_ne_zero hf h1, by rw [← h2, inv_mul_cancel_left₀ hf]⟩ }
    have hM := intermediateField_eq_top_of_isConstExt hι M fun f => by
      obtain ⟨p, q, h1, h2⟩ := h.gen f
      exact ⟨p.map (mapRingHom (algebraMap k k')), q.map (mapRingHom (algebraMap k k')), by
        rw [up_ev hι]; exact (_root_.map_ne_zero ι).2 h1, by rw [up_ev hι, up_ev hι, ← map_mul, h2]⟩
    exact (show f ∈ M by rw [hM]; trivial)

variable (X) in
theorem constantFieldExtension_holds : TransferStatement X := by
  intro k' _ _ _ _ X' ι hι
  have ha := KummerClassesFrobenius.KummerConstantExtension.adm (X := X) (X' := X') hι
  refine ⟨FunctionFieldAdelesRiemannRoch.pt_up hι, FunctionFieldAdelesRiemannRoch.pt_up_inj hι, fun W Z => ?_, up_val hι, good_at_place_constantExtension hι, fun τ σ τ' σ' h1 h2 h3 x => ?_⟩
  · have h := (conormProperties_holds k k' X X' ι ha).1 _ _ _ (rep_cl_single_sub_single W Z) (KummerClassesFrobenius.KummerConstantExtension.pull_up hι _)
    rw [FunctionFieldAdelesRiemannRoch.ex_up, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single] at h
    exact eq_of_rep_of_rep h (rep_cl_single_sub_single _ _)
  · have e1 := ((conormProperties_holds k k' X X' ι ha).2.2.2 k' X' _ ((actionOnCurveDatum_holds₂ k' X').2 τ' σ' h2).1).2
    have e2 := ((conormProperties_holds k k X X _ ((actionOnCurveDatum_holds₂ k X).2 τ σ h1).1).2.2.2 k' X' ι ha).2
    have e3 : (σ' : X'.F ≃+* X'.F).toRingHom.comp ι = ι.comp (σ : X.F ≃+* X.F).toRingHom := RingHom.ext h3
    rw [e3, e2] at e1
    exact (DFunLike.congr_fun e1 x).symm

end
end AbsoluteGrothendieck.CurvePlaceCharts
