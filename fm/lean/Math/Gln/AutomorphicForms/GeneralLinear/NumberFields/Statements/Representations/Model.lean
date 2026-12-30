import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Steps

open NumberField RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.MainStatements₂.Scene

theorem flow_split (Z : GaussianFoundations.Flow) : ∃ C : Subgroup Z, IsCompact (C : Set Z) ∧ Nonempty (Z ≃ₜ* Multiplicative ℝ × C) := by
  have k (z : Z) : z ∈ Z.ker ↔ Z.pos z = 0 := Iff.rfl
  have m (z : Z) : Z.phase z ∈ Z.ker := (k _).2 (by rw [Z.phase_apply, Z.pos_mul, Z.pos_real, neg_add_cancel])
  have p (y : Multiplicative ℝ × Z.ker) : Z.pos (Z.real y.1.toAdd * y.2) = y.1.toAdd := by rw [Z.pos_mul, Z.pos_real, (k _).1 y.2.2, add_zero]
  have c := Z.continuous_pos
  have r := Z.continuous_real
  exact ⟨Z.ker, Z.isCompact_ker, ⟨{
    toFun := fun z => (.ofAdd (Z.pos z), ⟨Z.phase z, m z⟩)
    invFun := fun y => Z.real y.1.toAdd * y.2
    left_inv := Z.real_mul_phase
    right_inv := fun y => Prod.ext (p y) (Subtype.ext (by simp only [Z.phase_apply, p, Z.real_neg, inv_mul_cancel_left]))
    map_mul' := fun z z' => Prod.ext (Z.pos_mul z z') (Subtype.ext (map_mul Z.phase z z'))
    continuous_toFun := (continuous_ofAdd.comp c).prodMk (((r.comp c.neg).mul continuous_id).subtype_mk m)
    continuous_invFun := (r.comp (continuous_toAdd.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd) }⟩⟩

open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Descent GeneralLinearForms.MainTheorems₃ in
theorem parametric (t : AdelicTransferComparison.Transfers) (pot : Potential) (M : Model) (P : RealPlace M) : ∃ A : ArchFamily, P.Gives A ∧ Parametric M.fam A := by
  have o := analytic t
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  obtain ⟨G⟩ := frame t pot
  have e := (conclusionsOfTransfersAndPotential₂ t pot).2.2.2
  have h := liftingCondition M
  have fu : Functorial M.fam := functorial_of wreathRulesAndCycleRepresentatives_holds s_dec s_par s_cls s_sat Twisted.s_fac Twisted.s_inf G M
  have n := s_nat s_weil M P h
  obtain ⟨A, g, a⟩ := s_arch s_shifts (fun K _ _ => (o.riemann K).2.1) M P h n
  have fi : FunctorialInf A := s_exInf_of wreathRulesAndCycleRepresentatives_holds s_dec s_cls s_sat M P A h n g
  have sg := s_signs_of wreathRulesAndCycleRepresentatives_holds (tensorPower_ten_holds wreathRulesAndCycleRepresentatives_holds) s_cyc (fun k _ _ g => ((M.ev k).1 g).2.2.2.1) M.fam A fu fi
  obtain ⟨R₀, -, u⟩ := Local.endRec M
  exact ⟨A, g, {
    parameters := ⟨h.isRec, archimedeanParameterUniqueness_holds s_weil s_shifts fun K _ _ => (h.rules K).1, fun K _ _ => ⟨a K, h.sph K, fun R' i p s γ w x hx =>
      ((u K).2.2.2 R' i p s γ w x hx).trans ((u K).2.2.2 _ h.isRec p s γ w x hx).symm⟩⟩
    conductor := EpsilonFactors₂.conductor (AdelicTransferComparison.toBoth t).2 (base t pot) _ h.isRec
    group := ⟨L, _, ‹_›, Θ, Z, N, ι, hE, hA, hι⟩
    localTransfers := fun K E _ _ _ _ _ => ⟨localInduction M P A h n g a fu fi K E, localBaseChange M P A h n g a fu fi K E⟩
    strongArtin := fun K _ _ => strongArtin fu fi (o.riemann K).2.1 (o.riemann K).2.2.1 fun N _ _ _ _ => cuspidal t pot K N
    quarter := quarter fu fi (fun E _ _ _ => (o.transfers ℚ E).2) (e ℚ).2.1.2.2.1 (e ℚ).1.1
    covers := fun K _ _ => ⟨(e K).1.1, (e K).1.2.1, (e K).2.1.1, corollaries t pot K⟩
    functoriality := ⟨fu, fi, fun K _ _ => ⟨(e K).2.2.1, (e K).2.1.2.1, s_liftsRec M h.rules h.named h.well h.good K (h.sph K), lGroupLifts_exact_at_finite_places M h.rules h.well K⟩⟩
    asai := ⟨sg.1, sg.2, s_poles M h⟩
    grandRiemann := fun K _ _ => ⟨(e K).1.2.2.2.1.2.1, (e K).2.2.2.2.2.2⟩
    satoTate := law t pot
    artinType := fun K _ _ => artinType fu fi (fun E _ _ _ => (o.transfers K E).2) (e K).2.1.2.2.1 (e K).2.1.2.2.2 }⟩

end GeneralLinearForms.MainStatements₂.Scene

theorem GeneralLinearForms.MainStatements₂.s_scene : GeneralLinearForms.MainStatements₂.SettingExists := fun t form level shift sum => by
  obtain ⟨M, P, x⟩ := Cuspidal.s_extra t
  obtain ⟨A, g, par⟩ := Scene.parametric t (MainTheorems₃.potential t) M P
  obtain ⟨c, names, act⟩ := GeneralLinearForms.Langlands.s_emb M P (Twisted.s_nat Twisted.s_weil M P (Twisted.liftingCondition M))
  refine ⟨⟨t, form, level, shift, sum, M, P, A, Cuspidal.characterSystemCorrespondenceAllFields_holds Cuspidal.s_char (Cuspidal.s_mem M) M P x, g, par, c, names, fun w a => ?_, Scene.flow_split M.Z⟩⟩
  rw [act, Twisted.ac]
  split_ifs with h h' h'
  exacts [rfl, (h' h).elim, (h h').elim, rfl]
