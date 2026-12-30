import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.InfinitePlaces.FromEveryForm

open RamanujanSelberg

namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

theorem liftingCondition (M : Model) : AsaiModelHypotheses M := by
  have r := s_rules M
  have n := descentParameterListMatch_holds₂ M r (embeddings_match_places M r)
  have w := s_well s_pos M r n
  have g := s_good s_pos M r n w
  have b := s_base M r n w g
  refine ⟨r, n, w, g, b, ⟨fun K _ _ p t Y γ h => ?_, fun K _ _ p t v γ h hv => ?_, fun K E _ _ _ _ _ p t γ h => (b K E γ h).2 p t⟩, s_sph M r n w g⟩
  · obtain ⟨φ, hφ⟩ := (M.aut K γ).1 ((r K).1.sat Y γ h).1
    obtain ⟨J, hJ⟩ := ((r K).2.2.2 p).1.hom t
    obtain ⟨ρ, c, un, e⟩ := ((r K).2.2.1.dim φ γ Y hφ h).1
    exact ⟨ρ.comp J.toMonoidHom, c.comp J.continuous, fun _ => un _, fun x => by rw [w K φ γ hφ]; exact (e _).trans (hJ φ x).symm⟩
  · obtain ⟨φ, hφ⟩ := (M.aut K γ).1 h
    rw [w K φ γ hφ]
    exact (((n K).2 p t).2 v hv).2 φ γ hφ

theorem frame (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) (hI : FormsAsCovers.Summit.Tempered.KnownAtInfinity)
    (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms) (hK : AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F) (hC : FormsAsCovers.Statement.Complete Q)
    (hB : FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ)) : Nonempty Frame4 := by
  have : AutomorphicGLn.Statement.IsImaginaryQuadratic (CyclotomicField 4 ℚ) := FormsAsCovers.Close.isImaginaryQuadratic
  have c := (H hI).2 Q F hK hC hB
  have g := (H hI).1 _ (F (CyclotomicField 4 ℚ)) (hK.2 _).1
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  have Λ (E : Type) [Field E] [NumberField E] : LanglandsGroupTheory.Labels N E := (FiniteCoverTheory.Main.setting.labels hE hA hι E).1.some
  exact ⟨Link.I.frame4 Link.R.real hI hK hC hB c g hE hA Λ hι.choose_spec.1 hι.choose_spec.2⟩

theorem functorial_of (l1 : WreathRulesAndCycleRepresentatives) (l3 : St_dec) (l4 : St_par) (l5 : St_cls) (l6 : St_sat) (l7 : St_fac) (l8 : St_inf) (F : Frame4) (M : Model) : Functorial M.fam :=
  have h := liftingCondition M
  have gl := l4 l1 M h
  have ⟨br, cl⟩ := l5 l1 l3 M h gl
  fun K N _ _ _ _ _ _ D => ⟨cl K N D, fun m r c =>
    have ⟨γ, wa, rk, e⟩ := gl K N D m r c
    have ⟨Y, hY, s⟩ := l6 l3 M h br K N D m r γ wa e
    ⟨Y, γ, hY, rk Y hY, s, l7 l3 M h br K N D m r γ wa e, l8 F M h K N D (cl K N D) m r Y γ c hY s, e⟩⟩

theorem joinTwisted_of (m : Frame4 → ∀ M, AsaiModelHypotheses M → EndTwisted)
    (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : JoinTwisted := fun hI Q F hK hC hB t =>
  (s_model s_usual s_mean t fun K _ _ => have a := Link.joinAll_of H hI Q F hK hC hB K; ⟨(a.2 t).1.1, (a.1 (t ℚ K).1 (t ℚ K).2).2⟩).elim fun M =>
    (frame H hI Q F hK hC hB).elim fun G => m G M (liftingCondition M)

end GeneralLinearForms.Twisted
