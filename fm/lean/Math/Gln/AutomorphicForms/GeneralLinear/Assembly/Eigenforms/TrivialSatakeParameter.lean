import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top

theorem t1_one : ∃ d : Form ℚ, ∀ v, Sat v d.φ {1} := by
  obtain ⟨h1, h2⟩ := ideleClassCharacterIsCuspForm_holds ℚ 1 ⟨continuous_const, by simp, by simp⟩
  exact ⟨⟨1, one_pos, _, h1⟩, fun v => h2 v 1 fun t j _ => by simp⟩

theorem s_t1 : St_t1 := by
  intro nz good _ v f δ α hB hR
  refine le_trans (not_lt.1 fun h0 => ?_) (s_WhittakerExponentBound_St_bd0 ℚ f δ hB)
  have h1 := s_WhittakerRays_St_half ℚ v f α hR
  obtain ⟨d, hd⟩ := t1_one
  have hdR := s_WhittakerRays_St_sph ℚ v d {1} (.of_forall fun w => ⟨_, hd w⟩) (hd v) 1 (by simp)
  obtain ⟨S₀, hS₀⟩ := s_ForcedZeros_St_z2 ℚ v f d α 1 hR hdR
  have hfin : {w | ¬ ∃ a, Sat w f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1}.Finite := good.1 _ f rfl (hB.mono fun w ⟨a, h, _⟩ => ⟨a, h⟩)
  obtain ⟨S, hv, hS, hf⟩ : ∃ S : Finset (Pl ℚ), v ∈ S ∧ S₀ ⊆ S ∧ hfin.toFinset ⊆ S :=
    ⟨insert v (S₀ ∪ hfin.toFinset), Finset.mem_insert_self _ _, Finset.subset_union_left.trans (Finset.subset_insert _ _),
      Finset.subset_union_right.trans (Finset.subset_insert _ _)⟩
  have hex : ∀ w, ∃ a, w ∉ S → Sat w f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1 := fun w => by
    by_cases h : ∃ a, Sat w f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1
    · exact h.imp fun _ h _ => h
    · exact ⟨0, fun h' => absurd (hf (hfin.mem_toFinset.2 h)) h'⟩
  choose a ha using hex
  have hPa : Par f S a := fun w hw => (ha w hw).1
  have hPd : Par d S fun _ => {1} := fun w _ => hd w
  obtain ⟨μ, L, hμ, hE, hL⟩ := good.2 f S a hPa fun w hw => (ha w hw).2
  obtain ⟨H, u, hH, hEu⟩ := s_WhittakerExponentBound_St_pairH ℚ f d S a _ hPa hPd
  obtain ⟨u', hu'⟩ := hS₀ S hS a _ hv hPa hPd
  have hq := (numberFieldPlaces_residueCard_holds ℚ).1 v
  have hl : 0 < Real.log (q v) := Real.log_pos (by linarith)
  have hre : (log α / (Real.log (q v) : ℝ)).re = ht v α := by rw [div_ofReal_re, log_re, ht]
  refine nz μ L H u hμ hE hH (fun s hs => (hL s (by linarith)).unique ?_) _ (hre ▸ h0) (hre ▸ h1)
    (hu' H u hH hEu _ (hre ▸ h0) (fun h => ?_) ?_)
  · have e : ∀ b : Multiset ℂ, ten b {1} = b := fun b => by
      simp only [ten, Multiset.map_singleton, mul_one]
      exact (Multiset.bind_singleton b id).trans (Multiset.map_id b)
    simpa only [e] using hEu s hs
  · rw [h] at hre
    simp at hre
    linarith
  · have hq0 : (0 : ℝ) < q v := by linarith
    rw [qs, cpow_def_of_ne_zero (ofReal_ne_zero.2 hq0.ne'), ← ofReal_log hq0.le, mul_neg,
      mul_div_cancel₀ _ (ofReal_ne_zero.2 hl.ne'), Complex.exp_neg, exp_log hR.1, mul_one, mul_inv_cancel₀ hR.1]

end GeneralLinearForms.LanglandsGroupStatements
