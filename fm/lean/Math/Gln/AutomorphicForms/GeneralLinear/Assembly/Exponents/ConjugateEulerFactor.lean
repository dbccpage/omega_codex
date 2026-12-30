import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main GeneralLinearForms.Main.Top

theorem ConjugateEulerFactor.conj_norm_cpow_neg_conj (v : Pl ℚ) (s : ℂ) : conj (qs v (conj s)) = qs v s := by
  have h : ((q v : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg (by unfold q; positivity)]; exact Real.pi_ne_zero.symm
  unfold qs
  rw [← map_neg, cpow_conj _ _ h, conj_conj, conj_ofReal]

theorem ConjugateEulerFactor.eul_twist (a : Multiset ℂ) (e X : ℂ) : eulerFactorPolynomial (a.map (· * e)) X = eulerFactorPolynomial a (e * X) := by
  unfold eulerFactorPolynomial; rw [Multiset.map_map]; simp only [Function.comp_def, mul_assoc]

theorem ConjugateEulerFactor.conj_eul (a : Multiset ℂ) (e X : ℂ) (ha : ∀ z ∈ a, ‖z‖ = 1) (he : ‖e‖ = 1) :
    conj (eulerFactorPolynomial a (e * X)) = eulerFactorPolynomial (a.map (·⁻¹)) (e⁻¹ * conj X) := by
  unfold eulerFactorPolynomial
  rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun z hz => ?_)
  simp only [Function.comp_def, map_sub, map_mul, map_one, inv_eq_conj (ha z hz), inv_eq_conj he]

theorem transferAtInfinityRational_holds : InfinitePlaceStep := by
  intro ex good f hf τ
  have : RankinSelbergDefinitions.AdeleTopologyProperties ℚ := s_Ra_adelesLocallyCompact ℚ
  obtain ⟨g, -, -, h2, h3⟩ := s_ExactTransfers_St_rep ℚ f
  choose l hl using fun σ => (h3 σ).1
  have same : ∀ᶠ w in cofinite, ∃ a, Sat w f.φ a ∧ Sat w g.φ a := hf.mono fun w ⟨a, h, _⟩ => ⟨a, h, h2 w a h⟩
  refine ⟨g, l τ, same, hl τ, ?_⟩
  have hfin : {v | ¬ ∃ a, Sat v f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1}.Finite := hf
  have : ∀ v, ∃ a, v ∉ hfin.toFinset → Sat v f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1 := fun v => by
    by_cases h : ∃ a, Sat v f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1
    · exact h.imp fun _ h _ => h
    · exact ⟨0, fun h' => absurd (hfin.mem_toFinset.2 h) h'⟩
  choose a ha using this
  obtain ⟨M, T, hM, hT⟩ := s_ArchimedeanModels_St_exT ℚ hfin.toFinset
  have ha' := fun v (hv : v ∉ T) => ha v fun h => hv (hT h)
  have vw := global_archimedean_vectors_aux_three ℚ f T a l (fun v hv => (ha' v hv).1) fun σ => ⟨g, same, hl σ⟩
  obtain ⟨j₀, hj⟩ := s_CayleyRelation_St_rel ℚ M T a l hM vw
  obtain ⟨J, ⟨χ, hχ⟩, hJ, -⟩ := deepCharacters_dch_holds M (max j₀ 2) hM.1 (le_max_right _ _)
  have rel := hj _ (le_max_left _ _) χ (hJ χ hχ)
  obtain ⟨N, b, χ', dp, hc, -⟩ := s_MatrixZetaIntegrals_St_T ℚ M _ T χ hM (lt_of_lt_of_le two_pos (le_max_right _ _)) (hJ χ hχ)
  obtain ⟨cu, sat⟩ := ideleClassCharacterIsCuspForm_holds ℚ χ' dp.ch
  let θ : Form ℚ := ⟨1, one_pos, _, cu⟩
  have hθ : ∀ v ∉ T, Sat v θ.φ {DeepCharacters.dc χ v} := fun v hv => sat v _ (hc v hv)
  have he : ∀ v ∉ T, ‖DeepCharacters.dc χ v‖ = 1 := fun v hv => by
    obtain ⟨η, -, -, h⟩ := (adelic_analysis_character_statement ℚ).1 θ
    simpa using (h v _ (hθ v hv)).2
  obtain ⟨t, -, ht, -⟩ := s_ExactTransfers_St_twI ℚ f θ rfl
  obtain ⟨μ, H, hμ, hE, hP⟩ := good.2 t T (fun v => (a v).map (· * DeepCharacters.dc χ v))
    (fun v hv => ht v _ _ (ha' v hv).1 (hθ v hv)) fun v hv z hz => by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
      rw [norm_mul, (ha' v hv).2 w hw, he v hv, one_mul]
  simp only [ConjugateEulerFactor.eul_twist] at hP
  have R := rel H (st H) 1 hP fun s hs => by
    have h := (hP (conj s) (by simpa using hs)).map (starRingEnd ℂ) continuous_conj
    unfold GammaMultiplicativity.LR GammaMultiplicativity.iv st
    convert h using 1
    funext u
    simp only [Function.comp_def, map_inv₀]
    rw [ConjugateEulerFactor.conj_eul _ _ _ (ha' u.1 u.2).2 (he u.1 u.2), ConjugateEulerFactor.conj_norm_cpow_neg_conj]
  intro z hz
  exact ex μ H _ hμ hE R z (Multiset.mem_sum.2 ⟨τ, Finset.mem_univ _, hz⟩)

end GeneralLinearForms.LanglandsGroupStatements
