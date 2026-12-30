import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedSections.CharacterSections

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalInducedModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation GeneralLinearForms.Proofs₂.LocalZetaLinearCombination GeneralLinearForms.Proofs₂.LocalModelTranslateLevel GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem smallT (hbas : AdelicAnalysis.St_bas) (hq1 : NumberFieldPlaces.St_q1) (v : Pl k) (ρ : ℝ) (hρ : 0 < ρ) : ∃ t₁ : v.adicCompletion k, t₁ ≠ 0 ∧ ‖t₁‖ < 1 ∧ ‖t₁‖ ≤ ρ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h : Valued.v (π : v.adicCompletion k) = WithZero.exp (-(1 : ℤ)) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have ne : (π : v.adicCompletion k) ≠ 0 := fun e => by rw [e, map_zero] at h; exact WithZero.exp_ne_zero.symm h
  have hn : ‖(π : v.adicCompletion k)‖ = q v ^ (-(1 : ℤ)) := (((hbas k).nrm v _).2.1 1).1 h
  have hq : 2 ≤ q v := (hq1 k).1 v
  have hr1 : ‖(π : v.adicCompletion k)‖ < 1 := by
    rw [hn, _root_.zpow_neg, zpow_one]; exact inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hρ hr1
  refine ⟨(π : v.adicCompletion k) ^ (N + 1), pow_ne_zero _ ne, ?_, ?_⟩
  · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hr1 (by omega)
  · rw [norm_pow, pow_succ]
    have : ‖(π : v.adicCompletion k)‖ ^ N * ‖(π : v.adicCompletion k)‖ ≤ ‖(π : v.adicCompletion k)‖ ^ N * 1 := mul_le_mul_of_nonneg_left hr1.le (pow_nonneg (norm_nonneg _) _)
    linarith

theorem lamAct' (hlamL : WhittakerFunctionalUniqueLinear) (hkcj : CongruenceSubgroupConjugate) (hljC : LocallyConstantOfHasLevel) {v : Pl k} (c : k) (t : v.adicCompletion k) (ht : t ≠ 0) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (hF : HasLevelAlong v (MonoidHom.id _) t F)
    (w : GL (Fin n) (v.adicCompletion k) → ℂ) (hw : ∀ g, IsLam v c (fun x => F (x * g)) (w g)) {α : Type} (s : Finset α) (a : α → ℂ) (p : α → GL (Fin n) (v.adicCompletion k)) :
    Continuous (∑ x ∈ s, a x • fun g => F (g * p x)) ∧ IsLam v c (∑ x ∈ s, a x • fun g => F (g * p x)) (∑ x ∈ s, a x * w (p x)) := by
  have hc : ∀ x, Continuous fun g => F (g * x) := fun x => by
    obtain ⟨t', ht', h⟩ := exists_level_translate hkcj t ht F hF x
    exact (hljC k v n t' _ ht' h).continuous
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact continuous_zero, ⟨0, fun r _ J ν _ _ => by simp [eN]⟩⟩
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact ⟨((hc (p x)).const_smul _).add ih.1, (hlamL k v n c _ _ (w (p x)) _ (a x) (hc (p x)) ih.1 (hw (p x))).2.1 ih.2⟩

theorem ofFnGetD (L : List ℂ) (h : L.length = n) : List.ofFn (fun i : Fin n => L.getD i.val 0) = L := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem _ _ h2]

theorem ThX_one (v : Pl k) (S : Finset (Pl k)) : ThX v S (fun _ => 1) (fun _ _ => 1) (fun _ => 1) := by
  intro i
  refine ⟨⟨continuous_const, fun z => by simp, fun x => rfl⟩, fun u _ t j _ => by simp, fun t => rfl⟩

theorem powerSystem_one {A : ℕ} (s : ℕ) (z : Fin A → ℝ) : shiftedPowerSystem (k := k) (fun _ _ => 1) s z = pw z := by
  funext u; simp [shiftedPowerSystem, pw]

end GeneralLinearForms.Proofs₂.LocalInducedModel
