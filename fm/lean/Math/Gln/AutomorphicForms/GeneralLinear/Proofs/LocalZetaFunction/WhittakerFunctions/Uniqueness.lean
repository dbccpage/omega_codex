import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.CongruenceFactorization
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedSections.BigCellSection

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerFunctionUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition (uni_mul uni_inv)
open GeneralLinearForms.Proofs₂.LongWeylElement (conj_apply longWeylElement_mul_self)
open GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter (torusChar_multiplicative torusChar_trivial_on_congruence e0Spec)

theorem unipotent_eq_of_longestElement_mul_eq {R : Type} [CommRing R] {n : ℕ} {y y₁ y' : GL (Fin n) R} {t : Fin n → Rˣ} (hy : Uni y) (hy₁ : Uni y₁) (hy' : Uni y')
    (e : wl n * y = y₁ * dg t * wl n * y') : y = y' := by
  have e1 : wl n * (y * y'⁻¹) * wl n = y₁ * dg t := by
    calc wl n * (y * y'⁻¹) * wl n = wl n * y * y'⁻¹ * wl n := by group
      _ = y₁ * dg t * (wl n * wl n) := by rw [e]; group
      _ = _ := by rw [longWeylElement_mul_self, mul_one]
  have hz := uni_mul hy (uni_inv hy')
  have e2 : wl n * (y * y'⁻¹) * wl n = 1 := by
    ext a b
    rcases le_or_gt a b with h | h
    · rw [conj_apply, hz _ _ (Fin.rev_le_rev.2 h), Units.val_one, Matrix.one_apply]
      simp only [Fin.rev_inj]
    · rw [e1, Units.val_one, Matrix.one_apply_ne h.ne']
      show (y₁.val * diagonal _ : Matrix (Fin n) (Fin n) R) a b = 0
      rw [mul_diagonal, hy₁ a b h.le, if_neg h.ne', zero_mul]
  have e3 : y * y'⁻¹ = 1 := by
    calc y * y'⁻¹ = (wl n * wl n) * (y * y'⁻¹) * (wl n * wl n) := by rw [longWeylElement_mul_self]; group
      _ = wl n * (wl n * (y * y'⁻¹) * wl n) * wl n := by group
      _ = 1 := by rw [e2, mul_one, longWeylElement_mul_self]
  exact mul_inv_eq_one.1 e3

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem sup_le (Bs : AdeleComponentProperties k) {t₁ : v.adicCompletion k} {y : GL (Fin n) (v.adicCompletion k)} (h : ∀ a b, a ≠ b → ‖y.val a b‖ ≤ ‖t₁‖) : ‖sup 0 y‖ ≤ ‖t₁‖ := by
  unfold sup
  refine GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl.norm_sum_le_ultrametric Bs _ _ (norm_nonneg _) fun a _ => GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl.norm_sum_le_ultrametric Bs _ _ (norm_nonneg _) fun b _ => ?_
  split_ifs with e
  · exact h a b fun e' => by subst e'; omega
  · simp

theorem main : AdelicAnalysis.St_bas → GodementJacquet.St_nu → UnipotentSubgroupsCompact → St_e0 → CellVectorWhittakerLaurent → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → RecurrencesAndSeparation.CoefficientTranslationLinearity → WhittakerValueAtOneNonzero := by
  intro bas nu nrE e0 wbL _ _ lcF _ _ _ _ _ _ _ ljC _ k _ _ v n c t₁ ξ c0 t0 t1 hc1 hψ β hβ
  have : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have hM : ChM v (chX v ξ (List.ofFn β)) := torusChar_multiplicative v ξ _ (by
    rw [List.mem_ofFn]; rintro ⟨i, hi⟩; exact hβ i hi)
  have h1 := torusChar_trivial_on_congruence bas v ξ (List.ofFn β) t₁ t1 hc1
  obtain ⟨⟨U, hU, hCT⟩, hLj⟩ := e0Spec (n := n) nrE e0 v t₁ t0 t1 _ hM h1
  obtain ⟨r₀, hr⟩ := (wbL k v n c t₁ ξ c0 t0 t1 hc1).1 β hβ 1
  obtain ⟨J, hJ, hJc⟩ := (nrE k v n).1 r₀
  obtain ⟨ν, hν⟩ := nu _ n J hJc
  rw [← hr r₀ le_rfl J ν hJ hν]
  have hq : (q v : ℂ) ≠ 0 := by
    have := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc.q_gt v
    exact_mod_cast (by linarith : (0 : ℝ) < q v).ne'
  refine mul_ne_zero (zpow_ne_zero _ hq) ?_
  set E := E0 (n := n) v t₁ (chX v ξ (List.ofFn β)) with hE
  set S : Set (GL (Fin n) (v.adicCompletion k)) := {y | E (wl n * y) ≠ 0} with hS
  have hSo : IsOpen S := ((ljC k v n t₁ E t0 hLj) {0}ᶜ).preimage (continuous_const.mul continuous_id)
  have key : ∀ y, Uni y → E (wl n * y * 1) * conj (psN v c y) = S.indicator (fun _ => (1 : ℂ)) y := by
    intro y hy
    rw [mul_one]
    by_cases hs : y ∈ S
    · rw [Set.indicator_of_mem hs]
      obtain ⟨y₁, t, y', hy', hy₁, e⟩ := hCT.sup _ hs
      have hyy := unipotent_eq_of_longestElement_mul_eq hy hy₁ ((hU y').1 hy').1 e
      rw [hCT.one y (hyy ▸ hy'), one_mul]
      unfold psN
      rw [hψ _ (sup_le (bas k) ((hU y).1 (hyy ▸ hy')).2), map_one]
    · rw [Set.indicator_of_notMem hs, not_not.1 hs, zero_mul]
  have := hν.prob
  have hp : 0 < ν.real S := ENNReal.toReal_pos (hν.pos S hSo ⟨1, J.one_mem, by
    show E (wl n * 1) ≠ 0
    rw [hCT.one 1 U.one_mem]; exact one_ne_zero⟩).ne' (measure_ne_top ν S)
  have e1 : eN v c ν (fun x => E (x * 1)) (wl n) = ∫ y, S.indicator (fun _ => (1 : ℂ)) y ∂ν :=
    integral_congr_ae (hν.ae.mono fun y hy => key y ((hJ y).1 hy).1)
  rw [e1, integral_indicator_const _ hSo.measurableSet]
  exact smul_ne_zero hp.ne' one_ne_zero

end GeneralLinearForms.Proofs₂.WhittakerFunctionUniqueness
