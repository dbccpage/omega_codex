import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.PoissonPureTensorIntegrals

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant iteratedLocalOperators)
open GeneralLinearForms.Growth.RootExchange₄ (el cl HeisenbergExchange)
namespace Poisson
open GeneralLinearForms.Growth.RootExchange₄ GeneralLinearForms.Proofs₂ Exchange
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {m : ℕ} {u : Pl K} {S : Finset (Pl K)}

theorem psi_lc (L : Place u) : IsLocallyConstant L.ψ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [Metric.closedBall_mem_nhds x (norm_pos_iff.2 L.δ.ne_zero)] with y hy
  have := (L.self.ker (y - x)).2 (mem_closedBall_iff_norm.1 hy) 1 (by simp)
  rw [← sub_add_cancel y x, AddChar.map_add_eq_mul, ← one_mul (y - x), this, one_mul]
theorem psi_split {a : Ad K} (h : ∀ u ∉ S, ‖pv u a‖ ≤ 1) : psi a = (∏ u ∈ S, psi (ev u (pv u a))) * ee (pinf a) := by
  have Bs := adelic_analysis_basis_statement K
  have P := adelic_analysis_additive_character K
  rw [← PureTensorFourierTransform.psi_sum (PureTensorFourierTransform.ps_of adelic_analysis_additive_character), show pinf a = pinf (a - ∑ u ∈ S, ev u (pv u a)) by simp [(Bs.ev _ _).1], ← P.2.2.2.2 _ fun u => ?_, ← P.1, add_sub_cancel]
  rw [map_sub, map_sum]
  by_cases c : u ∈ S
  · rw [Finset.sum_eq_single_of_mem u c fun w _ e => (Bs.ev w _).2.2 u e.symm, (Bs.ev _ _).2.1]; simp
  · rw [Finset.sum_eq_zero fun w hw => (Bs.ev w _).2.2 u fun e => c (e ▸ hw), sub_zero]; exact h u c
theorem dot_le {x y : Fin m → kv u} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x ⬝ᵥ y‖ ≤ 1 := by
  have := ultra u
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]; exact mul_le_one₀ ((norm_le_pi_norm x i).trans hx) (norm_nonneg _) ((norm_le_pi_norm y i).trans hy)

theorem transform {L : ∀ u : Pl K, Place u} (hL : ∀ u, IsStandard (L u).μ (L u).ψ) (hS : IsUnramifiedCharacterOff (1 : K) S) {Φ : ∀ u : Pl K, (Fin m → kv u) → ℂ} {f : (Fin m → EE K) → ℂ}
    (hΦ : ∀ u ∈ S, IsLocallyConstant (Φ u) ∧ HasCompactSupport (Φ u)) (hf : Continuous f) (hf' : HasCompactSupport f) (y) : ft (fun x => finitePart S Φ x * f (pinf ∘ x)) (-y) =
      finitePart S (fun u => hat (L u).μ (L u).ψ (Φ u)) y * ((tensor L S m).choose * ∫ p, ee (p ⬝ᵥ (pinf ∘ y)) * f p) := by
  have Bs := adelic_analysis_basis_statement K
  have P := adelic_analysis_additive_character K
  have := (adelicAnalysis_average_holds K (Fin m)).haar
  simp only [ft, ← psi_neg, dotProduct_neg, neg_neg]
  rw [finitePart]
  split_ifs with hy
  · refine Eq.trans ?_ ((tensor L S m).choose_spec (fun u x => Φ u x * (L u).ψ (x ⬝ᵥ (pv u ∘ y))) _ (fun u hu => ⟨(hΦ u hu).1.mul ((psi_lc _).comp_continuous (by fun_prop)), (hΦ u hu).2.mul_right⟩)
      (((PureTensorFourierTransform.continuous_archAddChar_of_properties Bs (PureTensorFourierTransform.ps_of adelic_analysis_additive_character)).comp (by fun_prop)).mul hf) hf'.mul_left).2.2
    congr 1; funext x
    simp only [finitePart]
    split_ifs with hx
    · rw [psi_split (S := S) fun u hu => by rw [RingHom.map_dotProduct]; exact dot_le (hx u hu) (hy u hu)]
      simp only [RingHom.map_dotProduct, (hL _).1, Finset.prod_mul_distrib, Function.comp_apply, Pi.mul_apply]
      ring
    · simp
  · push Not at hy
    obtain ⟨u, hu, hy⟩ := hy
    obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
    obtain ⟨t, ht, h1⟩ : ∃ t : Fin m → kv u, ‖t‖ ≤ 1 ∧ (L u).ψ (t ⬝ᵥ (pv u ∘ y)) ≠ 1 := by
      by_contra! c
      have := small (L u) one_ne_zero (z := pv u ∘ y) (by simpa using c)
      rw [Place.norm_δ (hL u) hD, ← hS.2 D hD u hu] at this
      exact hy.not_ge (by simpa using this)
    rw [zero_mul]
    refine (mul_left_eq_self₀.1 ?_).resolve_left h1
    rw [← integral_const_mul, ← integral_add_left_eq_self (fun x => _ * psi (x ⬝ᵥ y)) (ev u ∘ t)]
    congr 1; funext x
    have a1 : pinf ∘ (ev u ∘ t + x) = pinf ∘ x := by funext i; simp [(Bs.ev u _).1]
    have a2 : pv u ∘ (ev u ∘ t + x) = t + pv u ∘ x := by funext i; simp [(Bs.ev u _).2.1]
    have a3 : ∀ w ≠ u, pv w ∘ (ev u ∘ t + x) = pv w ∘ x := fun w hw => by funext i; simp [(Bs.ev u _).2.2 w hw]
    have a4 : ∀ w, ‖pv w ∘ (ev u ∘ t + x)‖ ≤ 1 ↔ ‖pv w ∘ x‖ ≤ 1 := fun w => by
      by_cases c : w = u
      · subst c
        have := ultra w
        rw [a2]
        refine ⟨fun k => ?_, fun k => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht k)⟩
        simpa using (IsUltrametricDist.norm_add_le_max (-t) _).trans (max_le (by simpa using ht) k)
      · rw [a3 w c]
    simp only [finitePart, a1, a4]
    rw [add_dotProduct, P.1, ev_dot, (hL u).1, Finset.prod_congr rfl fun w hw => congrArg (Φ w) (a3 w fun c => hu (c ▸ hw))]
    ring

end Poisson
open Poisson GeneralLinearForms.Growth.RootExchange₄ GeneralLinearForms.Proofs₂

theorem s_poisson (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : St_poisson K := by
  intro L hL n S V F hS hV hF sF cF
  have Bs := adelic_analysis_basis_statement K
  have P : PureTensorFourierTransform.AdditiveCharacterProperties K := PureTensorFourierTransform.ps_of adelic_analysis_additive_character
  obtain ⟨_, hE⟩ := archimedean_fourier_transform_holds K n
  obtain ⟨e1, e2, -⟩ := hE _ F sF cF _ fun _ => rfl
  set c := (tensor L S n).choose with hc
  have en : ∀ x y : Fin n → EE K, conj (ee (x ⬝ᵥ -y)) = ee (x ⬝ᵥ y) := fun x y => by
    rw [PureTensorFourierTransform.archAddChar_eq_additiveCharacter_infiniteAdele Bs P, PureTensorFourierTransform.archAddChar_eq_additiveCharacter_infiniteAdele Bs P, ← psi_neg, dotProduct_neg, map_neg, neg_neg]
  have dec : ∀ N : ℕ, ∃ C, ∀ y, (1 + ‖y‖) ^ N * ‖c • ∫ x, conj (ee (x ⬝ᵥ -y)) • F x‖ ≤ C := fun N => (e2 N).elim fun C h => ⟨‖c‖ * C, fun y => by
    rw [norm_smul, mul_left_comm, mul_comm (_ ^ _), ← norm_neg y]; exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)⟩
  refine ⟨fun y => c • ∫ x, conj (ee (x ⬝ᵥ -y)) • F x, (e1.comp continuous_neg).const_smul c, fun y => V.smul_mem _ (SmoothVectorOrbitMap.int_mem V hV fun x => V.smul_mem _ (hF x)), dec, fun Φ l g hΦ => ?_⟩
  have it : ∀ y : Fin n → EE K, Integrable fun x => ee (x ⬝ᵥ y) • F x := fun y =>
    have : Continuous fun x : Fin n → EE K => ee (x ⬝ᵥ y) := (PureTensorFourierTransform.continuous_archAddChar_of_properties Bs P).comp (by fun_prop)
    (this.smul sF.continuous).integrable_of_hasCompactSupport (HasCompactSupport.smul_left (f := fun x : Fin n → EE K => ee (x ⬝ᵥ y)) cF)
  have f1 := l.continuous.comp sF.continuous
  have f2 := cF.comp_left l.map_zero
  obtain ⟨a1, a2, -⟩ := (tensor L S n).choose_spec Φ _ hΦ f1 f2
  set T : (Fin n → Ad K) → ℂ := fun y => finitePart S (fun u => hat (L u).μ (L u).ψ (Φ u)) y * l (c • ∫ x, conj (ee (x ⬝ᵥ -(pinf ∘ y))) • F x) with hT
  have t : ∀ ξ : Fin n → K, ft (fun x => finitePart S Φ x * (l ∘ F) (pinf ∘ x)) (g.inv *ᵥ ra (Equiv.neg _ ξ)) = T (g.inv *ᵥ ra ξ) := fun ξ => by
    rw [show ra (Equiv.neg _ ξ) = -ra ξ from funext fun _ => map_neg _ _, mulVec_neg, transform hL hS hΦ f1 f2, hT]
    simp only [en, map_smul]
    rw [← l.integral_comp_comm (it _)]
    simp [hc]
  choose! β hβ using fun u hu => (test_hat (L u) (hΦ u hu).1 (hΦ u hu).2).2.1.isCompact.isBounded.exists_norm_le
  choose! γ hγ using fun u hu => (test_hat (L u) (hΦ u hu).1 (hΦ u hu).2).1.continuous.bounded_above_of_compact_support (test_hat (L u) (hΦ u hu).1 (hΦ u hu).2).2.1
  have s := summable S β T (fun y h => ?_) (fun N => (dec N).elim fun C h => ⟨(∏ u ∈ S, γ u) * (‖l‖ * C), fun y => ?_⟩) g
  · simp only [← t] at s
    refine (conductorAsZeroCountLimit_holds K n _ g a1 a2 ((Equiv.neg _).summable_iff.1 s)).2.trans ?_
    rw [← (Equiv.neg _).tsum_eq]; simp only [t, hT]
  · have := left_ne_zero_of_mul h
    rw [finitePart, ite_ne_right_iff, Finset.prod_ne_zero_iff] at this
    exact ⟨fun u hu => hβ u hu _ (subset_tsupport _ (this.2 u hu)), this.1⟩
  · have g0 : 0 ≤ ∏ u ∈ S, γ u := Finset.prod_nonneg fun u hu => (norm_nonneg _).trans (hγ u hu 0)
    rw [hT, norm_mul, mul_left_comm]
    refine mul_le_mul ?_ ((mul_le_mul_of_nonneg_left (l.le_opNorm _) (by positivity)).trans ?_) (by positivity) g0
    · rw [finitePart]; split_ifs
      · rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun u hu => hγ u hu _
      · simpa using g0
    · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

end GeneralLinearForms.Pairs
