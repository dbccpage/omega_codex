import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.LocalFunctionalEquation.CoefficientVanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalModels.Translation
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SatakeParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.SatakeParameters.Temperedness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperednessLocalFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis

open GeneralLinearForms.Proofs₂.GammaMultiplicativityPair (q_gt)

theorem bdd {k : Type} [Field k] [NumberField k] {f : Form k} (h : f.IsTemperedAtAlmostAllPlaces) : Bdd f 0 := h.mono fun u ⟨a, h1, h2⟩ => ⟨a, h1, fun z hz => by simp [h2 z hz]⟩

theorem act_back {H : Type} [Group H] (μ : H →₀ ℂ) (y : H) (w : H → ℂ) : act (μ.mapDomain (· * y⁻¹)) (fun x => w (x * y)) = act μ w := by
  rw [GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation.act_tr]; simp

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_dif → GammaMultiplicativity.ExistsHeckeSumOfTranslates → GammaMultiplicativity.WhittakerFactorisationExtends → GammaMultiplicativity.UnramifiedPlacesFactoredIntegral → GammaMultiplicativity.St_eval → GammaMultiplicativity.ExistsCutoffVector → GammaMultiplicativity.RamifiedTwistLocalIntegralEntire → GammaMultiplicativity.LocalSeriesHolomorphicExtension → GammaMultiplicativity.LocalWhittakerFactorModerateGrowth → GammaMultiplicativity.InvolutionPreservesLocalWhittaker → GammaMultiplicativity.TranslatesPreserveLocalWhittaker → AdelicAnalysis.St_psi → ReductionTheory.St_mat → GammaMultiplicativity.LocalWhittakerFactorHasLevel → LocalIntertwining.PairLocalSeriesRelation → GammaMultiplicativity.ExistsPreparedData → GammaMultiplicativity.GodementJacquetEquationIsobaricSum → GammaMultiplicativity.ExistsInfinitelyManyUnitaryTwists → GammaMultiplicativity.St_e1 → GammaMultiplicativity.St_Lsf → GammaMultiplicativity.UniformWhittakerSupportBound → MirabolicExpansion.St_co1 → MirabolicExpansion.CoefficientFourierRelation → AdelicAnalysis.St_cusp → EisensteinSums.St_sh → LocalZetaFunction.CongruenceSubgroupConjugate → LocalZetaFunction.SatakeParametersUnique → ArchimedeanConverse.AdditiveCharacterUnramifiedOffFinite → IwahoriForms.WeakProductMembersTempered → JacquetShalikaBound.SatakeParameterBoundAllNumberFields → AdelicAnalysis.St_char → WhittakerRays.St_o0 → WhittakerRays.St_o1 → FiniteTemperedness.LocalFunctionalEquationTempered := by
  intro hq1 hb hcmp hd hs5 hfpT hzrT heval hcutv hTl hLz hmgl hthl hactl hp hmat hfkl hpair hprep hgjY hchi he1 hLsf hwsU h1 h4 hcusp hsh hkcj hU hunB htempered hG2 hchar ho0 ho1
  intro k _ _ _ v m hm ϖ φ₀ hφ φ₀' hφ' φ φ' w κ w' κ' μ hϖ hW hRb hT hT' hCl hCl' hF hF' hCN
  obtain ⟨Y, hY⟩ := hW _ _ (hT.mono fun u ⟨a, h, _⟩ => ⟨a, h⟩) (hT'.mono fun u ⟨a, h, _⟩ => ⟨a, h⟩)
  have hYt := htempered k _ _ Y (bdd hT) (bdd hT') hY
  have hYT : ∀ i, (Y.f i).IsTemperedAtAlmostAllPlaces := fun i => (hYt i).2.mono fun u ⟨a, h, h'⟩ => ⟨a, h, GeneralLinearForms.Proofs₂.IwahoriTemperedness.unit_of hG2 hchar _ u a h h'⟩
  have hYE : ∀ i, Eigen (Y.f i) := fun i => (hYT i).mono fun u ⟨a, h, _⟩ => ⟨a, h⟩
  choose o' hGs using fun i => ho0 k v (Y.f i) (hYE i)
  obtain ⟨hcf, hS, M, hMd, hLev⟩ := hCl
  obtain ⟨hcf', hS', M', hMd', hLev'⟩ := hCl'
  obtain ⟨B, hB⟩ := hunB k
  have hE : ∀ᶠ u in cofinite, (u ≠ v ∧ u ∉ B ∧ ‖pv u M.val‖ = 1 ∧ ‖pv u M'.val‖ = 1) ∧ ∃ p : Multiset ℂ × Multiset ℂ, Sat u φ p.1 ∧ Sat u φ' p.2 ∧ Y.HasIsobaricSatakeParameters u (ten p.1 p.2) := by
    filter_upwards [hS, hS', hY, GeneralLinearForms.Proofs₂.GammaLocalModels.eventually_norm_localComponent_eq_one (hb k) M, GeneralLinearForms.Proofs₂.GammaLocalModels.eventually_norm_localComponent_eq_one (hb k) M', B.finite_toSet.compl_mem_cofinite, (Set.finite_singleton v).compl_mem_cofinite]
      with u ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ ⟨a', b', c1, c2, c3⟩ d1 d2 d3 d4
    obtain rfl := hU k u _ _ a a' hφ.ne a1 c1
    obtain rfl := hU k u _ _ b b' hφ'.ne b1 c2
    exact ⟨⟨d4, d3, d1, d2⟩, (a, b), a2, b2, c3⟩
  obtain ⟨S, hSd⟩ : ∃ S : Finset (Pl k), ∀ u ∉ S, (u ≠ v ∧ u ∉ B ∧ ‖pv u M.val‖ = 1 ∧ ‖pv u M'.val‖ = 1) ∧ ∃ p : Multiset ℂ × Multiset ℂ, Sat u φ p.1 ∧ Sat u φ' p.2 ∧ Y.HasIsobaricSatakeParameters u (ten p.1 p.2) :=
    ⟨(Filter.eventually_cofinite.1 hE).toFinset, fun u hu => by_contra fun hn => hu ((Set.Finite.mem_toFinset _).2 hn)⟩
  have hv : v ∈ S := by_contra fun h => (hSd v h).1.1 rfl
  have hUn : IsUnramifiedCharacterOff (1 : k) (S : Set (Pl k)) := ⟨one_ne_zero, fun D hD u hu => hB.2 D hD u (hSd u hu).1.2.1⟩
  have hp' : ∀ u, ∃ p : Multiset ℂ × Multiset ℂ, u ∉ S → Sat u φ p.1 ∧ Sat u φ' p.2 ∧ Y.HasIsobaricSatakeParameters u (ten p.1 p.2) := fun u => by
    by_cases h : u ∈ S
    · exact ⟨0, fun h' => absurd h h'⟩
    · exact (hSd u h).2.imp fun p hp _ => hp
  choose p hp' using hp'
  obtain ⟨y, hA⟩ := aa hb hcmp h1 h4 hcusp hsh hkcj 1 S (fun u => (p u).1) φ hcf M ⟨hMd.1, hMd.2.1, fun u hu => (hSd u hu).1.2.2.1⟩ hLev (fun u hu => (hp' u hu).1) hUn
  obtain ⟨y', hA'⟩ := aa hb hcmp h1 h4 hcusp hsh hkcj (-1) S (fun u => (p u).2) φ' hcf' M' ⟨hMd'.1, hMd'.2.1, fun u hu => (hSd u hu).1.2.2.2⟩ hLev' (fun u hu => (hp' u hu).2.1)
    (GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation.unit_condition_neg hUn)
  choose ϖ₀ hϖ₀ using fun u : Pl k => GeneralLinearForms.Proofs₂.SatakeParameterUniqueness₂.exUnif u
  have hϖ₁ : ∀ u, Unif u (Function.update ϖ₀ v ϖ u) := fun u => by
    by_cases h : u = v
    · subst h; rwa [Function.update_self]
    · rw [Function.update_of_ne h]; exact hϖ₀ u
  have key := local_functional_equation_sqrt_radius hq1 hb hcmp hd hs5 hfpT hzrT heval hcutv hTl hLz hmgl hthl hactl hp hmat hfkl hpair hprep hgjY hchi he1 hLsf hwsU k v m S _ _ _ _ _ _ _ _ _ Y o' hm hv hUn hϖ₁ hA hA'
    (GeneralLinearForms.Proofs₂.CuspFormAdmissibility₂.local_factorisation_translate (hcmp k _) h1 v 1 φ w κ y hF) (GeneralLinearForms.Proofs₂.CuspFormAdmissibility₂.local_factorisation_translate (hcmp k _) h1 v (-1) φ' w' κ' y' hF') (fun u hu => (hp' u hu).2.2) hGs (fun z hz h => ?_)
    (μ.mapDomain (· * (gv v y)⁻¹)) ((Finsupp.single 1 1).mapDomain (· * (gv v y')⁻¹)) (by rw [act_back]; exact hCN)
  · rwa [act_back, act_back, GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation.act_one, Function.update_self] at key
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℤ)) (by simpa using h)
  rw [(hYt i).1, Real.rpow_zero, ofReal_one, mul_one] at hi
  have := hRb _ v z (hYT i) ((ho1 k v _ _ (hYE i) (hGs i) z hz).1.1 hi)
  unfold ht at this
  rw [div_nonpos_iff] at this
  have lq := Real.log_pos (q_gt v)
  rcases this with h' | h'
  · linarith [h'.2]
  · exact (Real.log_nonpos_iff (norm_nonneg z)).1 h'.1

end GeneralLinearForms.Proofs₂.TemperednessLocalFunctionalEquation
