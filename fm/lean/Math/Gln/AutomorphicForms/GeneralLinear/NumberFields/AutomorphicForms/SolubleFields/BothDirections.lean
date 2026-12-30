import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DescentSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Cases

open NumberField Filter Complex RamanujanSelberg
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.Local (lr Has TraceMatchesFrobenius)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.Twisted (eW Outer)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry GaussianGammaProductLeft GaussianGammaProductRight)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.LocalZetaFunction (HasLevelAlong)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)
open Module (finrank)
open GeneralLinearForms.Descent GeneralLinearForms.LanglandsGroupStatements.Pair
open GeneralLinearForms.WhittakerExponentBound (ind)
namespace Swap
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] {a : Sys k}

theorem tr_sum {m : ℕ} (ρ : Fin m → Sys k) : tr (∑ t, ρ t) = ∑ t, tr (ρ t) := funext fun v => by simp only [tr, Finset.sum_apply, Multiset.sum_sum]
theorem pick {m : ℕ} {ρ : Fin m → Sys k} {x y : Pl k → ℂ} (bY : Bd y) (t : ∀ t, Tm (ρ t)) (e : x =ᶠ[cofinite] ∑ t, tr (ρ t)) (h : ¬ HasMeanInnerProduct x y 0) : ∃ t, ¬ HasMeanInnerProduct (tr (ρ t)) y 0 :=
  not_forall.1 fun z => h (Pair.congr (auxiliary_assembly_step_holds k) (bd_sum _ _ fun i _ => (auxiliary_assembly_step_holds k).tm _ (t i)) bY e.symm .rfl
    (by simpa using sum_l (auxiliary_assembly_step_holds k) Finset.univ _ (fun _ => 0) bY fun i _ => ⟨(auxiliary_assembly_step_holds k).tm _ (t i), z i⟩))
theorem both (Z : Scene) [IsGalois k K] (p : (finrank k K).Prime) (g : GoodField K) (h : IsWeaklyAutomorphic a ∨ Z.R k a) (u : HasTraceNormOne a) :
    IsWeaklyAutomorphic (ind K (res K a) : Sys k) ∧ Z.R k (ind K (res K a)) ∧ ¬ HasMeanInnerProduct (tr (ind K (res K a))) (tr a) 0 := by
  have c := Cyclic.main k K p
  have w : IsWeaklyAutomorphic (res K a) := h.elim (weaklyAutomorphic_res_of_weakBaseChange c.2) fun r => (Z.rules.good K g _).1 ((Z.moves k K).2 a r)
  have b := (auxiliary_assembly_step_holds k).tm _ (h.elim ((was k).tm _) ((Z.rules.ring k).1.tm _))
  refine ⟨weaklyAutomorphic_ind_of_weakInduction c.1 w, (Z.moves k K).1 _ ((Z.rules.good K g _).2 w), fun z => ?_⟩
  obtain ⟨-, i⟩ | ⟨-, i⟩ := (s_cases Cyclic.s_eta _ Z.rules k K p a h u).2
  · exact one_ne_zero (unique i z)
  · rw [show tr (finrank k K • a) = (finrank k K : ℂ) • tr a from funext fun v => by simp [tr, Multiset.sum_nsmul]] at i
    have := unique (pairing_congr_of_close ((auxiliary_assembly_step_holds k).tm _ ((was k).tm _ (weaklyAutomorphic_ind_of_weakInduction c.1 w))) (bd_smul _ b) b i (smul_l (auxiliary_assembly_step_holds k) _ u)) z
    exact p.ne_zero (by simpa using this)
end Swap
open Swap

theorem s_swap (Z : Scene) : St_swap Z := by
  intro k K _ _ _ _ _ _ p g h
  obtain ⟨r, r0, ra⟩ := Z.rules.ring k
  have M := auxiliary_assembly_step_holds k
  obtain ⟨m, w⟩ : Matched k Z.R ∧ ∀ b, Z.R k b → IsWeaklyAutomorphic b := by
    rcases h with m | w
    · refine ⟨m, fun b hb => ?_⟩
      obtain ⟨n, ρ, hρ, e⟩ := r.split b hb
      refine (IsWeaklyAutomorphic.sum Finset.univ ρ fun t _ => ?_).congr (eq_of_close r hb (Finset.sum_induction _ _ ra r0 fun t _ => (hρ t).1) ?_).symm
      · obtain ⟨wα, -, i⟩ := both Z p g (.inr (hρ t).1) (hρ t).2
        obtain ⟨S, n, c, hc, e⟩ := wα.fam
        obtain ⟨j, hj⟩ := pick (M.tm _ (r.tm _ (hρ t).1)) (fun j => (hc j).tm) (S.eventually_cofinite_notMem.mono fun v hv => by rw [← tr_sum, tr, tr, e v hv, Finset.sum_apply]) i
        obtain ⟨f, hf⟩ := (hc j).1
        exact (hc j).wa.congr (same_rep r (m S _ _ ⟨f, rfl, hf⟩) (hρ t).1 ((was k).cuspCondition₂ _ _ (hc j)).2 (hρ t).2 hj)
      · exact M.ae _ _ _ (bd_const 0) (e.mono fun v hv => by simp [tr_sum, hv]) (by simpa using M.mul _ _ 0 M.one)
    · refine ⟨fun S n a ha => ?_, w⟩
      obtain ⟨wa, u⟩ := (was k).cuspCondition₂ _ _ ha.cuspCondition₂
      obtain ⟨-, rα, i⟩ := both Z p g (.inl wa) u
      obtain ⟨n, ρ, hρ, e⟩ := r.split _ rα
      obtain ⟨t, ht⟩ := pick (M.tm _ ha.cuspCondition₂.tm) (fun t => r.tm _ (hρ t).1) e i
      exact r.congr _ _ (hρ t).1 (eventuallyEq_of_weaklyAutomorphic_of_pairing_ne_zero (w _ (hρ t).1) wa (hρ t).2 u ht)
  refine ⟨fun f S b hf => (was ℚ).toI _ (r.ind b (m S _ b ⟨f, rfl, hf⟩)), fun f hf => ?_⟩
  obtain ⟨S, c, hf, hc⟩ := (was ℚ).eig (fl ℚ) f hf
  obtain ⟨Y, hY⟩ := (was k).toI _ (w _ (r.res c hc.wa))
  refine ⟨Y, (hY.and ((degs k).up _ S.eventually_cofinite_notMem)).mono fun v hv a ha => ?_⟩
  rw [Main.Top.satake_uniqueness ℚ f _ _ _ ha (hf _ hv.2)]
  exact hv.1

end GeneralLinearForms.OneLevel
