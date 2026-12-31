import Gln.Functoriality.Statements.Statements.CompletedLFunctions.AdjointLiftStatements
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.GammaDecay
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Part01
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.PoleMultisetUniqueness
open CharactersWithLocalConditions (Fld)
open CompletedLFunctionResults (pol)
theorem pol_uniq (f g : ℂ → ℂ) (hf : Continuous f) (hg : Continuous g) (P : ℂ → Prop)
    (hP : ∀ s, P s → f s ≠ 0 ∧ g s ≠ 0) (A : Multiset ℂ) : ∀ B : Multiset ℂ, (∀ z ∈ A, P z) → (∀ z ∈ B, P z) →
    (∀ s, f s * pol B s = g s * pol A s) → A = B := by
  induction A using Multiset.induction_on with
  | empty =>
    intro B _ hB h
    by_contra hne
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm hne)
    have e : pol B b = 0 := Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨b, hb, sub_self b⟩)
    have := h b
    rw [e] at this
    simp [pol] at this
    exact (hP b (hB b hb)).2 this.symm
  | cons a A ih =>
    intro B hA hB h
    have h0 : pol B a = 0 := by
      have := h a
      simp only [pol, Multiset.map_cons, Multiset.prod_cons, sub_self, zero_mul, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (hP a (hA a (Multiset.mem_cons_self a A))).1
    obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h0)
    have ea : a = y := sub_eq_zero.1 e
    subst ea
    obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem hy
    have c : ∀ s, f s * pol B' s = g s * pol A s := by
      have cF : Continuous fun s => f s * pol B' s := hf.mul (Du.diffPol B').continuous
      have cG : Continuous fun s => g s * pol A s := hg.mul (Du.diffPol A).continuous
      have := Continuous.ext_on (dense_compl_singleton a) cF cG (fun s hs => by
        have hs' : s - a ≠ 0 := sub_ne_zero.2 hs
        have := h s
        simp only [pol, Multiset.map_cons, Multiset.prod_cons] at this
        apply mul_left_cancel₀ hs'
        simp only [pol]
        linear_combination this)
      exact fun s => congrFun this s
    rw [ih B' (fun z hz => hA z (Multiset.mem_cons_of_mem hz)) (fun z hz => hB z (Multiset.mem_cons_of_mem hz)) c]
section
variable {k : Fld} [NumberField k]
theorem fin_uniq {φ : TotallyRealAndCMFunctoriality.Fam k} {T T' : Multiset ℝ} {f g : ℂ → ℂ} (h : IsEntireFinitePart φ T f) (h' : IsEntireFinitePart φ T' g) : T = T' := by
  obtain ⟨d, -, e, n⟩ := h
  obtain ⟨d', -, e', n'⟩ := h'
  simp only [VerticalStripDecay.cst, Multiset.map_map, Function.comp_def] at e e'
  have key : (fun s => f s * pol (T'.map fun t : ℝ => 1 + (t : ℂ) * I) s) =
      fun s => g s * pol (T.map fun t : ℝ => 1 + (t : ℂ) * I) s := by
    have a1 : AnalyticOnNhd ℂ (fun s => f s * pol (T'.map fun t : ℝ => 1 + (t : ℂ) * I) s) Set.univ :=
      (d.mul (Du.diffPol _)).differentiableOn.analyticOnNhd isOpen_univ
    have a2 : AnalyticOnNhd ℂ (fun s => g s * pol (T.map fun t : ℝ => 1 + (t : ℂ) * I) s) Set.univ :=
      (d'.mul (Du.diffPol _)).differentiableOn.analyticOnNhd isOpen_univ
    refine a1.eq_of_eventuallyEq a2 (z₀ := 2) ?_
    have hm : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hm] with s hs
    obtain ⟨y, hy, ey⟩ := e s hs
    obtain ⟨y', hy', ey'⟩ := e' s hs
    have := hy.unique hy'
    subst this
    rw [ey, ey']
    ring
  have m := pol_uniq f g d.continuous d'.continuous (fun s => 1 ≤ s.re) (fun s hs => ⟨n s hs, n' s hs⟩)
    (T.map fun t : ℝ => 1 + (t : ℂ) * I) (T'.map fun t : ℝ => 1 + (t : ℂ) * I)
    (fun z hz => by obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hz; simp)
    (fun z hz => by obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hz; simp) (fun s => congrFun key s)
  refine Multiset.map_injective (fun a b e => ?_) m
  have := congrArg Complex.im e
  simpa using this
theorem pre_uniq {φ : TotallyRealAndCMFunctoriality.Fam k} {T T' : Multiset ℝ} (h : HasFunctionalEquationWithPoles φ T) (h' : HasFunctionalEquationWithPoles φ T') : T = T' := by
  obtain ⟨f, -, -, -, a, -⟩ := h
  obtain ⟨g, -, -, -, b, -⟩ := h'
  exact fin_uniq a b
end
end CompletedLFunctionTheory.PoleMultisetUniqueness
end
