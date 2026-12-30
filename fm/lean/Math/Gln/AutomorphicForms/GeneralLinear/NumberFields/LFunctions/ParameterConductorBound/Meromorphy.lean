import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps

open Filter Complex

noncomputable section
namespace GeneralLinearForms.B
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.SelbergMembership
open Maass.Further.Relation (HasOrder)

theorem deligneSerrePremise_holds : DeligneSerrePremise := by
  intro A D h
  have Q0 : (A.Q : ℂ) ≠ 0 := by exact_mod_cast h.QPositive.ne'
  have dp {ι : Type} (e : Multiset ι) (g : ι → ℂ → ℂ) (h : ∀ x, Differentiable ℂ (g x)) : Differentiable ℂ fun s => (e.map fun x => g x s).prod := by
    induction e using Multiset.induction_on with
    | empty => simp
    | cons m μ ih => simp only [Multiset.map_cons, Multiset.prod_cons]; exact (h m).mul ih
  have a1 (s : ℂ) : AnalyticAt ℂ (fun s => A.Ξ s * ig A.μ s) s :=
    (h.order.1.mul (dp A.μ (fun m s => (Gammaℝ (s + m))⁻¹) fun m => differentiable_Gammaℝ_inv.comp (differentiable_id.add_const m))).analyticAt s
  have a2 (s : ℂ) : AnalyticAt ℂ (fun s => (A.Q : ℂ) ^ s * (A.T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod) s :=
    ((differentiable_id.const_cpow (.inl Q0)).mul (dp A.T (fun τ s => (s - τ * I) * (s - 1 - τ * I)) fun _ => by fun_prop)).analyticAt s
  obtain ⟨T, hT⟩ := (A.μ.finite_toSet.image fun m => |m.im|).bddAbove
  obtain ⟨U, hU⟩ := (A.T.finite_toSet.image fun m => |m|).bddAbove
  refine ⟨A.β, 0, A.L, max T U, fun p => by simpa using (h.roots p).2, fun _ _ => by simp [LanglandsGroupStatements.FunctorialLifts₂.ps],
    fun s => (a1 s).meromorphicAt.div (a2 s).meromorphicAt, fun s hs l => ?_, fun s hs => by simpa [eulerFactorPolynomial] using h.euler s hs⟩
  obtain ⟨l, l0⟩ := max_lt_iff.1 l
  have n : (A.Q : ℂ) ^ s * (A.T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod ≠ 0 := by
    refine mul_ne_zero (by simp [Q0]) (Multiset.prod_ne_zero fun z => ?_)
    obtain ⟨τ, hτ, z⟩ := Multiset.mem_map.1 z
    have : s.im = τ := (mul_eq_zero.1 z).elim (fun z => by simpa [sub_eq_zero] using congrArg im z) fun z => by simpa [sub_eq_zero] using congrArg im z
    exact l0.not_ge (this ▸ hU ⟨τ, hτ, rfl⟩)
  refine .zero ((a1 s).div (a2 s) n) (div_ne_zero (mul_ne_zero (mt (h.zeros s) hs) (Multiset.prod_ne_zero fun z => ?_)) n)
  obtain ⟨m, hm, z⟩ := Multiset.mem_map.1 z
  obtain ⟨k, z⟩ := Gammaℝ_eq_zero_iff.1 (inv_eq_zero.1 z)
  have z : s.im = -m.im := by simpa [add_eq_zero_iff_eq_neg] using congrArg im z
  rw [z, abs_neg] at l
  exact l.not_ge (hT ⟨m, hm, rfl⟩)

end GeneralLinearForms.B
