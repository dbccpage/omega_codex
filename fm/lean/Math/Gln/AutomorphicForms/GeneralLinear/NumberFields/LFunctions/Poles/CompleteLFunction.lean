import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.OrdersOnLine
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.FromTransfers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.OrderOne
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Zeros

open NumberField Filter RamanujanSelberg Matrix Complex Topology
open ModelCorollaries.Statement (InHalfPlane)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.LFunctionPoles₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

namespace CompleteLFunctionPoles
open GeneralLinearForms.Link.G GeneralLinearForms.MainTheorems₃.MaassForms₂
variable {K : Type} [Field K] [NumberField K]

theorem factor_eq (v : Pl K) (β : Multiset ℂ) (s : ℂ) : ModelCorollaries.Statement.factor v β s = (eulerFactorPolynomial β (qs v s))⁻¹ := by
  rw [eulerFactorPolynomial, ← Multiset.prod_map_inv]; simp [ModelCorollaries.Statement.factor, qs, q]

theorem pol_split (T : Multiset ℝ) (u : ℝ) (s : ℂ) : G.pol T s = (s - (1 + u * I)) ^ T.count u * G.pol (T.filter (¬ u = ·)) s := by
  conv_lhs => rw [← Multiset.filter_add_not (u = ·) T, G.pol, Multiset.map_add, Multiset.prod_add, Multiset.filter_eq]
  simp [sub_sub, G.pol]

theorem order {γ : Sys K} {l T} {S : Finset (Pl K)} {f : ℂ → ℂ} (W : Whole γ l T) (u : ℝ) (hf : MeromorphicAt f (1 + u * I))
    (p : ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (lr γ v) (qs v.1 s))⁻¹) (f s)) : meromorphicOrderAt f (1 + u * I) = (-(T.count u : ℤ) : ℤ) := by
  obtain ⟨μ, N, -, Λ, -, -, h4, h6, -, -, w⟩ := whole_at W
  have n : (N : ℂ) ^ ((1 + u * I) / 2) * imaginaryAxisPolynomial T (1 + u * I) * G.pol (T.filter (¬ u = ·)) (1 + u * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne h4 _) (imaginaryAxisPolynomial_ne_zero _ (by simp))) (Multiset.prod_ne_zero fun z => by
      obtain ⟨τ, k, e⟩ := Multiset.mem_map.1 z
      exact (Multiset.mem_filter.1 k).2 (by simpa [sub_eq_zero] using congrArg im e))
  have a := ((h6.mul (loc_diff S (lr γ) μ)).analyticAt _).div ((((pow_diff h4).mul (differentiable_imaginaryAxisPolynomial T)).mul (G.pol_diff _)).analyticAt _) n
  have m := (((MeromorphicAt.id (1 + u * I)).sub (.const (1 + u * I) _)).zpow (-(T.count u : ℤ))).smul a.meromorphicAt
  rw [s_order _ _ _ (by simp) hf m fun s hs => ?_]
  · exact (meromorphicOrderAt_eq_int_iff m).2 ⟨_, a, div_ne_zero ((w S).1 _ (by norm_num)) n, .of_forall fun _ => rfl⟩
  have n1 : s - (1 + u * I) ≠ 0 := sub_ne_zero.2 fun e => by simp [e] at hs
  have n2 := pow_ne h4 (s / 2)
  have n3 := imaginaryAxisPolynomial_ne_zero T (one_pos.trans hs).ne'
  have n4 := G.pol_ne (T.filter (¬ u = ·)) hs.ne'
  show f s = (s - (1 + u * I)) ^ (-(T.count u : ℤ)) * (Λ s * loc S (lr γ) μ s / ((N : ℂ) ^ (s / 2) * imaginaryAxisPolynomial T s * G.pol (T.filter (¬ u = ·)) s))
  rw [(w S).2 s _ hs (p s hs), pol_split T u, _root_.zpow_neg, zpow_natCast]
  field_simp

end CompleteLFunctionPoles

theorem s_whole (K : Type) [Field K] [NumberField K] : St_whole K := fun t γ T wa P => by
  have A := (MainTheorems₃.analytic t).systems K
  obtain ⟨Y, h, -⟩ := A.full γ wa
  obtain ⟨L, hL, -⟩ := (Main.Top.exact_transfers_aux_one K).2.2.1 Y γ h.2
  obtain ⟨T', W⟩ := ((MainTheorems₃.analytic t).riemann K).2.1 γ L wa hL
  have e : ∀ v ∉ (eventually_cofinite.1 h.2).toFinset, lr γ v = γ v := fun v k => (A.sat Y γ h).2 v _ (by simpa using k)
  obtain ⟨f, F, o⟩ := P.order _ fun v k => e v k ▸ W.1 v
  obtain rfl : T = T' := Multiset.ext.2 fun u => by
    have := (o u).symm.trans (CompleteLFunctionPoles.order W u (F.2 _ (by simp)) fun s hs => (F.1 s hs).congr_fun fun v => by rw [CompleteLFunctionPoles.factor_eq, e _ v.2])
    simpa using this
  exact ⟨P, wa, L, hL, W⟩

end GeneralLinearForms.Link.LFunctionPoles₂
