import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField
import Gln.AutomorphicForms.GeneralLinear.Proofs.CayleyRelation.ShiftUniquenessKey

open Complex Filter Topology
open scoped ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.Proofs₂.CayleyShiftUniquenessKey

theorem st_diff {F : ℂ → ℂ} (h : Differentiable ℂ F) : Differentiable ℂ (st F) := fun s => by
  have := (h (conj s)).conj_conj
  rw [conj_conj] at this
  exact this

theorem cancel_entire {f g h : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) {a : ℂ} (ha : f a ≠ 0)
    (e : ∀ s, f s * g s = f s * h s) : g = h := by
  have hga : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have hha : AnalyticOnNhd ℂ h Set.univ := fun z _ => hh.analyticAt z
  refine hga.eq_of_eventuallyEq hha (z₀ := a) ?_
  filter_upwards [hf.continuous.continuousAt.eventually_ne ha] with s hs using mul_left_cancel₀ hs (e s)

theorem s_cmp : St_cmp := by
  rintro A B N D R H m ⟨⟨dA, dB, dN, dD, dR⟩, ⟨⟨η, hA⟩, hB⟩, ne, two⟩ ⟨U, V, C, σ₀, dU, dV, -, ⟨s₁, hV⟩, hR, hL⟩
  change ∀ s : ℂ, σ₀ < s.re → U s * H (s - 2) = PP m s * H s * V s at hR
  have dP := differentiable_PP m
  have dN' := st_diff dN
  have dD' := st_diff dD
  have dR' := st_diff dR
  have a0 : ∀ s : ℂ, max σ₀ 3 < s.re → σ₀ < s.re ∧ 3 < s.re := fun s hs => max_lt_iff.1 hs
  have E1 : (fun s => A s * D s * B (s - 2) * N (s - 2) * PP m s * V s) = fun s => U s * R (s - 2) * A (s - 2) * D (s - 2) * B s * N s := by
    refine idt (by fun_prop) (by fun_prop) (max σ₀ 3) fun s hs => ?_
    obtain ⟨h1, h2⟩ := a0 s hs
    have e1 := hR s h1
    have e2 := two (s - 2) (by simp; linarith)
    rw [sub_add_cancel] at e2
    apply mul_right_cancel₀ (ne s (by linarith)).2.2
    linear_combination U s * e2 - A s * D s * B (s - 2) * N (s - 2) * e1
  have E2 : (fun s => U s * A (s - 2) * st D (3 - s) * B s * st N (1 - s)) =
      fun s => C * st R (1 - s) * A s * st D (1 - s) * B (s - 2) * st N (3 - s) * V s := by
    refine identity_theorem_one_sub_halfPlane (by fun_prop) (by fun_prop) (max σ₀ 3) fun t ht => ?_
    obtain ⟨h1, h2⟩ := a0 t ht
    have ht' : 1 < (conj t).re := by simp; linarith
    have e1 := hL t h1
    have c2 : conj t + 2 = conj (t + 2) := by rw [map_add, map_ofNat]
    have e2 : st A (t + 2) * st D (t + 2) * (st B t * st N t * st H t) = st R t * (st A t * st D t) * (st B (t + 2) * st N (t + 2) * st H (t + 2)) := by
      have := congrArg conj (two _ ht')
      simpa only [map_mul, c2, st] using this
    have hne : st H t ≠ 0 := (map_ne_zero _).2 (ne _ ht').2.2
    have q1 : 1 - (1 - t) = t := by ring
    have q3 : 3 - (1 - t) = t + 2 := by ring
    have q2 : 1 - (1 - t - 2) = t + 2 := by ring
    rw [hA (1 - t - 2), hA (1 - t), hB (1 - t - 2), hB (1 - t), q1, q2, q3]
    apply mul_right_cancel₀ hne
    linear_combination η * U (1 - t) * e2 + η * st R t * st A t * st D t * st B (t + 2) * st N (t + 2) * e1
  obtain ⟨a, ha, hb⟩ := mul_ne_zero_of_differentiable (f := fun s => A s * B (s - 2)) (by fun_prop) dV (a := 4)
    (mul_ne_zero (ne 4 (by norm_num)).1 (ne _ (by norm_num)).2.1) hV
  refine ⟨C, fun s => ?_⟩
  refine congrFun (cancel_entire (f := fun s => A s * B (s - 2) * V s)
    (g := fun s => PP m s * (N (s - 2) * D s * st N (1 - s) * st D (3 - s)))
    (h := fun s => C * (R (s - 2) * st R (1 - s)) * (N s * D (s - 2) * st N (3 - s) * st D (1 - s)))
    (by fun_prop) (by fun_prop) (by fun_prop) (mul_ne_zero ha hb) fun s => ?_) s
  have e1 := congrFun E1 s
  have e2 := congrFun E2 s
  linear_combination st N (1 - s) * st D (3 - s) * e1 + R (s - 2) * D (s - 2) * N s * e2

end GeneralLinearForms.LanglandsGroupStatements
