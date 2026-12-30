import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.AllNumberFields
import Gln.AutomorphicForms.GeneralLinear.Assembly.Lifts.Descent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground Pair

theorem s_matchA : St_matchA := by
  intro mn dg cr wa wp avg uq u3 rc rest K _ _ R hR flQ fl i b
  have M := mn K
  have W := wa K
  obtain ⟨u1, u2, -⟩ := uq K
  replace u3 := u3 K
  have bt : ∀ γ : Sys K, IsWeaklyAutomorphic γ → Bd (tr γ) := fun γ h => M.tm γ (W.tm γ h)
  have ta : ∀ {α β γ : Sys K}, α =ᶠ[cofinite] β + γ → tr α =ᶠ[cofinite] tr β + tr γ := fun h => h.mono fun v hv => by
    simp only [tr, hv, Pi.add_apply, Multiset.sum_add]
  have mt : ∀ S c, IsUnimodularCuspidalOff S c → R c := fun S c hc => by
    have wc := hc.wa
    have ic := u1 flQ i c wc
    obtain ⟨χ, E, C, h, fin⟩ := rest K S c fl b hc ic
    have wE := fun j => (h j).2.1
    have rs : ∀ j, R (sX c (χ j)) := fun j => hR.tw _ _ (hR.res _ (ic.2 _ (h j).1)) ((cr K).inv _ (h j).1)
    have es := fun j => ta (h j).2.2.1
    obtain ⟨r, ρ, hρ, hsum⟩ := hR.split _ (rs 0)
    have bρ : ∀ t, Bd (tr (ρ t)) := fun t => M.tm _ (hR.tm _ (hρ t).1)
    obtain ⟨t, ht⟩ := avg K (tr c) (fun j => tr (E j)) r (fun t => tr (ρ t)) C (bt c wc) (fun j => (h j).2.2.2)
      (W.cuspCondition₂ S c hc).2 (fun j => (wp K _ _ wc (wE j)).1) (fun i j => (wp K _ _ (wE i) (wE j)).1) (fin c wc) (fun i => fin _ (wE i))
      ((es 0).symm.trans hsum) fun t => ⟨bρ t, (hρ t).2, fun j => by
        obtain ⟨n, hn⟩ := (u2 R hR _ (hρ t).1).2 _ (rs j)
        exact ⟨n, congr M (bρ t) (M.tm _ (hR.tm _ (rs j))) EventuallyEq.rfl (es j) hn⟩⟩
    exact hR.congr _ _ (hρ t).1 (u3 _ _ (u2 R hR _ (hρ t).1).1 ic ht)
  have w0 : IsWeaklyAutomorphic (0 : Sys K) := ⟨∅, 0, by simp, by simp⟩
  have one : ∀ ρ, R ρ → HasMeanInnerProduct (tr ρ) (tr ρ) 1 → IsWeaklyAutomorphic ρ := fun ρ hρ n1 => by
    have bρ := M.tm _ (hR.tm _ hρ)
    have wβ := isWeaklyAutomorphic_baseChange (dg K) W fl b (hR.ind ρ hρ)
    obtain ⟨S, r, c, hc, e⟩ := wβ.fam
    have bc := fun t => M.tm _ (hc t).tm
    choose n hn using fun t => (u2 R hR ρ hρ).2 _ (mt S (c t) (hc t))
    by_cases h : ∃ t, n t ≠ 0
    · obtain ⟨t, ht⟩ := h
      have d := bd_sub bρ (bc t)
      have x := sub_l M bρ (bc t) d (sub_r M bρ bρ (bc t) n1 (hn t)) (sub_r M (bc t) bρ (bc t) (symm M (hn t)) (W.cuspCondition₂ S _ (hc t)).2)
      have y := M.le 0 _ 0 _ (bd_const 0) (bounded_mul_conj d d) (.of_forall fun v => by rw [mul_conj]; exact normSq_nonneg _) (hasDirichletMean_zero_of_eventually_zero (.of_forall fun _ => rfl)) x
      have z : n t = 1 := by
        simp only [zero_re, map_natCast, sub_re, one_re, natCast_re] at y
        have : (n t : ℝ) ≤ 1 := by linarith
        have : n t ≤ 1 := by exact_mod_cast this
        omega
      rw [z] at x
      exact (hc t).wa.congr (u3 _ _ (u2 R hR ρ hρ).1 (u1 flQ i _ (hc t).wa) (by simpa [Close] using x)).symm
    push Not at h
    have x : HasMeanInnerProduct (tr ρ) (tr (res K (inductionToRat ρ))) 0 := by
      have := sum_r M Finset.univ (fun t => tr (c t)) (fun _ => 0) bρ fun t _ => ⟨bc t, by simpa [h t] using hn t⟩
      rw [Finset.sum_const_zero] at this
      refine congr M bρ (bd_sum _ _ fun t _ => bc t) .rfl ((ev_notMem S).mono fun v hv => ?_) this
      rw [← match_tr_sum, tr, tr, e v hv, Finset.sum_apply]
    exact w0.congr (rc K ρ (hR.tm _ hρ) (hR.ind _ hρ) x).symm
  have ds : ∀ α, R α → IsWeaklyAutomorphic α := fun α hα => by
    obtain ⟨r, ρ, hρ, e⟩ := hR.split α hα
    have w := IsWeaklyAutomorphic.sum Finset.univ ρ fun t _ => one _ (hρ t).1 (hρ t).2
    refine w.congr (u3 _ _ (u2 R hR α hα).1 (u1 flQ i _ w) (hasDirichletMean_zero_of_eventually_zero (e.mono fun v hv => ?_))).symm
    rw [Pi.sub_apply, match_tr_sum, hv, sub_self, zero_mul]
  refine ⟨mt, ds, fun S c hc β γ hβ hγ h => ?_⟩
  have wβ := ds β hβ
  have wγ := ds γ hγ
  have bβ := bt β wβ
  have bγ := bt γ wγ
  obtain ⟨n1, h1⟩ := (wp K _ _ wβ wβ).1
  obtain ⟨n2, h2⟩ := (wp K _ _ wβ wγ).1
  obtain ⟨n3, h3⟩ := (wp K _ _ wγ wβ).1
  obtain ⟨n4, h4⟩ := (wp K _ _ wγ wγ).1
  have e := ta (α := c) (β := β) (γ := γ) (h.mono fun v hv => hv.2.2)
  have s := unique (congr M (bt c hc.wa) (bt c hc.wa) e e (W.cuspCondition₂ S c hc).2) (add_l M bβ bγ (bd_add bβ bγ) (add_r M bβ bβ bγ h1 h2) (add_r M bγ bβ bγ h3 h4))
  have s' : 1 = n1 + n2 + (n3 + n4) := by exact_mod_cast s
  have t0 : tr (0 : Sys K) = 0 := rfl
  have z : ∀ δ : Sys K, IsWeaklyAutomorphic δ → HasMeanInnerProduct (tr δ) (tr δ) (0 : ℕ) → ¬ ∀ᶠ v in cofinite, δ v ≠ 0 := fun δ w h0 h => by
    obtain ⟨v, -, a, a'⟩ := ((dg K).inf.and_eventually (h.and ((wp K _ _ w w0).2.1 (by simpa [Close, t0] using h0)))).exists
    exact a a'
  obtain rfl | rfl : n1 = 0 ∨ n4 = 0 := by omega
  exacts [z β wβ h1 (h.mono fun _ hv => hv.1), z γ wγ h4 (h.mono fun _ hv => hv.2.1)]

end GeneralLinearForms.LanglandsGroupStatements
