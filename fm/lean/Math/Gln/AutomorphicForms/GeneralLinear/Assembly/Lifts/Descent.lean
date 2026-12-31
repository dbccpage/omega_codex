import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.Matching
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.CuspidalSumLemmas
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.DirichletMeanWeights

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.Main.Top Pair
variable {K : Type} [Field K] [NumberField K]

theorem isWeaklyAutomorphic_baseChange (D : DegreeOnePlaceRules K) (W : CuspidalSumRules K) (fl : AllRanksTemperedAE K) (b : WeakBaseChange ℚ K) {γ : Sys ℚ} (h : IsWeaklyAutomorphic γ) : IsWeaklyAutomorphic (res K γ) := by
  obtain ⟨S, r, c, hc, e⟩ := h.fam
  have off := D.up _ (ev_notMem S)
  refine (IsWeaklyAutomorphic.sum Finset.univ (fun i => res K (c i)) fun i _ => ?_).congr (off.mono fun w hw => ?_)
  · obtain ⟨⟨f, hf⟩, h1⟩ := hc i
    obtain ⟨Y, hY⟩ := b f ((ev_notMem S).mono fun v hv => ⟨_, hf v hv⟩)
    refine W.ofI fl Y _ ((off.and hY).mono fun w ⟨o, h⟩ => h _ (hf _ o)) ((D.inf.and_eventually off).mono fun w ⟨_, o⟩ z hz => ?_)
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_pow, h1 _ o y hy, one_pow]
  · simp only [Finset.sum_apply, res, e _ hw]
    exact (map_sum (Multiset.mapAddMonoidHom _) _ _).symm

variable [IsGalois ℚ K]

theorem mean_comp_gal (σ : Gal(K/ℚ)) {φ : Pl K → ℂ} {c : ℂ} (h : HasDirichletMean₂ φ c) : HasDirichletMean₂ (fun v => φ (Hk.gal σ v)) c := by
  have G := separating_hecke_characters_galois_statement ℚ K
  let e : Pl K ≃ Pl K := ⟨Hk.gal σ, Hk.gal σ⁻¹, fun v => by rw [← G.mul, inv_mul_cancel, G.one], fun v => by rw [← G.mul, mul_inv_cancel, G.one]⟩
  have hq : ∀ v, q (e v) = q v := fun v => by
    have u := G.under σ v
    rw [((numberFieldPlaces_aux_holds ℚ K).2.2 (e v)).2, ((numberFieldPlaces_aux_holds ℚ K).2.2 v).2]
    exact congrArg₂ (fun x n => q x ^ n) u.1 u.2.1
  refine h.congr fun s => ?_
  rw [mean_eq_tsum_dirichletMeanWeight, mean_eq_tsum_dirichletMeanWeight, ← e.tsum_eq]
  simp only [dirichletMeanWeight, hq]
  rfl

theorem desc (mn : Mns) (dg : Degs) (wa : Was) (wp : WaP) (uq : SystemClassClosureAndUniqueness) (chi : Chi) (mt : Match) {R : Sys K → Prop} (hR : Ring R) (flQ : AllRanksTemperedAE ℚ) (fl : AllRanksTemperedAE K)
    (i : WeakInduction ℚ K) (b : WeakBaseChange ℚ K) {α : Sys K} (hα : R α) : IsWeaklyAutomorphic α := by
  have M := mn K
  have W := wa K
  have G := separating_hecke_characters_galois_statement ℚ K
  obtain ⟨u1, u2, u3⟩ := uq K
  have w0 : IsWeaklyAutomorphic (0 : Sys K) := ⟨∅, 0, by simp, by simp⟩
  have one : ∀ ρ, R ρ → HasMeanInnerProduct (tr ρ) (tr ρ) 1 → IsWeaklyAutomorphic ρ := fun ρ hρ n1 => by
    have bρ := M.tm _ (hR.tm _ hρ)
    have wβ := isWeaklyAutomorphic_baseChange (dg K) W fl b (hR.ind ρ hρ)
    have bβ := M.tm _ (W.tm _ wβ)
    obtain ⟨S, r, c, hc, e⟩ := wβ.fam
    have bc := fun t => M.tm _ (hc t).tm
    choose n hn using fun t => (u2 R hR ρ hρ).2 _ (mt K R hR flQ fl i S (c t) (hc t))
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
    have hres := (chi K).2.1
    have bσ : ∀ σ : Gal(K/ℚ), Bd (tr fun v => ρ (Hk.gal σ v)) := fun σ => bρ.imp fun _ h _ => h _
    have y := sum_l M Finset.univ (fun σ : Gal(K/ℚ) => tr fun v => ρ (Hk.gal σ v)) (fun _ => 0) bβ fun σ _ => ⟨bσ σ, by
      have := mean_comp_gal σ x
      simp only [tr, res, (G.under σ _).1, (G.under σ _).2.1] at this
      exact this⟩
    rw [Finset.sum_const_zero] at y
    have z : HasMeanInnerProduct (tr (res K (inductionToRat ρ))) (tr (res K (inductionToRat ρ))) 0 := congr M (bd_sum _ _ fun σ _ => bσ σ) bβ (hres.mono fun v hv => by
      rw [← match_tr_sum, tr, tr, hv, Finset.sum_apply]) .rfl y
    have t0 : tr (0 : Sys K) = 0 := rfl
    refine w0.congr ((hres.and ((wp K _ _ wβ w0).2.1 (by simpa [Close, t0] using z))).mono fun v ⟨h1, h2⟩ => ?_)
    rw [h1, Pi.zero_apply, Finset.sum_eq_zero_iff] at h2
    simpa [G.one] using (h2 1 (Finset.mem_univ _)).symm
  obtain ⟨r, ρ, hρ, e⟩ := hR.split α hα
  have w := IsWeaklyAutomorphic.sum Finset.univ ρ fun t _ => one _ (hρ t).1 (hρ t).2
  refine w.congr (u3 _ _ (u2 R hR α hα).1 (u1 flQ i _ w) (hasDirichletMean_zero_of_eventually_zero (e.mono fun v hv => ?_))).symm
  rw [Pi.sub_apply, match_tr_sum, hv, sub_self, zero_mul]

end GeneralLinearForms.LanglandsGroupStatements
