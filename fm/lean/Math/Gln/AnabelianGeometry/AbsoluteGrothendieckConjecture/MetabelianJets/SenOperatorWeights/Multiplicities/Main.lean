import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.ModuleInequality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.Equality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.FactorialNorm

set_option autoImplicit false

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sh_le (hEx : MetabelianModulesExist p) (hFun : Fun_Cut p) (hRel : Rel_Cut p) (hLoc : EigenbasisWeightCount p) (hCls : ClassesStatement p) :
    MultiplicityLeSubgroupMultiplicity p := by
  intro X M M' g G c c' μ hP hV hf hμ hs hG hG' x
  have z0 : ∀ i : Fin (0 + 1), i = 0 := fun i => Fin.eq_zero i
  have hT := sh_tan M.toDat G c hP.1 (sh_N M c hP.2.1)
  have hT' := tangent_weight_one_point_of_subgroup hEx M M' G c c' hP.1 hV hP.2.1 hf hμ hs
  obtain ⟨h1, h2, h3, -⟩ := hCls M.toDat G.CC G.io (M.bt G c Fin.elim0) (Fin.cons 1 Fin.elim0)
    (M.ln G c) μ rfl (hLoc X M).1 hT hμ hG
  obtain ⟨h1', h2', -⟩ := hCls M'.toDat G.CC G.io (M'.bt G c' Fin.elim0)
    (Fin.cons 1 Fin.elim0) (M'.ln G c') μ rfl (hLoc X M').1 hT' hμ hG'
  have hβ := sh_lin_add G.io (hT.2.2 0).2.1
  have hc := lineForm_ab_eq_of_form_ab_eq M M' G c c' hf
  have hsub : ∀ a', ∃ w ∈ M'.V, M'.bt G c' Fin.elim0 0 a' = M.bt G c Fin.elim0 0 (M.ab w) := fun a' => by
    obtain ⟨w, hw, rfl⟩ := M'.pair.2.2.2.1 a'
    exact ⟨w, hw, hc w hw⟩
  have hsm : ∀ t : ℝ, 0 < t → 1 ≤ μ * t → ∀ a, t * ‖M.bt G c Fin.elim0 0 a‖ ≤ expConvergenceRadius p →
      ∃ a', M.bt G c Fin.elim0 0 a = M'.bt G c' Fin.elim0 0 a' := fun t ht hm a ha => by
    obtain ⟨v, hv, rfl⟩ := M.pair.2.2.2.1 a
    refine ⟨_, (hc v (hs v hv (le_of_mul_le_mul_left ?_ ht))).symm⟩
    exact ha.trans ((PadicPeriodAnalysis.R.expConvergenceRadius_lt_one₂ p).le.trans (hm.trans_eq (mul_comm _ _)))
  obtain ⟨r, hr, hr'⟩ : ∃ r, (M.ln G c).Good μ r ∧ (M'.ln G c').Good μ r := by
    obtain ⟨r, hr⟩ := hG
    obtain ⟨r', hr'⟩ := hG'
    rcases le_total (r 0) (r' 0) with hle | hle
    · refine ⟨r, hr, h1' r r' hr' hle (fun i => ⟨(hr.1 i).1, (hr.1 i).2.1, fun a => ?_⟩) hr.2.1⟩
      obtain ⟨v, -, e⟩ := hsub a
      rw [z0 i, e]
      exact (hr.1 0).2.2 _
    · refine ⟨r', h1 r' r hr hle (fun i => ⟨(hr'.1 i).1, (hr'.1 i).2.1, fun a ha => ?_⟩) hr'.2.1, hr'⟩
      rw [z0 i] at ha
      obtain ⟨a', e⟩ := hsm _ (hr'.1 0).1 hr'.2.1 a ha.le
      rw [e] at ha
      exact (hr'.1 0).2.2 a' ha
  obtain ⟨Q, -, hQ, hQs⟩ := sh_cos hV (sh_relIndex_ne hEx M M' hV) M.pair.2.2.1 M.pair.2.2.2.1 hβ hμ.le hs
  have hC := localisationDirectSumComponents_of_coset_reps G.io (M.bt G c Fin.elim0) (M'.bt G c' Fin.elim0) r Q hT.1 (hT.2.2 0).2.1 (hT'.2.2 0).2.1 hr.1
    (fun a' => let ⟨w, _, e⟩ := hsub a'; ⟨_, e⟩) (fun a ha => hsm _ (hr.1 0).1 hr.2.1 a ha.le)
    (fun a => let ⟨q, hq, w, hw, e⟩ := hQ a; ⟨q, hq, _, by rw [hc w hw]; exact e⟩)
    (fun q hq q' hq' a' e => by
      obtain ⟨w, hw, e'⟩ := hsub a'
      refine (hQs q' hq' q hq w hw ?_).symm
      rw [e, e']; simpa using hμ.le)
  obtain ⟨q0, hq0, -⟩ := hQ 0
  obtain ⟨Γ, hA⟩ := hr'.2.2.2
  have key := sh_mod hFun hRel M M' hV hT hT' (fun i v hv => by rw [z0 i]; exact hc v hv)
    (fun v hv e => hs v hv (by
      change ‖M.bt G c Fin.elim0 0 (M.ab v)‖ ≤ μ
      rw [e, sh_add_zero hβ, norm_zero]; exact hμ.le))
    (fun i => (hr.1 i).1) hC hμ.le hA hq0 (x + M.bt G c Fin.elim0 0 q0)
  rw [add_sub_cancel_right] at key
  unfold LeafModule₂.mul
  rw [h2 _ r x (Classical.epsilon_spec hG) hr, h2' _ r x (Classical.epsilon_spec hG') hr',
    h3 r x _ hr (sh_near_add hμ.le x q0)]
  exact key

theorem sh_main (hEx : MetabelianModulesExist p) : ShOf_Cut p := fun hFun hRel hLoc hCls =>
  sh_of_le hEx hLoc hCls (sh_le hEx hFun hRel hLoc hCls)

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
