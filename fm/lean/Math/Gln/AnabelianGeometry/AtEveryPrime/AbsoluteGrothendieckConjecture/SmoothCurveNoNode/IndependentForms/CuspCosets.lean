import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IndependentForms.CuspCosets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements

namespace AbsoluteGrothendieck.SmoothCurveNoNode.IndependentForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p}

theorem exists_open_normal_mul_not_mem_atEveryPrime (I : Subgroup X.F) (hI : IsClosed (I : Set X.F)) (a b : X.F) (ha : a ∉ I) (hb : b ∉ I) :
    ∃ N0 : Subgroup X.F, IsOpen (N0 : Set X.F) ∧ N0.Normal ∧ ∀ u ∈ N0, u * a ∉ I ∧ u * b ∉ I := by
  have hU : IsOpen ((fun u : X.F => u * a) ⁻¹' (I : Set X.F)ᶜ ∩ (fun u : X.F => u * b) ⁻¹' (I : Set X.F)ᶜ) :=
    (hI.isOpen_compl.preimage (continuous_mul_right a)).inter (hI.isOpen_compl.preimage (continuous_mul_right b))
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    ⟨by simpa using ha, by simpa using hb⟩
  exact ⟨H.toSubgroup, H.isOpen', H.isNormal', fun u hu => hH hu⟩

theorem mul_self_not_mem_cusp_group_atEveryPrime (hz : ProPCurveIsomorphisms.Zen_Cut_atEveryPrime p) (hc : CentraliserPropertiesAtEveryPrime p) (c : Fin X.n) (t d : X.F)
    (hd : d ∉ Cyc (t * X.x c * t⁻¹)) : d * d ∉ Cyc (t * X.x c * t⁻¹) := by
  intro h
  by_cases h1 : d * d = 1
  · have hfin : IsOfFinOrder d := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by rw [pow_two]; exact h1⟩
    have hJ : Finite (Subgroup.zpowers d) := hfin.finite_zpowers
    have h2 := (hz X).2.2.1 _ hJ
    have h3 : d = 1 := by
      have := Subgroup.mem_zpowers d
      rw [h2] at this
      exact this
    exact hd (h3 ▸ (Cyc (t * X.x c * t⁻¹)).one_mem)
  · have e : d * (d * d) * d⁻¹ = d * d := by group
    exact hd ((hc X c t (d * d) h h1).2.2 d (by rw [e]; exact h))

theorem exists_mul_mem_cusp_group_of_same_cusp_atEveryPrime {N N0 : Subgroup X.F} (hle : N ≤ N0) (hn : N0.Normal) {c : Fin X.n} {t t'' f f' v v' s s' : X.F}
    (hv : v ∈ N) (hv' : v' ∈ N) (hs : s ∈ Cyc (X.x c)) (hs' : s' ∈ Cyc (X.x c))
    (he : f * t = v * t'' * s) (he' : f' * t = v' * t'' * s') :
    ∃ u ∈ N0, u * (f'⁻¹ * f) ∈ Cyc (t * X.x c * t⁻¹) := by
  have hf : f = v * t'' * s * t⁻¹ := eq_mul_inv_of_mul_eq he
  have hf' : f' = v' * t'' * s' * t⁻¹ := eq_mul_inv_of_mul_eq he'
  refine ⟨f'⁻¹ * (v' * v⁻¹) * f'⁻¹⁻¹, hn.conj_mem _ (hle (N.mul_mem hv' (N.inv_mem hv))) _, ?_⟩
  have h1 : f'⁻¹ * (v' * v⁻¹) * f'⁻¹⁻¹ * (f'⁻¹ * f) = t * (s'⁻¹ * s) * t⁻¹ := by
    rw [hf, hf']; group
  rw [h1]
  exact conj_mem_cyc_conj_of_mem₄ t ((Cyc (X.x c)).mul_mem ((Cyc (X.x c)).inv_mem hs') hs)

theorem value_eq_mul_value_of_mem_cusp_group_atEveryPrime {A : ArithAtEveryPrime X} (hpow : PadicPowersAtEveryPrime p) {N : Subgroup X.F} (hN : IsOpen (N : Set X.F)) {c : Fin X.n}
    {t t'' f v s ν y : X.F} (hv : v ∈ N) (hs : s ∈ Cyc (X.x c)) (hft : f * t = v * t'' * s)
    (hν : ν ∈ Cyc (f * t * X.x c * (f * t)⁻¹)) (hνN : ν ∈ N) (hν1 : ν ≠ 1)
    (hy : Cyc y = Cyc (t'' * X.x c * t''⁻¹) ⊓ N) :
    ∃ h : ℤ_[p], h ≠ 0 ∧ ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A N, w ν = GaussFieldAbelConverse.zc p h * w y := by
  have h1 : v⁻¹ * ν * v ∈ Cyc y := by
    rw [hy, Subgroup.mem_inf]
    refine ⟨?_, N.mul_mem (N.mul_mem (N.inv_mem hv) hνN) hv⟩
    rw [hft] at hν
    have h2 := (cyc_conj_iff (v * t'' * s)).mp hν
    rw [cyc_conj_iff]
    have h3 : t''⁻¹ * (v⁻¹ * ν * v) * t'' = s * ((v * t'' * s)⁻¹ * ν * (v * t'' * s)) * s⁻¹ := by group
    rw [h3]
    exact (Cyc (X.x c)).mul_mem ((Cyc (X.x c)).mul_mem hs h2) ((Cyc (X.x c)).inv_mem hs)
  have hyN : y ∈ N := by
    have := self_cyc y
    rw [hy] at this
    exact this.2
  obtain ⟨h, hh⟩ := (hpow X y (v⁻¹ * ν * v)).1.mp h1
  refine ⟨h, fun h0 => ?_, fun w hw => ?_⟩
  · apply hν1
    have h4 := (hpow X y (v⁻¹ * ν * v)).2.1 (h0 ▸ hh)
    calc ν = v * (v⁻¹ * ν * v) * v⁻¹ := by group
      _ = 1 := by rw [h4]; group
  · have e := (hpow X y (v⁻¹ * ν * v)).2.2 h N w hh hN hw.1 hw.2.1 1 (by rw [pow_one]; exact hyN)
      (N.mul_mem (N.mul_mem (N.inv_mem hv) hνN) hv)
    rw [pow_one, Nat.cast_one, one_mul] at e
    rw [← e]
    have hadd := hw.2.1
    have w1 : w 1 = 0 := by
      have := hadd 1 N.one_mem 1 N.one_mem
      rw [mul_one] at this
      linear_combination -this
    have e1 : w (v * v⁻¹) = w v + w v⁻¹ := hadd v hv v⁻¹ (N.inv_mem hv)
    rw [mul_inv_cancel, w1] at e1
    have e2 : w ν = w (v⁻¹ * ν * v) + w v⁻¹ + w v := by
      have e3 : ν = v⁻¹⁻¹ * ((v⁻¹ * ν * v) * v⁻¹) := by group
      conv_lhs => rw [e3]
      rw [hadd _ (N.inv_mem (N.inv_mem hv)) _ (N.mul_mem (N.mul_mem (N.mul_mem (N.inv_mem hv) hνN) hv) (N.inv_mem hv)),
        hadd _ (N.mul_mem (N.mul_mem (N.inv_mem hv) hνN) hv) _ (N.inv_mem hv), inv_inv]
      ring
    rw [e2]
    linear_combination -e1

end

end AbsoluteGrothendieck.SmoothCurveNoNode.IndependentForms
