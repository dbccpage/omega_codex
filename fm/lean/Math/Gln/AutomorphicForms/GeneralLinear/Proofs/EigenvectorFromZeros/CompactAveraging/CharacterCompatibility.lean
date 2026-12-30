import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.CompactAveraging.LocalUnipotentComponents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompactAveragingTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (archComponent_eq_one_of_near_zero₃ near_on near_mono near_one)
open GeneralLinearForms.Proofs₂.OneRowCutoff (near_mul near_inv)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem term (K : AdelicBasicFactsHold) {c : k} {S T : Finset (Pl k)} {u₀ : Pl k} {δ ϖ₀ : (u₀.adicCompletion k)ˣ}
    {J : Subgroup (GL (Fin m) (u₀.adicCompletion k))} {χ : GL (Fin m) (u₀.adicCompletion k) → ℂ}
    {g₀ : GL (Fin m) (u₀.adicCompletion k)} (Ty : SimpleSupercuspidalTypeProps u₀ δ ϖ₀ J χ g₀) {M₀ : (Ad k)ˣ}
    (hD : Deep c S u₀ δ ϖ₀ m M₀) (hT : T ⊆ S) (h0 : u₀ ∈ S) (hU : IsUnramifiedCharacterOff c (↑S \ ↑T))
    (hc : ‖pv u₀ (algebraMap k (Ad k) c) - 1‖ < 1) (hL : HasAddCharConductorMaximalIdeal u₀ δ) (hm : 0 < m) {κ : G k m} (hκ : κ ∈ MixedLevelSubgroup T u₀ J)
    {b η : G k (m + 1)} (hb : Uni b) (hη : Near S 0 M₀ η) (e : uh κ = b * η) :
    psi (algebraMap k (Ad k) c * sup 0 b) = χ (gv u₀ κ) := by
  have B := K.bas k
  have P := K.psi
  have gb0 : glInfiniteComponent b = 1 := by
    have := congrArg glInfiniteComponent e
    rw [map_mul, archComponent_adelicBlockEmbed, hκ.1, map_one, archComponent_eq_one_of_near_zero₃ hη, mul_one] at this
    exact this.symm
  have gbv : ∀ v ∉ S, gv v b = 1 := fun v hv => by
    have := congrArg (gv v) e
    rw [map_mul, localComponent_adelicBlockEmbed₂, hκ.2.2.2 v (fun h => hv (h ▸ h0)) (fun h => hv (hT h)), map_one,
      hη.2.1 v (by simpa using hv), mul_one] at this
    exact this.symm
  obtain ⟨n, a, x, hn, hκa, rfl, hs⟩ := blk K.mat hm hb e
  obtain ⟨ha, hx⟩ := near_dn K.mat K.cmp hη
  have key : ∀ u ∈ S, psi (algebraMap k (Ad k) c * ev u (pv u (sup 0 b))) = if u = u₀ then χ (gv u₀ κ) else 1 := by
    intro u hu
    have e1 : pv u (sup 0 b) = sup 0 (gv u n) + -(pv u (lastEntry x)) := by rw [hs, map_sub, pv_sup_eq_sup_localComponent K.mat]; ring
    rw [e1, ev_add B, mul_add, (P k).1, (hD.2.1 u hu).2 (-(pv u (lastEntry x)))
      (by rw [norm_neg]; exact norm_pv_lst_le B x (norm_nonneg _) (hx u)), mul_one]
    have gn : gv u κ = gv u n * gv u a := by rw [hκa, map_mul]
    have gn' : gv u n = gv u κ * (gv u a)⁻¹ := by rw [gn, mul_inv_cancel_right]
    by_cases hu0 : u = u₀
    · subst hu0
      rw [if_pos rfl]
      obtain ⟨i1, i2⟩ := hD.2.2 (gv u a) (ha.2.2 u).1 (ha.2.2 u).2
      have aJ : gv u a ∈ J := (Ty.mem _).2 ⟨1, i1⟩
      have χa : χ (gv u a) = 1 := by rw [Ty.val 1 _ i1, i2]
      have nJ : gv u n ∈ J := by rw [gn']; exact mul_mem hκ.2.1 (inv_mem aJ)
      rw [gn, (Ty.mul _ nJ).2.2 _ aJ, χa, mul_one, Ty.uni _ nJ (unipotent_localComponent₃ K.mat u hn)]
      obtain ⟨u', hi⟩ := (Ty.mem _).1 nJ
      have hp : ‖sup 0 (gv u n)‖ ≤ ‖δ.val‖ := sup_le B _ (norm_nonneg _) fun a' b' hab => by
        have := hi.2 a' b'
        rw [if_pos (Fin.lt_def.2 (by omega))] at this
        have e' : ((b'.val : ℤ) - a'.val) = 1 := by omega
        rwa [e', zpow_one] at this
      have hδ : δ.val ≠ 0 := δ.ne_zero
      have e2 : pv u (algebraMap k (Ad k) c) * sup 0 (gv u n) = sup 0 (gv u n) +
          δ.val * ((pv u (algebraMap k (Ad k) c) - 1) * sup 0 (gv u n) / δ.val) := by
        field_simp; ring
      rw [mul_ev B, e2, ev_add B, (P k).1, hL.1 _ ?_, mul_one]
      rw [norm_div, norm_mul, div_lt_one (norm_pos_iff.2 hδ)]
      calc _ ≤ ‖pv u (algebraMap k (Ad k) c) - 1‖ * ‖δ.val‖ := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
        _ < 1 * ‖δ.val‖ := mul_lt_mul_of_pos_right hc (norm_pos_iff.2 hδ)
        _ = _ := one_mul _
    · rw [if_neg hu0]
      by_cases huT : u ∈ T
      · refine un1 K hU (by simp [huT]) (sup_le B _ zero_le_one fun a' b' _ => (((K.cmp k m).ko u _).1 ?_ a' b').1)
        rw [gn']; exact mul_mem (hκ.2.2.1 u huT) (inv_mem (ha.2.2 u).1)
      · refine (hD.2.1 u hu).2 _ (sup_le B _ (norm_nonneg _) fun a' b' hab => ?_)
        rw [gn', hκ.2.2.2 u hu0 huT, one_mul, ← map_inv]
        have := ((near_inv (K.cmp k m) ha).2.2 u).2 a' b'
        rwa [Matrix.sub_apply, Matrix.one_apply_ne (fun h => by rw [h] at hab; omega), sub_zero] at this
  rw [ad_S B S (s := sup 0 b) (by rw [pinf_sup_eq_sup_archComponent K.mat, gb0, sup_one])
    (fun v hv => by rw [pv_sup_eq_sup_localComponent K.mat, gbv v hv, sup_one]), Finset.mul_sum, GeneralLinearForms.Proofs₂.LocalWhittakerTest.psi_sum P,
    Finset.prod_congr rfl key, Finset.prod_ite_eq' S u₀, if_pos h0]

end GeneralLinearForms.Proofs₂.CompactAveragingTheorem
