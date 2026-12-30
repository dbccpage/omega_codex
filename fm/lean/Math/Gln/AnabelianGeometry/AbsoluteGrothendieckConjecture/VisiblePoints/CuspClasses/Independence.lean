import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.MultiplicityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.CuspConjugacy
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.OpenSubgroupForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.ActionOnDouble.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.OneRelatorUniversalProperty

namespace AbsoluteGrothendieck.W80.Ind
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem continuous_zc_embedding : Continuous (GaussFieldAbelConverse.zc p) := by
  have h : (GaussFieldAbelConverse.zc p : ℤ_[p] → ℂ_[p]) = (rankOneBaseCp p).ι := funext fun a => (GaussFieldAbelConverse.Ch.rankOneBaseCp_iota a).symm
  rw [h]
  exact (rankOneBaseCp p).ι_cont

theorem ind_lin (f : ℤ_[p] →+ ℂ_[p]) (hf : Continuous f) (u : ℤ_[p]) : f u = GaussFieldAbelConverse.zc p u * f 1 := by
  refine PadicInt.denseRange_intCast.induction_on u
    (isClosed_eq hf (continuous_zc_embedding.mul continuous_const)) fun m => ?_
  rw [map_intCast (GaussFieldAbelConverse.zc p), ← zsmul_eq_mul, ← map_zsmul, zsmul_one]

theorem ind_conj {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {φ : V → ℂ_[p]}
    (hφ : isContinuousHomToCp p V φ) (e : Multiplicative ℤ_[p] →* V) (he : Continuous e) (v : V) (u : ℤ_[p]) :
    φ (v * e (Multiplicative.ofAdd u) * v⁻¹) = GaussFieldAbelConverse.zc p u * φ (e (Multiplicative.ofAdd 1)) := by
  have h1 : φ 1 = 0 := by
    have := hφ.2 1 1
    rw [mul_one] at this
    exact left_eq_add.mp this
  have h2 : φ v + φ v⁻¹ = 0 := by rw [← hφ.2, mul_inv_cancel, h1]
  have h3 := ind_lin (AddMonoidHom.mk' (fun a : ℤ_[p] => φ (e (Multiplicative.ofAdd a)))
    (fun a b => by rw [ofAdd_add, map_mul, hφ.2])) (hφ.1.comp (he.comp continuous_ofAdd)) u
  rw [hφ.2, hφ.2]
  change φ (e (Multiplicative.ofAdd u)) = GaussFieldAbelConverse.zc p u * φ (e (Multiplicative.ofAdd 1)) at h3
  linear_combination h2 + h3

theorem weight_zero_hom_cusp_eq_zero (X : Ctx p) (V : Subgroup X.F) (hVo : IsOpen (V : Set X.F)) {n : ℕ} (y : Fin n → V)
    (hC : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x V y) (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hle : H ≤ X.H0) (φ : V → ℂ_[p]) (hφ : isCyclotomicEigenHom p X.ρ V H 0 φ) (c : Fin n) : φ (y c) = 0 := by
  have hp : p ≠ 2 := X.hyp.1.1
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨ey, H', hc, h1, hH', hσ⟩ := AbsoluteGrothendieck.W71.Du.exists_open_cusp_eq_conj_chi_pow X V hVo y hC
  refine GaussFieldAbelConverse.Ch.eq_zero_of_tateTwist_invariant hp3 (H ⊓ H') (by rw [Subgroup.coe_inf]; exact hH.inter hH') (m := -1) (by decide)
    (φ (y c)) fun u hu => ?_
  obtain ⟨hu1, hu2⟩ := Subgroup.mem_inf.1 hu
  obtain ⟨v, hv⟩ := hσ ⟨u, hle hu1⟩ hu2 c
  have hm : X.ρ ⟨u, hle hu1⟩ (y c : X.F) ∈ V := by rw [hv]; exact Subtype.coe_prop _
  have h2 := hφ.2 ⟨u, hle hu1⟩ hu1 (y c) hm
  have h3 : (⟨X.ρ ⟨u, hle hu1⟩ (y c : X.F), hm⟩ : V) =
      v * ey c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p u)) * v⁻¹ := Subtype.ext hv
  rw [h3, ind_conj hφ.1 (ey c) (hc c), h1, zpow_zero, Units.val_one, map_one, one_mul] at h2
  have h4 : GaussFieldAbelConverse.zc p ((inertiaCyclotomicChar p u : ℤ_[p]ˣ) : ℤ_[p]) * φ (y c) = u • φ (y c) := h2
  rw [← h4, ← mul_assoc, ← map_mul, ← Units.val_mul, zpow_neg_one, inv_mul_cancel, Units.val_one, map_one, one_mul]

theorem ind_hom {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {V : Subgroup F} [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] {g n : ℕ} {α β : Fin g → V} {y : Fin n → V}
    (hM : MarkSys p α β y) (d : Fin n → ℤ_[p]) (hd : ∑ j, d j = 0) :
    ∃ φ : V → ℂ_[p], isContinuousHomToCp p V φ ∧ ∀ j, φ (y j) = GaussFieldAbelConverse.zc p (d j) := by
  obtain ⟨t, ht, -, -, hy⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_markLim p α β y hM (Multiplicative ℤ_[p])
    (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ActionOnDouble.proP_multiplicative_padicInt p) (fun _ => 1) (fun _ => 1) (fun j => Multiplicative.ofAdd (d j)) (by
      simp only [rel, List.prod_ofFn, ← ofAdd_sum, hd]
      simp)
  refine ⟨fun v => GaussFieldAbelConverse.zc p (Multiplicative.toAdd (t v)),
    ⟨continuous_zc_embedding.comp (continuous_toAdd.comp ht), fun u v => by simp only [map_mul, toAdd_mul, map_add]⟩, fun j => ?_⟩
  simp only [hy, toAdd_ofAdd]

theorem ind_rel (hEx : GenusZeroDataExist p) {X : Ctx p} (M : Mod X) (z : Pt M) {n : ℕ} (y : Fin n → M.V)
    (hF : M.IsFull) (hC : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y) (c c' : Fin n) (s t : ℂ_[p])
    (h : ∀ j, s * form (z.c j) (M.ab (y c)) + t * form (z.c j) (M.ab (y c')) = 0)
    (φ : M.V → ℂ_[p]) (hφ : isContinuousHomToCp p M.V φ) : s * φ (y c) + t * φ (y c') = 0 := by
  have hVo : IsOpen (M.V : Set X.F) := M.ex.1
  obtain ⟨H, hH, hle, -, hsp⟩ := X.hyp.1.2.2.2.2.2 M.V hVo
  obtain ⟨m, a, ψ, k, hψ, rfl⟩ := hsp φ hφ
  have key : ∀ i, s * ψ i (y c) + t * ψ i (y c') = 0 := by
    intro i
    by_cases h0 : ψ i = 0
    · simp [h0]
    rcases X.w01 M.V H (k i) (ψ i) hVo hH hle h0 (hψ i) with hk | hk
    · have hi := hψ i
      rw [hk] at hi
      rw [weight_zero_hom_cusp_eq_zero X M.V hVo y hC H hH hle _ hi c, weight_zero_hom_cusp_eq_zero X M.V hVo y hC H hH hle _ hi c']
      simp
    · have hi := hψ i
      rw [hk] at hi
      have hw : ψ i ∈ HomsOfWeight₂ p X.ρ M.V 1 := ⟨H, hH, hle, hi⟩
      obtain ⟨l, hl⟩ := AbsoluteGrothendieck.W71.Ex.exists_eq_form_of_weight_one M hF hi.1 hw
      have hl1 : M.FormHasWeight 1 l := by
        have he : ψ i = fun v : M.V => form l (M.ab v) := funext hl
        exact show (fun v : M.V => form l (M.ab v)) ∈ HomsOfWeight₂ p X.ρ M.V 1 from he ▸ hw
      obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1
        ((((hEx.2.2.2 X).2.2 M).2.2.2.2 z).1 l hl1)
      rw [hl, hl, ← hb, AbsoluteGrothendieck.W71.Ex.form_sum_smul₂, AbsoluteGrothendieck.W71.Ex.form_sum_smul₂, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => by linear_combination b j * h j
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by linear_combination a i * key i

theorem indep_main (p : ℕ) [Fact p.Prime] : BIndep p := by
  intro hEx X M z g n α β y hF hM hC hn c c' hcc
  have : CompactSpace M.V :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ M.ex.1).isCompact
  obtain ⟨e, he1, he2⟩ : ∃ e : Fin n, e ≠ c ∧ e ≠ c' := by
    by_contra hno
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {c, c'} := fun e _ => by
      by_contra hne
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      exact hno ⟨e, hne⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h : ∀ j, s * form (z.c j) (M.ab (y c)) + t * form (z.c j) (M.ab (y c')) = 0 := fun j => congrFun hst j
  have hd : ∀ a : Fin n, ∑ j, (Pi.single a 1 - Pi.single e 1 : Fin n → ℤ_[p]) j = 0 := fun a => by
    simp [Finset.sum_sub_distrib]
  obtain ⟨φ, hφ, hv⟩ := ind_hom hM _ (hd c)
  obtain ⟨φ', hφ', hv'⟩ := ind_hom hM _ (hd c')
  have r := ind_rel hEx M z y hF hC c c' s t h φ hφ
  have r' := ind_rel hEx M z y hF hC c c' s t h φ' hφ'
  rw [hv, hv] at r
  rw [hv', hv'] at r'
  simp [he1.symm, he2.symm, hcc, hcc.symm] at r r'
  exact ⟨r, r'⟩

end
end AbsoluteGrothendieck.W80.Ind
