import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.DerivedGroup.Vanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.DerivedGroup.ShiftOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.UniversalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LimitsOfSolutions

noncomputable section
namespace ProPGrothendieck.SO.F
open Module Filter Topology ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.P MulAut
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
set_option maxHeartbeats 800000 in
theorem fd_holds : ExistsWeightOneDerivation := by
  have tr := fd_tr l3_holds
  have one := fd_one
  intro p _ Y S s e φ U D x₀ x ms φe cr _ ug dm ps _ hx _ sx _ N hN hb n
  classical
  obtain ⟨I, _, F, hF⟩ := fd_fin cr ms φe dm ps hx sx n
  obtain ⟨L, eL⟩ := fd_gl (Y := Y)
  let δ := Finsupp.linearCombination ℂ_[p] L ∘ₗ (Finsupp.supported ℂ_[p] ℂ_[p] (D : Set (MulAut Y.Q))).subtype
  have dl d f : (δ d f).1 = lw d.1 f := linearCombination_log_apply eL (fun k m => dm k (d.2 m)) f
  have hF d (o : ∀ i, δ d (F i) = 0) := hF d.1 d.2 fun i => (dl d _).symm.trans (congrArg Subtype.val (o i))
  obtain ⟨d₀, h₀⟩ : ∃ d, ∀ f : fdG Y, IsZeroExtendedHom U f.1 → (δ d f).1 = N f := by
    clear hb
    induction hN using Submodule.span_induction with
    | mem N h =>
      obtain ⟨k, m, j, a, rfl⟩ := h
      exact ⟨⟨_, Finsupp.single_mem_supported _ 1 m⟩, fun f o => by rw [dl, ← fd_log (a _ o)]; simp [lw]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b => exact a.elim fun a u => b.elim fun b v => ⟨a + b, fun f o => by simp [u f o, v f o]⟩
    | smul c _ _ a => exact a.elim fun a u => ⟨c • a, fun f o => by simp [u f o]⟩
  have e0 : e ≠ 0 := fun z => by simp [z] at φe
  have hs (f : fdG Y) (o : IsZeroExtendedHom U f.1) : IsZeroExtendedHom U (L s f).1 := eL s ms f ▸ fd_ho cr ms o
  let T : End ℂ_[p] (End ℂ_[p] (fdG Y)) := LinearMap.mulLeft _ (e⁻¹ • L s) - LinearMap.mulRight _ (e⁻¹ • L s) + 1
  obtain ⟨d, m, h1, h2⟩ := exists_eq_on_and_pow_apply_eq_zero δ (L s) F (fun i => (F i).2.elim fun W w => have := w.1.2.1; .of_injective (((fdG Y).subtype ∘ₗ Submodule.subtype _).codRestrict W (by
      rintro ⟨_, d, rfl⟩
      exact Set.mem_of_eq_of_mem (dl d _) (sum_mem fun k m => W.smul_mem _ (w.1.lg k (dm k (d.2 m)) _ w.2)))) fun a b o => Subtype.ext (Subtype.ext (congrArg Subtype.val o :)))
    (fun d => ⟨fun n => ∑ k : d.1.support, d.1 k • ((p : ℂ_[p]) ^ n)⁻¹ • (⟨_, Finsupp.single_mem_supported _ 1 ((pow_mem ug.2.1 (p ^ n) _).1 (d.2 k.2))⟩ - ⟨_, Finsupp.single_mem_supported _ 1 (d.2 k.2)⟩), fun f => tendsto_subtype_rng.2 (by
      convert tendsto_finsetSum (Finset.univ (α := d.1.support)) fun k _ => (tendsto_log_conj_sub_bracket f.2 ms (dm k (d.2 k.2))).const_smul (d.1 k) using 2 with n
      · simp only [map_sum, map_smul, map_sub, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_sub, dl]
        simp [lw]
      · rw [show δ d = ∑ k : d.1.support, d.1 k • L k from (Finset.sum_coe_sort _ fun k => d.1 k • L k).symm, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, LinearMap.sum_apply, Submodule.coe_sum]
        exact Finset.sum_congr rfl fun k _ => by ext y; simp [eL s ms, eL k (dm k (d.2 k.2)), br, mul_sub])⟩)
    {f | ∀ d, (∀ i, δ d (F i) = 0) → δ d f = 0} {f | IsZeroExtendedHom U f.1} (fun _ => .rfl) (fun i d o => Subtype.ext ((dl d _).trans (eL s ms _ ▸ (hF d o).1 i))) (fun f h d o => Subtype.ext ((dl d f).trans ((hF d o).2.1 _ h))) hs
    e⁻¹ T (fun A => by simp [T, smul_sub]) d₀ fun f o => Subtype.ext (funext fun y => by
      have := congrFun (hb _ o) y
      have k := h₀ _ (hs f o)
      simp [T, eL s ms, h₀ f o, br] at this k ⊢
      rw [k]; field_simp; linear_combination -this)
  refine ⟨d.1, fun k o => Subgroup.mem_sup_left (d.2 o), fun l o => ((dl d ⟨l, fd_hg cr o⟩).symm.trans (congrArg _ (h1 _ o))).trans (h₀ _ o), m, fun t ht xt1 a dg ha c hc c' ac y hy =>
    PowerSeries.X_pow_dvd_iff.2 fun j l => Polynomial.ext fun u => PowerSeries.ext fun i => (ac i u j y).trans ?_⟩
  let r := fdR ((⁅U, U⁆ : Subgroup Y.Q) : Set Y.Q)
  have rm f y (o : y ∈ ⁅U, U⁆) : r f y = f y := Set.indicator_of_mem o f
  have rx {f g : Y.Q → ℂ_[p]} (o : ∀ y ∈ ⁅U, U⁆, f y = g y) : r f = r g := Set.indicator_congr o
  have rl d (v : fdG Y) f (h : ∀ k ∈ d.support, k ∈ fdM Y) (o : r f = v.1) : (Finsupp.linearCombination ℂ_[p] L d v).1 = r (lw d f) := by rw [linearCombination_log_apply eL h, ← o, fd_rw cr h]
  have q (j : ℕ) : ∀ (v : fdG Y) f, r f = v.1 → ((T ^ j) (δ d) v).1 = r (ad (.single s e⁻¹) d.1 0 1 j f) := by
    induction j with
    | zero => exact fun v f => rl d.1 v f fun k m => dm k (d.2 m)
    | succ j ih =>
      intro v f o
      rw [pow_succ', ad, Function.iterate_succ_apply', Pi.add_apply, map_add, sub_zero, one_smul]
      rw [ad, sub_zero] at ih
      exact congrArg₂ (· + ·) (fd_rel (fun v f o => by simpa using rl (.single s e⁻¹) v f (by simpa [e0] using show s ∈ fdM Y from ms) o) ih v f o) (ih v f o)
  obtain ⟨W, w, mW⟩ := mem_derivedGroup_functions_of (coeff_planeCocycle_polynomial ht cr.1 (exists_characteristic_le_of_isProPSurfaceGroup (C.proP_surfaceGroup Y) Y.sf) hc i u j)
  refine (rm _ _ (U.map_subtype_commutator.le (Subgroup.mem_map_of_mem U.subtype hy))).symm.trans ((congrFun ((q (m + 1) ⟨_, _, w.r (apply_mem_commutator_iff cr), _, mW, rfl⟩ _ rfl).symm.trans (congrArg Subtype.val (h2 _ fun b o => Subtype.ext ?_))) y).trans (by simp))
  have bm k m := dm k (b.2 m)
  refine (rl b.1 _ _ bm rfl).trans ((rx (tr p Y D U x b.1 n a ug.1 dm cr hx b.2 dg ha (fun c hc i u j l y hy => ?_) t ht xt1 c hc i u j l)).trans (map_zero r))
  refine (rm _ y hy).symm.trans (congrFun ((fd_rw cr bm _).symm.trans ((hF b o).2.2 (fun n => {v | ∃ c ∈ PlaneCocycles (PlaneCharacter x a (1 : U →* ℂ_[p])), ∃ i u, ∃ j < n, v = r (xt i u j c)}) (by simp) ?_ ?_ _ ⟨c, hc, i, u, j, l, rfl⟩)) y)
  · rintro - _ ⟨c, hc, i, u, j, -, rfl⟩
    obtain ⟨a1, a2, a3⟩ := (one p Y U x a cr hx ha c hc).1 i u j
    exact ⟨⟨_, _, a1, Set.indicator_eq_self.2 fun y o => by_contra fun z => o (extendByZero_apply_of_not_mem₂ _ _ _ z), rfl⟩, fun y s z t => by rw [rm _ _ (mul_mem s t), rm _ y s, rm _ z t, a2 y s z t], _, a3⟩
  · rintro n _ ⟨c, hc, i, u, j, l, rfl⟩ I _ β z o
    obtain ⟨c', hc', k⟩ := (one p Y U x a cr hx ha c hc).2 I β z o
    simp only [r, log_restrict_comm (apply_mem_commutator_iff cr) (fd_in Y _), ← map_smul, ← map_sum]
    cases j with
    | zero => exact .inl ((rx fun y o => by simpa using k i u 0 y o).trans (map_zero r))
    | succ j => exact .inr ⟨c', hc', i, u, j, by omega, rx fun y o => by simpa using k i u (j + 1) y o⟩
theorem fd_of : LogarithmsOnPolynomialFunctions → CocyclesFromFoxValues → OneRootOnLine → ExistsWeightOneDerivation := fun _ _ _ => fd_holds
end ProPGrothendieck.SO.F
