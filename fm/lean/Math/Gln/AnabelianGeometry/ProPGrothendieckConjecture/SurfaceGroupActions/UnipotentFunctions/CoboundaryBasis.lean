import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.OpenSubgroupsFree

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.M (mkL mk_two mk_cm mk_cl mk_c0 mk_ne not_X_dvd_X_of_ne exists_eq_mul_of_prime_not_dvd mk_prime s3_X s3O cf)
theorem s1_rel : forallGeneratedTopologicalGroups fun p _ _ _ _ _ _ _ z => ∀ ch c, isUniversalCharacterWithDualCocycles (p := p) z ch c → ∀ v, ch v - 1 = ∑ k, X k * c k v := by
  intro p _ V σ _ _ _ _ _ _ _ _ _ z hP h ch c u
  refine mem_closed_submonoid_of_generators₂ hP h ⟨⟨{v | ch v - 1 = ∑ k, X k * c k v}, fun {x y} a b => ?_⟩, ?_⟩ (mk_cl (fun I => (u.2.1 I).1.sub continuous_const) fun I => ?_) fun i => ?_
  · simp only [Set.mem_ofPred_eq, (u.2.2 _).1, mul_add, Finset.sum_add_distrib, mul_left_comm _ (ch x), ← Finset.mul_sum, map_mul] at a b ⊢
    linear_combination a + ch x * b
  · have : ∀ k, c k 1 = 0 := fun k => by simpa using (u.2.2 k).1 1 1
    simp [this]
  · show Continuous fun v => coeff I (∑ k, X k * c k v)
    simp only [map_sum]
    exact continuous_finsetSum _ fun k _ => mk_cm (a := fun _ => X k) (fun _ => continuous_const) (fun I => ((u.2.2 k).2.1 I).1) I
  · show _ = _
    simp [u.1, (u.2.2 _).2.2]
theorem scalarModuloCoboundaries_holds : scalarModuloCoboundariesStatement := by
  intro p _ V σ _ _ _ _ _ _ _ _ _ z hP h ch c T u iv
  have := NoZeroDivisors.to_isCancelMulZero (PS p σ)
  have d : ∀ i, ch (z i) - 1 = X i := fun i => by rw [u.1, add_sub_cancel_left]
  have t := fun i => mk_two T iv ch u.2.1 (y := z i) (by rw [u.1]; simpa using mk_ne i) (c := (X i : PS p σ) • c i) (fun x y => by simp only [Pi.smul_apply, smul_eq_mul, (u.2.2 i).1]; ring)
    fun I => ⟨mk_cm (a := fun _ => X i) (fun _ => continuous_const) (fun I => ((u.2.2 i).2.1 I).1) I, fun v =>
      ⟨mul_mem (s3_X i) (show c i v ∈ s3O p σ from fun J => ((u.2.2 i).2.1 J).2 v) I, mk_c0 (by simp)⟩⟩
  have z0 := (t (Classical.arbitrary σ)).1
  have r : ∀ v, ∑ k, X k * cf T (c k) v = 0 := fun v => by
    have e : ∑ k, (X k : PS p σ) • c k = ch - 1 := funext fun v => by simpa using (s1_rel p V σ z hP h ch c u v).symm
    have o : mkL T (1 : V → PS p σ) = 0 := funext fun v => funext fun I => by
      show T (fun _ => (1 : PS p σ) I) v = 0
      rw [show (fun _ => (1 : PS p σ) I) = (1 : PS p σ) I • (ch · 0) from funext fun y => by simp [((u.2.1 0).2 y).2], map_smul, Pi.smul_apply, show T _ v = 0 from congrFun₂ z0 v 0, smul_zero]
    have := congrFun (congrArg (mkL T) e) v
    rw [map_sum, map_sub, o, show mkL T ch = 0 from z0] at this
    simpa using! this
  choose l β k using fun i => show ∃ l β : PS p σ, ∀ v, cf T (c i) v = l * c i v + (ch v - 1) * β by
    obtain ⟨s, l, m, s0, w⟩ := (t i).2
    replace w : ∀ v, s * X i * cf T (c i) v = l * X i * c i v + m * (ch v - 1) := fun v => by
      rw [mul_assoc, mul_assoc]; exact (congrArg (s * ·) (congrFun ((mkL T).map_smul (X i) (c i)) v)).symm.trans (w v)
    have s1 := mul_ne_zero s0 (mk_ne i)
    have a : ∀ k ≠ i, s * X i * cf T (c i) (z k) = m * X k := fun k n => by rw [w, d, (u.2.2 i).2.2, if_neg n, mul_zero, zero_add]
    obtain ⟨k, n⟩ := exists_ne i
    obtain ⟨β, rfl⟩ : ∃ β, m = s * X i * β := by
      by_cases q : ∃ j, j ≠ i ∧ j ≠ k
      · exact q.elim fun j q => exists_eq_mul_of_prime_not_dvd s1 (a k n) (a j q.1) (mk_prime k) (not_X_dvd_X_of_ne q.2)
      have := r (z k)
      rw [Fintype.sum_eq_add i k n.symm fun j b => (q ⟨j, b⟩).elim] at this
      obtain ⟨β, e⟩ := ((mk_prime k).2.2 _ _ ⟨_, (eq_neg_of_add_eq_zero_left this).trans (mul_neg _ _).symm⟩).resolve_left (not_X_dvd_X_of_ne n.symm)
      exact ⟨β, mul_right_cancel₀ (mk_ne k) (by rw [← a k n, e]; ring)⟩
    have b := w (z i)
    rw [d, (u.2.2 i).2.2, if_pos rfl] at b
    exact ⟨cf T (c i) (z i) - β * X i, β, fun v => mul_left_cancel₀ s1 (by linear_combination w v - c i v * b)⟩
  refine ⟨z0, -∑ j, X j * β j, β, fun i v => ?_⟩
  have := r (z i)
  simp only [k, d, (u.2.2 _).2.2, mul_add, Finset.sum_add_distrib, mul_left_comm _ (X i), ← Finset.mul_sum, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
  rw [k, show l i = -∑ j, X j * β j from mul_left_cancel₀ (mk_ne i) (by linear_combination this)]
end ProPGrothendieck.SurfaceGroupOuterActions.K
