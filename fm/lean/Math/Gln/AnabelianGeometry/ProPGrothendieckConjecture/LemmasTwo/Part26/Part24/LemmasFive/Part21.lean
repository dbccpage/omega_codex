import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.FreeActionCyclic

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter Topology
open AbsoluteGrothendieck.L0 (Qb)
theorem v4_fp {F : Type} [Field F] (σ : RingAut F) {b : F} (h : σ b = b) (k : ℕ) : (σ ^ k) b = b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, RingAut.mul_apply, h, ih]
variable {p : ℕ} [Fact p.Prime] (X : Fr p)
theorem v4_ord {N : Subfield X.T.KK} {θ : RingAut X.T.KK} {c : MulAut X.P} (ac : X.ActsWithOrderPrimeToP N θ c) {O : Set X.P} (oO : IsOpen O) (h1 : (1 : X.P) ∈ O) : ∃ m, ¬ p ∣ m ∧ ∀ d, d⁻¹ * (c ^ m) d ∈ O := by
  classical
  obtain ⟨B, hB⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (oO.isClosed_compl.isCompact) (fun a : X.T.KK => {d : X.P | X.T.af d a = a}) (fun a => (X.isLocallyConstant_tower_action a).isClosed_fiber a) (by
    refine Set.eq_empty_iff_forall_notMem.2 fun d hd => hd.1 ?_
    have : d = 1 := X.T.inj (RingEquiv.ext fun a => by rw [map_one]; exact Set.mem_iInter.1 hd.2 a)
    rw [this]
    exact h1)
  have fs : ∀ S : Finset X.T.KK, ∃ m, ¬ p ∣ m ∧ ∀ b ∈ S, (θ ^ m) b = b := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, fun h => (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 h), fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert a S _ ih =>
      obtain ⟨m, pm, hm⟩ := ih
      obtain ⟨m', pm', hm'⟩ := ac.2.2.2 a
      refine ⟨m * m', fun h => ((Fact.out : p.Prime).dvd_mul.1 h).elim pm pm', fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [mul_comm, pow_mul]
        exact v4_fp _ hm' _
      · rw [pow_mul]
        exact v4_fp _ (hm b hb) _
  obtain ⟨m, pm, hm⟩ := fs (B.biUnion fun a => (X.isLocallyConstant_tower_action a).range_finite.toFinset)
  have rel : ∀ (m : ℕ) d, θ ^ m * X.T.af d = X.T.af ((c ^ m) d) * θ ^ m := fun m => by
    induction m with
    | zero => intro d; simp
    | succ m ih =>
      intro d
      rw [pow_succ' θ, mul_assoc, ih, ← mul_assoc, ac.2.2.1, mul_assoc, pow_succ' c, MulAut.mul_apply]
  refine ⟨m, pm, fun d => by_contra fun nd => ?_⟩
  have : d⁻¹ * (c ^ m) d ∈ Oᶜ ∩ ⋂ a ∈ B, {d : X.P | X.T.af d a = a} := ⟨nd, Set.mem_iInter₂.2 fun a ha => by
    show X.T.af (d⁻¹ * (c ^ m) d) a = a
    have e1 : (θ ^ m) a = a := hm a (Finset.mem_biUnion.2 ⟨a, ha, (Set.Finite.mem_toFinset _).2 ⟨1, by simp⟩⟩)
    have e2 : (θ ^ m) (X.T.af d a) = X.T.af d a := hm _ (Finset.mem_biUnion.2 ⟨a, ha, (Set.Finite.mem_toFinset _).2 ⟨d, rfl⟩⟩)
    have e3 := congrArg (fun f : RingAut X.T.KK => f a) (rel m d)
    simp only [RingAut.mul_apply, e1, e2] at e3
    rw [map_mul, RingAut.mul_apply, ← e3, ← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply]⟩
  rw [hB] at this
  exact this
theorem isClosed_decompositionSubgroup₄ : IsClosed (X.towerDecompositionSubgroup : Set X.P) := by
  have : (X.towerDecompositionSubgroup : Set X.P) = ⋂ a, {d | X.v (X.T.af d a) = X.v a} := by
    ext d
    rw [Set.mem_iInter]
    rfl
  rw [this]
  exact isClosed_iInter fun a => ((X.isLocallyConstant_tower_action a).comp X.v).isClosed_fiber _
theorem conj_mem_inertia_of_mem_decomposition₂ {u t : X.P} (hu : u ∈ X.DecompositionSet₂ X.v) (ht : t ∈ X.TowerInertiaSet X.v) : u * t * u⁻¹ ∈ X.TowerInertiaSet X.v := fun a ha => by
  have e : X.T.af (u * t * u⁻¹) a - a = X.T.af u (X.T.af t (X.T.af u⁻¹ a) - X.T.af u⁻¹ a) := by
    rw [map_sub, X.af_apply_af_inv, map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply]
  rw [e, hu]
  exact ht _ ((X.towerDecompositionSubgroup.inv_mem hu a).le.trans ha)
theorem towerValuation_sub_le_max (x y : X.T.KK) : X.v (x - y) ≤ max (X.v x) (X.v y) := by
  have := X.gd.1 x (-y)
  rwa [X.v.map_neg, ← sub_eq_add_neg] at this
omit [Fact p.Prime] in
theorem homClass_conjNormal_eq_of_mul_inv_mem {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {W : Subgroup P} [W.Normal] {E : W → ℤ_[p]} (hE : E ∈ HomClassModule p) {g g' : P} (h : g * g'⁻¹ ∈ W) (d : W) :
    E (MulAut.conjNormal g d) = E (MulAut.conjNormal g' d) := by
  rw [← Hm_inner_invariant hE ⟨_, h⟩ (MulAut.conjNormal g' d)]
  exact congrArg E (Subtype.ext (by simp [mul_assoc]))
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
