import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CharacterDisc.ContinuousCoefficients

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {l : Q → ℂ_[p]} {c : Q → ℂ_[p]⟦X⟧} {κ : MulAut Q}
variable (l) in
def formalCocycleSubmodule : Submodule ℂ_[p]⟦X⟧ (Q → ℂ_[p]⟦X⟧) where
  carrier := {c | IsFormalCocycle l c}
  zero_mem' := ⟨fun _ => continuous_const, by simp⟩
  add_mem' a b := ⟨fun k => ((a.1 k).add (b.1 k)).congr fun _ => (map_add _ _ _).symm, fun u v => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  smul_mem' f _ a := ⟨fun k => by
    simp only [Pi.smul_apply, smul_eq_mul, coeff_mul]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (a.1 _), fun u v => by simp only [Pi.smul_apply, smul_eq_mul, a.2]; ring⟩
theorem t7_ad (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (a b : Q) : l (a * b) = l a + l b := by simpa using (z.2.2.2 a trivial b trivial).2
theorem t7_d (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : ex ∘ l - 1 ∈ formalCocycleSubmodule l := ⟨fun k => by
    have : Continuous l := continuousOn_univ.1 z.2.1
    simp only [Pi.sub_apply, Function.comp_apply, Pi.one_apply, map_sub, coeff_expSeries₂]
    fun_prop, fun u v => by simp only [Pi.sub_apply, Function.comp_apply, Pi.one_apply, t7_ad z, expSeries_add₂]; ring⟩
theorem t7_c0 (m : c ∈ formalCocycleSubmodule l) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 fun a => coeff 0 (c a) := ⟨continuousOn_const, (m.1 0).continuousOn, rfl, fun a _ b _ => ⟨by simp, by
  have := coeff_expSeries₂ (l a) 0
  simp only [m.2 a b, coeff_zero_eq_constantCoeff, map_add, map_mul] at this ⊢
  simp [this]⟩⟩
theorem t7_inj {T : Type} (γ : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] T → ℂ_[p]⟦X⟧) (h : ∀ c ∈ formalCocycleSubmodule l, γ c = 0 → ∀ a, coeff 0 (c a) = 0) : ∀ c ∈ formalCocycleSubmodule l, γ c = 0 → c = 0 := by
  suffices ∀ k, ∀ c ∈ formalCocycleSubmodule l, γ c = 0 → ∀ a, coeff k (c a) = 0 from fun c m o => funext fun a => PowerSeries.ext fun k => this k c m o a
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    intro c m o a
    have e : ∀ a, c a = X * PowerSeries.mk fun k => coeff (k + 1) (c a) := fun a => by simpa only [h c m o a, map_zero, add_zero] using t7_sh (c a)
    simpa only [coeff_mk] using ih (fun a => PowerSeries.mk fun k => coeff (k + 1) (c a)) ⟨fun k => by simpa only [coeff_mk] using m.1 _, fun u v => mul_left_cancel₀ X_ne_zero (by
      rw [mul_add, mul_left_comm, ← e, ← e, ← e, m.2])⟩ ((smul_eq_zero.1 (by rw [← map_smul, ← o]; exact congrArg γ (funext e).symm)).resolve_left X_ne_zero) a
theorem comp_mem_formalCocycleSubmodule (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (t : IsTrivialOnHoms p ⊤ κ) (m : c ∈ formalCocycleSubmodule l) : c ∘ κ ∈ formalCocycleSubmodule l := ⟨fun k => (m.1 k).comp t.1, fun a b => by simp only [Function.comp_apply, map_mul, m.2, t.2 l z a trivial]⟩
theorem exp_sub_one_comp_of_isTrivialOnHoms (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (t : IsTrivialOnHoms p ⊤ κ) : (ex ∘ l - 1) ∘ κ = ex ∘ l - 1 := funext fun a => by simp [t.2 l z a trivial]
variable {h r : ℕ} (x : Ix h → Q) (i : Ix h) (e : Fin r → Ix h)
variable (l) in
def formalClassCoordinates₂ : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Fin r → ℂ_[p]⟦X⟧ where
  toFun c j := symplecticIndexSign (e j) * ((ex (l (x i)) - 1) * c (x (e j).swap) - c (x i) * (ex (l (x (e j).swap)) - 1))
  map_add' _ _ := funext fun _ => by simp only [Pi.add_apply]; ring
  map_smul' _ _ := funext fun _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
end
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {h r : ℕ} {x : Ix h → Y.Q} {i : Ix h} {e : Fin r → Ix h} {l : Y.Q → ℂ_[p]} {c : Y.Q → ℂ_[p]⟦X⟧} {κ : MulAut Y.Q} (hs : Y.IsSurfaceSystemOf ⊤ x) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l)
include hs
theorem formalCocycle_eq_zero_of_generators₂ (m : c ∈ formalCocycleSubmodule l) (o : ∀ j, c (x j) = 0) : c = 0 :=
  t7_inj (LinearMap.funLeft _ _ x) (fun c m o a => twisted_cocycle_eqOn_of_comp_eq hs (t7_c0 m) (cocycle_one_zero ⊤) (funext fun j => by simpa using congrArg (coeff 0) (congrFun o j)) trivial) c m (funext o)
include z
theorem symplectic_exp_sub_one_formalCocycle_eq_zero (m : c ∈ formalCocycleSubmodule l) : sy (ex ∘ l ∘ x - 1) (c ∘ x) = 0 := by
  obtain ⟨-, y, hx, hy⟩ := hs
  let F : (⊤ : Subgroup Y.Q) →* kzG ℂ_[p]⟦X⟧ := MonoidHom.mk' (fun a => ⟨⟨ex (l a), ex (-l a), (mul_comm _ _).trans (expSeries_neg_mul _), expSeries_neg_mul _⟩, c a⟩) fun a b =>
    kzG.ext (Units.ext ((congrArg ex (t7_ad z a b)).trans (expSeries_add₂ _ _))) (m.2 a b)
  refine (rel_c_eq_sy (F ∘ y) _ _ (fun i => by simp [F, hx]) (fun i => by simp [F, hx])).symm.trans ?_
  have := map_surface_relator₃ F (y ∘ .inl) (y ∘ .inr)
  rw [hy.2.1, map_one] at this
  exact congrArg kzG.c this.symm
theorem t7_F (en : EnumeratesComplementOfPair₂ i e) (n : l (x i) ≠ 0) (t : IsTrivialOnHoms p ⊤ κ) (K : Ix h → Y.Q → ℂ_[p]⟦X⟧) (k : ∀ j, K j ∈ formalCocycleSubmodule l) (v : ∀ j a, K j (x a) = kv i j (ex ∘ l ∘ x - 1) a) :
    t7F (LinearMap.funLeft _ _ κ) (formalCocycleSubmodule l) (ex ∘ l - 1) (formalClassCoordinates₂ l x i e) (Fintype.linearCombination _ (K ∘ e)) ((ex (l (x i)) - 1) ^ 2) := by
  have lz : ∀ w, Fintype.linearCombination ℂ_[p]⟦X⟧ (K ∘ e) w ∈ formalCocycleSubmodule l := fun w => by
    rw [Fintype.linearCombination_apply]; exact sum_mem fun j _ => (formalCocycleSubmodule l).smul_mem _ (k _)
  refine ⟨pow_ne_zero _ (sub_ne_zero.2 fun o => n (expSeries_injective (o.trans expSeries_zero₃.symm))), t7_d z, lz, funext fun j => by simp [formalClassCoordinates₂, mul_comm], fun w => ?_,
    fun c m => ⟨(ex (l (x i)) - 1) * c (x i), ?_⟩, fun c m => comp_mem_formalCocycleSubmodule z t m, exp_sub_one_comp_of_isTrivialOnHoms z t⟩
  · ext1 j
    rw [Fintype.linearCombination_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single j (fun a _ o => ?_) (by simp)]
    all_goals simp only [map_smul, formalClassCoordinates₂, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Function.comp_apply, v, kv_swap_eq_ite_sub_ite, koszulVector_apply_self_eq_zero ((en.2 _).1 ⟨_, rfl⟩).2, if_neg ((en.2 _).1 ⟨j, rfl⟩).1, en.1.eq_iff]
    · simp only [Pi.sub_apply, Function.comp_apply, Pi.one_apply, if_true]
      linear_combination (ex (l (x i)) - 1) ^ 2 * w j * symplecticSign_mul_self (R := ℂ_[p]⟦X⟧) (e j)
    · simp [o.symm]
  · refine sub_eq_zero.1 (formalCocycle_eq_zero_of_generators₂ hs (sub_mem ((formalCocycleSubmodule l).smul_mem _ m) (add_mem (lz _) ((formalCocycleSubmodule l).smul_mem _ (t7_d z)))) fun a => ?_)
    have := mul_eq_sum_koszulVector_of_symplectic_eq_zero i a (symplectic_exp_sub_one_formalCocycle_eq_zero hs z (sub_mem ((formalCocycleSubmodule l).smul_mem (ex (l (x i)) - 1) m) ((formalCocycleSubmodule l).smul_mem (c (x i)) (t7_d z))))
    rw [← Fintype.sum_of_injective e en.1 (fun k => formalClassCoordinates₂ l x i e c k * K (e k) (x a)) _ (fun k a => ?_) fun k => by rw [v]; rfl] at this
    · simp only [Fintype.linearCombination_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Function.comp_apply, Pi.one_apply] at this ⊢
      linear_combination this
    rw [en.2, not_and_or, not_not, not_not] at a
    rcases a with rfl | rfl
    · simp [kv]
    · simp [mul_comm]
end
end ProPGrothendieck.HyperbolicCurves
