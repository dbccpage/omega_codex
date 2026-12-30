import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.EulerProduct
import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.Bump

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Jacquet
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsRapid IsBruhat hat power norm_power continuous_power)
open scoped Classical
variable {E : Type} [Field E] [NumberField E]
variable {n : ℕ} {S V : Finset (Place E)} {α : Place E → Fin n → ℂ} {F G : Mat n n E → ℂ} {f : GA n E → ℂ} {z : ℂ} {v w : Place E}
  {φ : RealMat n n E → ℂ} {ι : Type}

def Avoids (v : Place E) (F : Mat n n E → ℂ) : Prop := ∀ X, ev v X.det = 0 → F X = 0

def Mix (v : Place E) (F G : Mat n n E → ℂ) : Prop := ∃ (ι : Type) (T : Finset ι) (c : ι → ℂ) (k h : ι → GL (Fin n) _),
  G = fun X => ∑ i ∈ T, c i * F ((matrixAt v (k i)).1 * X * (matrixAt v (h i)).1)

structure IsCut (φ : RealMat n n E → ℂ) (S V : Finset (Place E)) (F : Mat n n E → ℂ) : Prop extends IsProduct φ F where
  usual : IsUsual S F
  dual : IsUsual S (tilde F)
  avoids : ∀ v ∈ V, Avoids v F ∧ Avoids v (tilde F)

theorem tilde_sum (T : Finset ι) (c : ι → ℂ) {F : ι → Mat n n E → ℂ} (r : ∀ i, IsRapid (F i)) (ξ) :
    tilde (fun X => ∑ i ∈ T, c i * F i X) ξ = ∑ i ∈ T, c i * tilde (F i) ξ := by
  simp only [tilde_eq, transform, Finset.sum_mul, mul_assoc, ← integral_const_mul]
  exact integral_finsetSum _ fun i _ => (Rapid.rapid_mul_additive_character (r i) _).integrable.const_mul _

theorem map_arch_coe (g : GA n E) : g.1.map arch = (compArch g).1 := rfl
theorem map_ev_coe (g : GA n E) : g.1.map (ev v) = (comp v g).1 := rfl

namespace Mix

protected theorem tilde (r : IsRapid F) : Mix v F G → Mix v (tilde F) (tilde G) := by
  rintro ⟨ι, T, c, k, h, rfl⟩
  refine ⟨ι, T, fun i => c i * (power (-n) (matrixAt v (k i)) * power (-n) (matrixAt v (h i))), (dual <| k ·), (dual <| h ·), funext fun ξ => ?_⟩
  rw [tilde_sum _ _ fun _ => r.slide _ _]
  exact Finset.sum_congr rfl fun i _ => by rw [tilde_slide, dual_matrixAt, dual_matrixAt, ← mul_assoc]

theorem avoids (a : Avoids w F) : Mix v F G → Avoids w G := by
  rintro ⟨ι, T, c, k, h, rfl⟩ X z
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (a _ (by simp only [det_mul, map_mul, z, mul_zero, zero_mul]))

theorem bruhat (b : IsBruhat F) : Mix v F G → IsBruhat G := by
  rintro ⟨ι, T, c, k, h, rfl⟩
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ IsBruhat (fun _ _ => Bruhat.add) Bruhat.zero fun i _ => Bruhat.const_mul (b.slide ..) _

theorem real (k h : GL (Fin n) _) (X : Mat n n E) : ((matrixAt v k).1 * X * (matrixAt v h).1).map arch = X.map arch := by
  rw [Matrix.map_mul, Matrix.map_mul, map_arch_coe, map_arch_coe]; simp

theorem finite (k h : GA n E) (w) (X : Mat n n E) : (k.1 * X * h.1).map (ev w) = (comp w k).1 * X.map (ev w) * (comp w h).1 := by
  rw [Matrix.map_mul, Matrix.map_mul, map_ev_coe, map_ev_coe]

theorem product (m : Mix v F G) (u : IsProduct φ F) : IsProduct φ G := by
  refine ⟨m.bruhat u.1, ?_⟩
  obtain ⟨ι, T, c, k, h, rfl⟩ := m
  obtain ⟨b, e⟩ := u.product
  refine ⟨fun x => ∑ i ∈ T, c i * b fun w => (comp w (matrixAt v (k i))).1 * x w * (comp w (matrixAt v (h i))).1, fun X => ?_⟩
  simp only [e, finite, realMat_congr (real _ _ _), Finset.mul_sum, mul_left_comm]

theorem usual (m : Mix v F G) (u : IsUsual S F) (o : v ∈ S) : IsUsual S G := by
  obtain ⟨ι, T, c, k, h, rfl⟩ := m
  have whole (i) (X : Mat n n E) : Whole S ((matrixAt v (k i)).1 * X * (matrixAt v (h i)).1) ↔ Whole S X := forall₂_congr fun w out => by
    simp only [← map_apply (f := ev w), finite, comp_matrixAt_ne (ne_of_mem_of_not_mem o out).symm, Units.val_one, one_mul, mul_one]
  refine ⟨fun z => ?_, fun p q r e => Finset.sum_congr rfl fun i _ => congrArg _ ?_⟩
  · obtain ⟨i, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
    exact (whole ..).1 (u.whole (right_ne_zero_of_mul z))
  · exact u.congr ((whole ..).2 p) ((whole ..).2 q) (by rwa [real, real]) fun w m => by rw [finite, finite, e w m]

theorem isCut (m : Mix v F G) (u : IsCut φ S V F) (o : v ∈ S) : IsCut φ S V G :=
  have t := m.tilde u.bruhat.rapid
  ⟨m.product u.1, m.usual u.2 o, t.usual u.3 o, fun w i => (u.avoids w i).imp m.avoids t.avoids⟩

end Mix

variable (n v) in
theorem exists_tamagawa [NeZero n] : ∃ (ι : Type) (T : Finset ι) (c : ι → ℂ) (h : ι → GL (Fin n) (v.adicCompletion E)), 
    ∀ A : Matrix (Fin n) (Fin n) (v.adicCompletion E),
    ∑ i ∈ T, c i * (if ∀ j k, ‖(A * (h i).1) j k‖ ≤ 1 then 1 else 0) = if (∀ j k, ‖A j k‖ ≤ 1) ∧ ‖A.det‖ = 1 then 1 else 0 := by
  obtain ⟨ι, T, c, h, e, -⟩ := (inverts_factor (n := n) v 0 0).sum
  refine ⟨ι, T, c, fun i => (h i)⁻¹, fun A => ?_⟩
  have o : IsClopen {A : Matrix (Fin n) (Fin n) (v.adicCompletion E) | ∀ j k, ‖A j k‖ ≤ 1} := by
    simp only [Set.ofPred_forall, ← mem_closedBall_zero_iff]
    exact isClopen_iInter_of_finite fun j => isClopen_iInter_of_finite fun k =>
      (IsUltrametricDist.isClopen_closedBall 0 one_ne_zero).preimage (continuous_id.matrix_elem j k)
  have d : IsClopen {A : Matrix (Fin n) (Fin n) (v.adicCompletion E) | ‖A.det‖ = 1} := by
    simp only [← mem_sphere_zero_iff_norm]
    exact (IsUltrametricDist.isClopen_sphere 0 one_ne_zero).preimage continuous_id.matrix_det
  have step {P : Matrix (Fin n) (Fin n) (v.adicCompletion E) → Prop} [DecidablePred P] (o : IsClopen {A | P A}) :
      Continuous fun A => if P A then (1 : ℂ) else 0 := .if (by simp [o.frontier_eq]) continuous_const continuous_const
  refine (isClosed_eq (continuous_finsetSum T fun i _ => ((step o).comp' (continuous_mul_const (h i)⁻¹.1)).const_mul (c i))
    (step (P := fun A => (∀ j k, ‖A j k‖ ≤ 1) ∧ ‖A.det‖ = 1) (o.inter d))).mem_of_tendsto (x := A) (b := 𝓝[≠] (0 : v.adicCompletion E))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (f := fun t : v.adicCompletion E => A - t • 1) (by fun_prop) 0 A (by simp))) ?_
  filter_upwards [nhdsNE_le_cofinite _ A.finite_spectrum.compl_mem_cofinite] with t m
  obtain ⟨g, same⟩ := (spectrum.notMem_iff.1 m).neg
  rw [neg_sub, Algebra.algebraMap_eq_smul_one] at same
  simp only [← same, ← exists_compact_iff, Units.val_inj, exists_eq_right]
  convert! e g

def cutAt (v : Place E) (F : Mat n n E → ℂ) (X : Mat n n E) : ℂ := if ‖ev v X.det‖ = 1 then F X else 0

theorem avoids_cutAt : Avoids v (cutAt v F) := fun X z => by simp [cutAt, z]

theorem exists_cutAt [NeZero n] (u : IsUsual S F) (o : v ∉ S) :
    ∃ (ι : Type) (T : Finset ι) (c : ι → ℂ) (h : ι → GL (Fin n) _), cutAt v F = fun X => ∑ i ∈ T, c i * F (X * (matrixAt v (h i)).1) := by
  obtain ⟨ι, T, c, h, e⟩ := exists_tamagawa n v
  refine ⟨ι, T, c, h, funext fun X => ?_⟩
  have (h : GL (Fin n) _) : F (X * (matrixAt v h).1) = (if ∀ j k, ‖(X.map (ev v) * h.1) j k‖ ≤ 1 then 1 else 0) * F ((1 - adeleAt v 1) • X) := by
    split_ifs with k
    · rw [one_mul]
      refine u.eq_of (fun i j => by rw [arch_mul]; simp) fun w => ?_
      simp only [ev_mul]
      obtain rfl | ne := eq_or_ne w v
      exacts [.inr ⟨o, iff_of_true (by rwa [comp_matrixAt]) (by simp)⟩, .inl (by simp [ne])]
    · rw [zero_mul]
      exact not_not.1 fun z => k (by simpa only [ev_mul, comp_matrixAt] using u.whole z v o)
  have one := this 1
  simp only [map_one, Units.val_one, mul_one] at one
  simp only [this, ← mul_assoc, ← Finset.sum_mul, e, cutAt, one, RingHom.map_det, RingHom.mapMatrix_apply, ite_and]
  split_ifs <;> simp

theorem mix_cutAt [NeZero n] (u : IsUsual S F) (o : v ∉ S) : Mix v F (cutAt v F) := by
  obtain ⟨ι, T, c, h, e⟩ := exists_cutAt u o
  exact ⟨ι, T, c, 1, h, by simpa using e⟩

variable (two : 2 ≤ n)
include two

theorem op_cutAt (c : IsForm S α f) (b : IsBruhat F) (u : IsUsual S F) (o : v ∉ S) (z g) : op (cutAt v F) z f g = factor v (α v) z * op F z f g := by
  have : NeZero n := .of_gt two
  have d := (mix_cutAt u o).bruhat b
  refine congrFun (eq_of_large (σ := n) (differentiable_op d c.1 g) ((differentiable_factor _ _).fun_mul (differentiable_op b c.1 g)) fun z l => ?_) z
  have := integral_factor c b.rapid u l o .univ (by simp) g
  rw [Set.inter_univ, Measure.restrict_univ, ← integral_indicator (measurableSet_compact v)] at this
  rw [op_eq two d c.1 l, op_eq two b c.1 l, ← this]
  refine congrArg _ (funext fun x => ?_)
  by_cases e : F x.1 = 0
  · simp [cutAt, Set.indicator, e]
  · simp only [cutAt, Set.indicator, Set.mem_preimage, SetLike.mem_coe, mem_compact_iff]
    simp [u.whole e v o]

theorem op_sum_left (c : IsCusp f) (b : IsBruhat F) (l : n < z.re) (T : Finset ι) (a : ι → ℂ) (k : ι → GL (Fin n) _) (g) :
    op (fun X => ∑ i ∈ T, a i * F ((matrixAt v (k i)).1 * X)) z f g = ∑ i ∈ T, a i * (power (-z) (matrixAt v (k i)) * op F z f (g * (matrixAt v (k i))⁻¹)) := by
  have : NeZero n := .of_gt two
  rw [op_eq two (Mix.bruhat (v := v) b ⟨ι, T, a, k, 1, by simp⟩) c l]
  simp only [← op_left two b c, op_eq two (bruhat_left b _) c l, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (c.integrable (integrable_power (b.rapid.left _) l) (measurable_const_mul g)).const_mul _]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm]

theorem IsCut.step (u : IsCut φ S V F) (o : v ∉ S) : ∃ G, IsCut φ (insert v S) (insert v V) G ∧
    ∀ α f, IsForm S α f → ∀ z g, op G z f g = factor v (α v) z * factor v (α⁻¹ v) (n - z) * op F z f g := by
  have : NeZero n := .of_gt two
  have b := u.bruhat
  obtain ⟨κ, U, d, h, right⟩ := exists_cutAt u.usual o
  obtain ⟨ι, T, c, k, left⟩ := exists_cutAt u.dual.transpose o
  let Λ (F : Mat n n E → ℂ) (X : Mat n n E) := ∑ i ∈ T, c i * power n (matrixAt v (k i)⁻¹) * F ((matrixAt v (k i)⁻¹).1 * X)
  have mix (F) : Mix v F (Λ F) := ⟨ι, T, _, fun i => (k i)⁻¹, 1, by simp only [Pi.one_apply, map_one, Units.val_one, mul_one]; rfl⟩
  have e : tilde (Λ F) = cutAt v (tilde F) := funext fun X => by
    have := congrFun left Xᵀ
    simp only [cutAt, det_transpose, transpose_mul, transpose_transpose] at this
    rw [cutAt, this, tilde_sum _ _ fun _ => b.rapid.left _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tilde_left, mul_assoc, ← mul_assoc (power ..), ← power_add, add_neg_cancel, power_zero, one_mul, coe_dual, map_inv, inv_inv]
  have cut := (mix _).isCut ((mix_cutAt u.usual o).isCut ⟨u.1, u.2.mono (S.subset_insert v), u.3.mono (S.subset_insert v), u.4⟩ (by simp)) (by simp)
  refine ⟨_, ⟨cut.1, cut.2, cut.3, (Finset.forall_mem_insert ..).2 ⟨⟨(mix _).avoids avoids_cutAt, ?_⟩, cut.4⟩⟩, fun α f c z g => ?_⟩
  · refine (Mix.tilde (v := v) ((mix F).bruhat b).rapid ⟨_, U, d, 1, h, funext fun X => ?_⟩).avoids (e ▸ avoids_cutAt)
    simp only [Λ, right, Finset.mul_sum, Pi.one_apply, map_one, Units.val_one, one_mul, mul_left_comm _ (d _), Matrix.mul_assoc]
    exact Finset.sum_comm
  refine congrFun (eq_of_large (σ := n) (differentiable_op cut.bruhat c.1 g) (((differentiable_factor _ _).fun_mul
    ((differentiable_factor _ _).fun_comp (differentiable_fun_id.const_sub (n : ℂ)))).fun_mul (differentiable_op b c.1 g)) fun z l => ?_) z
  rw [mul_assoc, op_dual two b c.1, ← op_cutAt two c.dual (bruhat_tilde b) u.dual o, ← e, ← op_dual two ((mix F).bruhat b) c.1,
    op_sum_left two c.1 b l, op_sum_left two c.1 ((mix_cutAt u.usual o).bruhat b) l, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [op_cutAt two c b u.usual o]; ring

theorem IsCut.steps (u : IsCut φ S ∅ F) (d : ∀ v ∈ V, v ∉ S) : ∃ G, IsCut φ (V ∪ S) V G ∧
    ∀ α f, IsForm S α f → ∀ z g, op G z f g = (∏ v ∈ V, factor v (α v) z * factor v (α⁻¹ v) (n - z)) * op F z f g := by
  induction V using Finset.induction with
  | empty => exact ⟨F, by simpa⟩
  | insert v V o ih =>
    rw [Finset.forall_mem_insert] at d
    obtain ⟨G, u, p⟩ := ih d.2
    obtain ⟨H, u, q⟩ := u.step two (Finset.notMem_union.2 ⟨o, d.1⟩)
    exact ⟨H, by rwa [Finset.insert_union], fun α f c z g => by rw [q α f (c.mono Finset.subset_union_right), p α f c, Finset.prod_insert o, ← mul_assoc]⟩

end Grand.Jacquet
