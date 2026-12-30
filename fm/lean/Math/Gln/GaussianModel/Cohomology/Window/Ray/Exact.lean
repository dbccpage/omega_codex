import Gln.GaussianModel.Cohomology.Window.Ray.Algebra
import Gln.GaussianModel.Cohomology.Window.Ordinary
import Gln.GaussianModel.Cohomology.Classes.LineBundles.ProductWithSpace
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Regularity

noncomputable section
namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety Function TensorProduct Filter
open MvPolynomial (aeval)
variable {k : Type} [Field k] {X : Variety k} {Λ B σ : Type} [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] {S : X.System σ} {n : ℕ}

theorem Strand.pi [LinearOrder σ] {ι : Type} {C : ι → Type} [∀ i, AddCommGroup (C i)] {x : ∀ i, σ → C i →+ C i} {P : ∀ i, Finset σ → AddSubgroup (C i)} (h : ∀ i, Strand (x i) (P i)) :
    Strand (fun s => AddMonoidHom.piMap fun i => x i s) fun T => .pi .univ (P · T) := fun c hc z => by
  have q (c T i) := map_kos (x := fun s => AddMonoidHom.piMap fun i => x i s) (y := x i) (Pi.evalAddMonoidHom C i) (fun _ _ => rfl) c T
  choose b m e using fun i => h i (c · i) (fun T => hc T i trivial) fun T => (q c T i).symm.trans (congrFun (z T) i)
  exact ⟨fun T i => b i T, fun T i _ => m i T, fun T => funext fun i => (q (fun T i => b i T) T i).trans (e i T)⟩

theorem Strand.bot [LinearOrder σ] {C : Type} [AddCommGroup C] {x : σ → C →+ C} : Strand x fun _ => ⊥ := fun c hc _ => ⟨0, by simp, by simp_all [kos]⟩

variable (X) in
def actForms (V : WindowAlgebraModule k Λ B) : X.A ⊗[k] B →ₗ[k] X.A ⊗[k] V →ₗ[k] X.A ⊗[k] V := map₂ (LinearMap.mul k X.A) (LinearMap.restrictScalarsₗ k Λ V V k ∘ₗ V.act)

@[simp] theorem actForms_tmul (V : WindowAlgebraModule k Λ B) (a b c v) : actForms X V (a ⊗ₜ b) (c ⊗ₜ v) = (a * c) ⊗ₜ V.act b v := rfl

variable (X) in
abbrev _root_.GaussianCohomology.WindowAlgebraModule.withForms (V : WindowAlgebraModule k Λ B) : WindowAlgebraModule k k (X.A ⊗[k] B) :=
  ⟨X.A ⊗[k] V, actForms X V, fun v => v.inductionOn (by simp [Algebra.TensorProduct.one_def]) (by simp +contextual), fun a b v =>
    a.inductionOn (fun _ _ => b.inductionOn (fun _ _ => v.inductionOn (by simp [V.act_mul, mul_assoc, mul_left_comm]) (by simp +contextual)) (by simp +contextual [mul_add]))
      (by simp +contextual [add_mul])⟩

structure Spans (S : X.System σ) : Prop where
  veryAmple : X.VeryAmple S.deg
  span : Submodule.span k (.range S.val) = X.deg S.deg

namespace Spans
variable (H : Spans S) {m m' : ℤ} {g g' : X.G} {z z' : (X.prod X).A}
include H

theorem exists_poly (m : ℤ) : ∃ f : X.A →ₗ[k] MvPolynomial σ k, ∀ a, (f a).IsHomogeneous m.toNat ∧ (0 < m → a ∈ X.deg (m • S.deg) → aeval S.val (f a) = a) := by
  let π := (aeval S.val).toLinearMap ∘ₗ (MvPolynomial.homogeneousSubmodule σ k m.toNat).subtype
  obtain ⟨s, e⟩ := π.rangeRestrict.exists_rightInverse_of_surjective π.range_rangeRestrict
  obtain ⟨s, rfl⟩ := s.exists_extend
  refine ⟨Submodule.subtype _ ∘ₗ s, fun a => ⟨(s a).2, fun l h => congr(($e ⟨a, ?_⟩).1)⟩⟩
  lift m to ℕ using l.le
  rw [natCast_zsmul, H.1.deg_eq (by omega), ← H.2] at h
  rw [LinearMap.range_comp, Submodule.range_subtype, ← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  simpa [Submodule.map_span, ← Set.range_comp, comp_def] using h

def poly (m : ℤ) : X.A →ₗ[k] MvPolynomial σ k := (H.exists_poly m).choose

theorem homog (m a) : (H.poly m a).IsHomogeneous m.toNat := ((H.exists_poly m).choose_spec a).1
theorem aeval_poly {a} (l : 0 < m) (h : a ∈ X.deg (m • S.deg)) : aeval S.val (H.poly m a) = a := ((H.exists_poly m).choose_spec a).2 l h

theorem x_poly (l : 0 < m) {p : MvPolynomial σ k} (h : p.IsHomogeneous m.toNat) : (Ray.univ S n).x (H.poly m (aeval S.val p)) = (Ray.univ S n).x p := by
  obtain ⟨m, rfl⟩ := Int.eq_succ_of_zero_lt l
  rw [← sub_eq_zero, ← map_sub]
  exact Ray.eqn _ ((H.homog _ _).sub h) (by rw [map_sub, H.aeval_poly l (natCast_zsmul S.deg (m + 1) ▸ aeval_mem S h), sub_self])

def op (n : ℕ) (m : ℤ) : (X.prod X).A →+ X.A ⊗[k] Ray.Alg S n :=
  (((Ray.univ S n).x.toLinearMap ∘ₗ H.poly m).lTensor X.A ∘ₗ (TensorProduct.comm k X.A X.A).toLinearMap).toAddMonoidHom

theorem op_outer (a b) : H.op n m (outer a b) = b ⊗ₜ (Ray.univ S n).x (H.poly m a) := rfl

theorem op_mul (l : 0 < m) (l' : 0 < m') (h : z ∈ (X.prod X).deg (m • S.deg, g)) (h' : z' ∈ (X.prod X).deg (m' • S.deg, g')) :
    H.op n (m + m') (z * z') = H.op n m z * H.op n m' z' := by
  refine outer_induction h (fun a ha b _ => outer_induction h' (fun a' ha' b' _ => ?_) (by simp +contextual [mul_add])) (by simp +contextual [add_mul])
  rw [outer_mul, op_outer, op_outer, op_outer, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul,
    ← H.x_poly (p := H.poly m a * H.poly m' a') (add_pos l l') (Int.toNat_add l.le l'.le ▸ (H.homog m a).mul (H.homog m' a')), map_mul (aeval S.val), H.aeval_poly l ha, H.aeval_poly l' ha']

theorem op_matrix {p q r : Type} [Fintype q] {a : Matrix p q (X.prod X).A} {b : Matrix q r (X.prod X).A} {t} (e : m + m' = t) (l : 0 < m) (l' : 0 < m')
    (h : ∀ i j, a i j ∈ (X.prod X).deg (m • S.deg, m • S.deg)) (h' : ∀ i j, b i j ∈ (X.prod X).deg (m' • S.deg, m' • S.deg)) :
    a.map (H.op n m) * b.map (H.op n m') = (a * b).map (H.op n t) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, ← e]
  exact Finset.sum_congr rfl fun p _ => (H.op_mul l l' (h i p) (h' p j)).symm

end Spans

variable (V : WindowAlgebraModule k Λ (Ray.Alg S n))

def bidegreePart (a : ℤ) (g : X.G) : AddSubgroup (V.withForms X) :=
  (X.O.timesDeg V g ⊓ LinearMap.eqLocus ((V.withForms X).act (1 ⊗ₜ (Ray.univ S n).e a)) .id).toAddSubgroup

variable {V}

theorem act_mem_times {g g' b} (hb : b ∈ X.deg g') (y) {v : V.withForms X} (h : v ∈ X.O.timesDeg V g) : (V.withForms X).act (b ⊗ₜ y) v ∈ X.O.timesDeg V (g + g') :=
  Mod.times_induction (M := X.O) h (fun _ ha _ => Mod.tmul_mem_times (M := X.O) (X.mul_mem hb ha) _) fun _ _ a b => by rw [map_add]; exact add_mem a b

theorem act_mem_bidegreePart {a g g' b d} {p : MvPolynomial σ k} (hb : b ∈ X.deg g') (hp : p.IsHomogeneous d) {v} (h : v ∈ bidegreePart V a g) :
    (V.withForms X).act (b ⊗ₜ (Ray.univ S n).x p) v ∈ bidegreePart V (a + d) (g + g') := ⟨act_mem_times hb _ h.1, by
  refine LinearMap.mem_eqLocus.2 (Eq.trans ?_ (congrArg ((V.withForms X).act (b ⊗ₜ (Ray.univ S n).x p)) (LinearMap.mem_eqLocus.1 h.2)))
  rw [← WindowAlgebraModule.act_mul, ← WindowAlgebraModule.act_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, Ray.e_mul _ hp, mul_one, one_mul]⟩

theorem Spans.mat_mem (H : Spans S) {p q : Type} [Fintype p] {c : Matrix p q (X.prod X).A} {m a a' t g} (e : a + m = a') (l : 0 < m)
    (h : ∀ i j, c i j ∈ (X.prod X).deg (m • S.deg, m • S.deg)) {v : p → _} (hv : ∀ i, v i ∈ bidegreePart V (t + a) (g + a • S.deg)) (j) :
    (V.withForms X).mat (c.map (H.op n m)) v j ∈ bidegreePart V (t + a') (g + a' • S.deg) := by
  rw [WindowAlgebraModule.mat_apply, ← e, add_smul, ← add_assoc, ← add_assoc]
  refine sum_mem fun i _ => ?_
  rw [Matrix.map_apply]
  refine outer_induction (h i j) (fun x _ b hb => ?_) fun _ _ a b => by rw [map_add, LinearMap.map_add₂]; exact add_mem a b
  simpa only [Int.toNat_of_nonneg l.le, H.op_outer] using act_mem_bidegreePart hb (H.homog m x) (hv i)

variable [Fintype σ] [LinearOrder σ] [X.Projective]

omit [Fintype σ] in
theorem strand_left {a} (h : Ray.Koszul V a) (g) :
    Strand (fun s => ((V.withForms X).act (1 ⊗ₜ (Ray.univ S n).x (.X s))).toAddMonoidHom) fun T => bidegreePart V (a + T.card) g := by
  have β : Bases X := Classical.arbitrary _
  have q (y v) : (V.withForms X).act (1 ⊗ₜ y) (β.elt g v) = β.elt g fun i => V.act y (v i) := by simp [β.element_eq_sum_tmul]
  have fix (a v) : v ∈ (V.act ((Ray.univ S n).e a)).range.toAddSubgroup ↔ V.act ((Ray.univ S n).e a) v = v :=
    ⟨by rintro ⟨v, rfl⟩; rw [← V.act_mul, ((Ray.univ S n).ortho.idem a).eq], fun e => ⟨v, e⟩⟩
  refine (Strand.pi fun _ : β.idx g => h).map (fun _ => (β.elt g).toAddMonoidHom) (fun T => ⟨fun v m => ⟨β.element_mem_timesDeg v, (q ..).trans (congrArg _ (funext fun i => (fix ..).1 (m i trivial)))⟩,
    (β.basis_element_injective g).injOn, fun v m => ?_⟩) fun T s hs c m => ⟨fun i _ => (fix ..).2 ?_, q ..⟩
  · obtain ⟨v, rfl⟩ := β.exists_element_eq_of_mem_timesDeg m.1
    exact ⟨v, fun i _ => ⟨_, congrFun (β.basis_element_injective g ((q ..).symm.trans m.2)) i⟩, rfl⟩
  · change V.act _ (V.act _ (c i)) = V.act _ (c i)
    rw [← V.act_mul, ← Finset.card_erase_add_one hs, Nat.cast_succ, ← add_assoc, ← Ray.e_x, V.act_mul, (fix ..).1 (m i trivial)]

omit [Fintype σ] [X.Projective] in
theorem strand_right {g} (h : ∀ T : Finset σ, X.O.Good (g + T.card • S.deg)) (a) :
    Strand (fun s => ((V.withForms X).act (S.val s ⊗ₜ (Ray.univ S n).x 1)).toAddMonoidHom) fun T => bidegreePart V a (g + T.card • S.deg) := fun c hc z => by
  have q : (fun s => ((V.withForms X).act (S.val s ⊗ₜ (Ray.univ S n).x 1)).toAddMonoidHom) = fun s => DistribSMul.toAddMonoidHom (X.O.copies V) (S.val s) :=
    funext fun s => AddMonoidHom.ext fun v => v.inductionOn (by simp [smul_tmul']) fun _ _ a b => by rw [map_add, a, b, map_add]
  obtain ⟨b, m, e⟩ := (q ▸ strand_of_koszulExact (M := X.O.copies V) (g := g) fun p => Mod.koszulExact_of_good S.irr_le fun T _ => by apply GaussianCohomology.ClassSpace.Line.good_copies; simpa using h T :
    Strand (fun s => ((V.withForms X).act (S.val s ⊗ₜ (Ray.univ S n).x 1)).toAddMonoidHom) _) c (fun T => (hc T).1) z
  let p := (V.withForms X).act (1 ⊗ₜ (Ray.univ S n).e a)
  refine ⟨fun T => p (b T), fun T => ⟨add_zero (g + T.card • S.deg) ▸ act_mem_times X.one_mem _ (m T), (WindowAlgebraModule.act_mul ..).symm.trans ?_⟩, fun T =>
    (map_kos p.toAddMonoidHom (fun s v => ?_) b T).symm.trans ((congrArg p (e T)).trans (hc T).2)⟩
  · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ((Ray.univ S n).ortho.idem a).eq]; rfl
  · exact ((V.withForms X).act_mul ..).symm.trans (.trans (congrArg ((V.withForms X).act · v)
      (by simp : S.val s ⊗ₜ[k] (Ray.univ S n).x 1 * 1 ⊗ₜ (Ray.univ S n).e a = 1 ⊗ₜ (Ray.univ S n).e a * S.val s ⊗ₜ (Ray.univ S n).x 1)) ((V.withForms X).act_mul ..))

end GaussianCohomology.Window
