import Gln.GaussianModel.Arakelov.ThetaMultipliers.Vanishing.ChangeOfRing
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Algebra.FreeAlgebra.Cardinality

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Core
open GaussianVarieties GaussianVarieties.Jets Filter
open GaussianVarieties.Heart (Toric toric)

variable {R : Type} [Ring R] [Algebra Qbar R] {r c k : ℕ} {a b e g : ℤ} {U V W : Idx}

def Lifts {tw} (L : Cx (toric R r) tw) (T : Ray (toric R r) c) (p q : ℕ) (g : ℤ) : Prop :=
  ∀ z : Matrix (L.V p) (T.V (q + 1)) _, (toric R r).Maps (tw p) (g + c) z → L.d p * z = 0 → z * T.d (q + 1) = 0 →
    ∃ y : Matrix (L.V p) (T.V q) _, (toric R r).Maps (tw p) g y ∧ L.d p * y = 0 ∧ y * T.d q = z

theorem fine_iff (Θ : Linear R r) (T : Ray (toric R r) c) (l : Θ.bound ≤ a) :
    ((line R r 0).dual Θ.L 0).Fine k a T ↔ ∀ q ≥ k, ∀ g ≥ a + q * c, Lifts Θ.L T 0 q g := by
  have mem {V : Idx} (z : Matrix _ V _) (g) : (∀ j, (z · j) ∈ ((line R r 0).dual Θ.L 0).deg g) ↔ (toric R r).Maps (-1 - (min 0 (r + 2) : ℕ)) g z ∧ Θ.L.d 0 * z = 0 := by
    simp only [Both.mem_dual, forall_and, funext_iff, Both.col_apply, ← Matrix.ext_iff]
    exact and_congr (forall_comm.trans (forall₂_congr fun _ _ => show _ ∈ (toric R r).deg _ ↔ _ by rw [sub_zero]; rfl)) forall_comm
  have mat {V W : Idx} (z : Matrix _ V _) (d : Matrix V W _) (w : Matrix _ W _) :
      ((line R r 0).dual Θ.L 0).mat d (fun j i => z i j) = (fun j i => w i j) ↔ z * d = w := by
    simp only [funext_iff, Right.mat_apply, Finset.sum_apply, ← Matrix.ext_iff]; exact forall_comm
  have this (q g) : ((line R r 0).dual Θ.L 0).Exact (T.d q) (T.d (q + 1)) (fun _ => g) (fun _ => g + c) ↔ Lifts Θ.L T 0 q g :=
    ⟨fun h z m u v => have ⟨y, a, b⟩ := h _ ((mem ..).2 ⟨m, u⟩) ((mat ..).2 v); ⟨fun i j => y j i, and_assoc.1 ⟨(mem ..).1 a, (mat ..).1 b⟩⟩,
      fun h z m v => have m := (mem (fun i j => z j i) _).1 m
        have ⟨y, a, b, c⟩ := h _ m.1 m.2 ((mat ..).1 v); ⟨_, (mem ..).2 ⟨a, b⟩, (mat ..).2 c⟩⟩
  simp only [← this]
  refine ⟨(·.2), .mk ((Both.reg_dual Θ.resolves reg_line (r + 2) 0 (by simp)).mono ?_)⟩
  have := Θ.resolves.pos
  unfold Linear.bound at l; push_cast at l; simp; nlinarith

namespace Descent
variable (S : Subalgebra Qbar R)

def up : Toric S r →+* Toric R r := (Algebra.TensorProduct.map S.val (.id ..)).toRingHom

def down : Toric R r →ₗ[Qbar] Toric S r := S.val.toLinearMap.leftInverse.rTensor _

theorem down_up (f : Toric S r) : down S (up S f) = f := by
  induction f using TensorProduct.inductionOn with
  | add => simp [*]
  | tmul t p => exact congrArg (· ⊗ₜ p) (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 Subtype.val_injective) t)

theorem changeCoefficients_mem {R' : Type} [Ring R'] [Algebra Qbar R'] (φ : R →ₗ[Qbar] R') {f} (h : f ∈ (toric R r).deg a) : φ.rTensor _ f ∈ (toric R' r).deg a := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨φ.rTensor _ w, by induction w using TensorProduct.inductionOn <;> simp_all⟩

def Has (m : Matrix U V (Toric R r)) : Prop := (m.map (down S)).map (up S) = m

variable {S} {f : Matrix U V (Toric R r)} {d : Matrix V W (Toric R r)}

theorem maps (h : (toric R r).Maps a b f) : (toric S r).Maps a b (f.map (down S)) := fun i j => changeCoefficients_mem _ (h i j)

theorem ext {m n : Matrix U V (Toric S r)} (h : m.map (up S) = n.map (up S)) : m = n := Matrix.map_injective (Function.LeftInverse.injective (down_up S)) h

variable (R) in
def large : Filter (Subalgebra Qbar R) := .countableGenerate (Set.range fun t => {S | t ∈ S})

instance : CountableInterFilter (large R) := by unfold large; infer_instance

variable (f) in
theorem has : ∀ᶠ S in large R, Has S f := by
  have this (f : Toric R r) : ∀ᶠ S in large R, f ∈ (up S).range := by
    induction f using TensorProduct.inductionOn with
    | add _ _ p q => exact (p.and q).mono fun _ h => add_mem h.1 h.2
    | tmul t p => exact mem_of_superset (CountableGenerateSets.basic ⟨t, rfl⟩) fun _ h => ⟨⟨t, h⟩ ⊗ₜ p, rfl⟩
  exact (eventually_all.2 fun i => eventually_all.2 fun j => this (f i j)).mono fun S h => Matrix.ext fun i j => by obtain ⟨_, e⟩ := h i j; simp [← e, down_up]

theorem splits (h : (toric R r).Splits c a b e f d) : ∀ᶠ S in large R, (toric S r).Splits c a b e (f.map (down S)) (d.map (down S)) := by
  choose u v p q w using h.out
  filter_upwards [has f, has d, eventually_all.2 (has <| u ·), eventually_all.2 (has <| v ·)] with S x y x' y'
  unfold Has at *
  refine ⟨maps h.1, maps h.2, ext (by rw [Matrix.map_mul, x, y, h.3]; simp), fun j => ⟨_, _, maps (p j), maps (q j), ext ?_⟩⟩
  rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, x, y, x', y', w]; simp [Scale.pow, up]

theorem exists_closed {I : Type} [Countable I] {U V : I → Idx} {P : ∀ i, Matrix (U i) (V i) (Toric R r) → Subalgebra Qbar R → Prop} {Q : Subalgebra Qbar R → Prop}
    (p : ∀ i m, ∀ᶠ S in large R, P i m S) (q : ∀ᶠ S in large R, Q S) :
    ∃ S : Subalgebra Qbar R, Countable S ∧ Q S ∧ ∀ i (m : Matrix (U i) (V i) _), P i (m.map (up S)) S := by
  have key {Q : Subalgebra Qbar R → Prop} (q : ∀ᶠ S in large R, Q S) : ∃ S : {S : Subalgebra Qbar R // Countable S}, ∀ T ≥ S.1, Q T := by
    obtain ⟨X, l, c, h⟩ := mem_countableGenerate_iff.1 q
    choose t e using fun s : X => l s.2
    have := c.to_subtype
    have : Cardinal.mk Qbar ≤ .aleph0 := (Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qbar).trans (by simp)
    refine ⟨⟨Algebra.adjoin Qbar (Set.range t), Cardinal.mk_le_aleph0_iff.1 ((Algebra.cardinalMk_adjoin_le ..).trans (by simp [Set.countable_range, this]))⟩, fun T l => h fun s m => ?_⟩
    exact (e ⟨s, m⟩).le (l (Algebra.subset_adjoin ⟨_, rfl⟩))
  have next (S : {S : Subalgebra Qbar R // Countable S}) : ∀ᶠ T in large R, S.1 ≤ T ∧ ∀ i (m : Matrix (U i) (V i) _), P i (m.map (up S.1)) T :=
    have := S.2
    have := (Heart.mono S.1 (r := r)).repr.injective.countable
    (eventually_countable_forall.2 fun t : S.1 => show ∀ᶠ T in large R, t.1 ∈ T from CountableGenerateSets.basic ⟨t.1, rfl⟩).mono (fun _ h t m => h ⟨t, m⟩) |>.and
      (eventually_countable_forall.2 fun i => (eventually_countable_forall (ι := U i → V i → Toric S.1 r)).2 fun _ => p ..)
  choose F h using fun S => key (next S)
  obtain ⟨S, k⟩ := key q
  let T (n : ℕ) : {S : Subalgebra Qbar R // Countable S} := n.rec S fun _ => F
  have mono : Monotone (T · |>.1) := monotone_nat_of_le_succ fun n => (h _ _ le_rfl).1
  have e := Subalgebra.coe_iSup_of_directed mono.directed_le
  refine ⟨⨆ n, (T n).1, (e ▸ Set.countable_iUnion (T · |>.2) : Set.Countable _), k _ (le_iSup (T · |>.1) 0), fun i m => ?_⟩
  have this (f : Toric ↥(⨆ n, (T n).1) r) : ∀ᶠ n in atTop, up (⨆ n, (T n).1) f ∈ (up (T n).1).range := by
    induction f using TensorProduct.inductionOn with
    | add _ _ p q => exact (p.and q).mono fun _ h => by rw [map_add]; exact add_mem h.1 h.2
    | tmul t p =>
      obtain ⟨n, h⟩ := Set.mem_iUnion.1 (e.le t.2)
      exact (eventually_ge_atTop n).mono fun _ l => ⟨⟨t, mono l h⟩ ⊗ₜ p, rfl⟩
  obtain ⟨n, u⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => this (m i j)).exists
  choose u w using u
  exact (Matrix.ext w : Matrix.map u (up (r := r) (T n).1) = m.map (up (⨆ n, (T n).1))) ▸ (h (T n) _ (le_iSup (T · |>.1) (n + 1))).2 i u

end Descent
open Descent in
theorem Tate.IsHereditary.countable {Θ : Tate R r} {n} (h : Θ.IsHereditary k n) : ∃ (S : Subalgebra Qbar R) (Θ : Tate S r), Countable S ∧ Θ.IsHereditary k n := by
  let P (q g) (z : Matrix (Θ.L.V 0) (Θ.T.V (q + 1)) (Toric R r)) (y : Matrix (Θ.L.V 0) (Θ.T.V q) (Toric R r)) := (toric R r).Maps (-1 - (min 0 (r + 2) : ℕ)) g y ∧ Θ.L.d 0 * y = 0 ∧ y * Θ.T.d q = z
  obtain ⟨S, count, ⟨a, b, c, d, u, v⟩, closed⟩ := exists_closed (I := ℕ × ℤ) (P := fun i z S => (∃ y, P i.1 i.2 z y) → ∃ y, P i.1 i.2 z y ∧ Descent.Has S y)
    (fun _ _ => eventually_imp_distrib_left.2 fun ⟨y, h⟩ => (has y).mono fun _ k => ⟨y, h, k⟩)
    ((eventually_countable_forall.2 (splits <| Θ.resolves.splits ·)).and ((eventually_countable_forall.2 (splits <| Θ.T.splits ·)).and
      ((splits Θ.first).and ((splits Θ.second).and ((has (Θ.L.d 0)).and (eventually_countable_forall.2 (has <| Θ.T.d ·)))))))
  let Ξ : Tate S r := ⟨⟨⟨Θ.L.V, _, (a · |>.2), (a · |>.3)⟩, ⟨Θ.resolves.1, a, Θ.resolves.3, Θ.resolves.4⟩, Θ.rank⟩, ⟨Θ.T.V, _, b⟩, _, Θ.le, c, d⟩
  have this {k} {a : ℤ} (l : Θ.bound ≤ a) (h : ((line R r 0).dual Θ.L 0).Fine k a Θ.T) := (fine_iff Ξ.1 Ξ.T l).2 fun q (p : q ≥ k) g o z m x y => by
    obtain ⟨w, ⟨m, x, y⟩, e : _ = _⟩ := closed (q, g) z ((fine_iff _ _ l).1 h q p g o _ (fun i j => changeCoefficients_mem S.val.toLinearMap (m i j))
      ((congrArg (· * _) u).symm.trans (Matrix.map_mul.symm.trans ((congrArg (Matrix.map · (up S)) x).trans (by simp))))
      ((congrArg (_ * ·) (v _)).symm.trans (Matrix.map_mul.symm.trans ((congrArg (Matrix.map · (up S)) y).trans (by simp)))))
    exact ⟨_, maps m, Descent.ext (Matrix.map_mul.trans ((congrArg₂ (· * ·) u e).trans (x.trans (by simp)))),
      Descent.ext (Matrix.map_mul.trans ((congrArg₂ (· * ·) e (v q)).trans y))⟩
  have l := h.high
  exact ⟨S, Ξ, count, l, this (a := Θ.t - n) (by omega) h.two, this (a := Θ.t + k) (by omega) h.one⟩

end Arakelov.Theta.Core
