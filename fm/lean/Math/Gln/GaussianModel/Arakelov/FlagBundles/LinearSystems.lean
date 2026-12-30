import Gln.GaussianModel.Arakelov.FlagBundles.Defs
import Gln.GaussianModel.Arakelov.IntegralModels.GenericFibre

noncomputable section
namespace Arakelov.Flag
open GaussianVarieties GaussianVarieties.Statement Statement Submodule
open Filter (atTop eventually_ge_atTop)
open MvPolynomial hiding funext funext_iff X map
open Weil (LiesOnLine₂ exists_rep)
variable {X Y : Factor} {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {m n : ℕ}

variable (X) in
abbrev System := Submodule ℚ (X.points Qbar → Qbar)

def ent (v : X.points Qbar → J → Qbar) : System X := span ℚ (.range fun j => (v · j))

variable (X) in
def linear : System X := ent (·.1.rep)

variable {S T : System X} {v : X.points Qbar → J → Qbar} {f t : X.points Qbar → Qbar}

theorem mem_ent (v : X.points Qbar → J → Qbar) (j) : (v · j) ∈ ent v := subset_span ⟨j, rfl⟩

theorem ent_le : ent v ≤ S ↔ ∀ j, (v · j) ∈ S := span_le.trans Set.range_subset_iff

theorem mem_pow : f ∈ ent v ^ n ↔ ∃ p : MvPolynomial J ℚ, p.IsHomogeneous n ∧ ∀ x, aeval (v x) p = f x := by
  rw [show ent v = (homogeneousSubmodule J ℚ 1).map (aeval fun j => (v · j)).toLinearMap by
    simp [homogeneousSubmodule_one_eq_span_X, map_span, ent, ← Set.range_comp, Function.comp_def], ← Submodule.map_pow, homogeneousSubmodule_one_pow]
  exact exists_congr fun p => and_congr_right' (funext_iff.trans (forall_congr' fun x => (comp_aeval_apply (fun j => (v · j)) (Pi.evalAlgHom ℚ _ x) p).congr_left))

theorem aeval_mem_pow {p : MvPolynomial J ℤ} (h : p.IsHomogeneous n) : (fun x => aeval (v x) p) ∈ ent v ^ n :=
  mem_pow.2 ⟨_, h.map _, fun _ => Weil.aeval_rat ..⟩

def Loc (S : System X) : Prop := ∀ x, ∃ (n : ℕ) (t : X.points Qbar → Qbar), t x ≠ 0 ∧ ∀ f ∈ S, t * f ∈ linear X ^ n

structure Free (S : System X) : Prop where
  loc : Loc S
  fg : S.FG
  ne (x) : ∃ f ∈ S, f x ≠ 0

def back (g : Morphism Y X) : System X →+* System Y := mapHom (.pi fun y => Pi.evalAlgHom _ _ (g y))

omit [Fintype J] in
theorem back_ent (g : Morphism Y X) : back g (ent v) = ent (v <| g ·) := (map_span ..).trans (congrArg _ (Set.range_comp ..).symm)

namespace Loc

theorem mono (h : Loc S) (l : T ≤ S) : Loc T := fun x => have ⟨n, t, z, h⟩ := h x; ⟨n, t, z, (h · <| l ·)⟩

theorem pow : Loc (linear X ^ n) := fun _ => ⟨n, 1, by simp⟩

theorem mul (h : Loc S) (k : Loc T) : Loc (S * T) := fun x => by
  obtain ⟨m, s, y, h⟩ := h x; obtain ⟨n, t, z, k⟩ := k x
  exact ⟨m + n, s * t, mul_ne_zero y z, mul_le (P := comap (.mulLeft ℚ (s * t)) _) |>.2 fun f p g q =>
    show s * t * (f * g) ∈ linear X ^ (m + n) by rw [pow_add, mul_mul_mul_comm]; exact mul_mem_mul (h f p) (k g q)⟩

theorem of_local (h : ∀ x, ∃ (T : _) (t : X.points Qbar → Qbar), Loc T ∧ t x ≠ 0 ∧ ∀ f ∈ S, t * f ∈ T) : Loc S := fun x => by
  obtain ⟨T, t, h, y, k⟩ := h x; obtain ⟨n, s, z, h⟩ := h x
  exact ⟨n, s * t, mul_ne_zero z y, fun f m => mul_assoc s t f ▸ h _ (k f m)⟩

theorem of_ent (h : ∀ x, ∃ (T : _) (t : X.points Qbar → Qbar), Loc T ∧ t x ≠ 0 ∧ ∀ j, (fun y => t y * v y j) ∈ T) : Loc (ent v) :=
  of_local fun x => have ⟨T, t, l, z, h⟩ := h x; ⟨T, t, l, z, ent_le (S := comap (.mulLeft ℚ t) T) |>.2 h⟩

theorem back (h : Loc S) (g : Morphism Y X) : Loc (back g S) := by
  have : Loc (Flag.back g (linear X)) := .mono (l := (back_ent (v := (·.1.rep)) g).le) <| of_ent fun y => by
    obtain ⟨n, F, d, ⟨j, z⟩, o⟩ := g.regular y
    choose t e using o
    exact ⟨_, t, pow (n := n), left_ne_zero_of_mul (e y j ▸ z), fun j => mem_pow.2 ⟨_, d j, (e · j)⟩⟩
  refine of_local fun y => have ⟨n, t, z, h⟩ := h (g y); ⟨Flag.back g (linear X ^ n), t ∘ g, ?_, z, fun _ ⟨f, m, e⟩ => ⟨_, h f m, e ▸ rfl⟩⟩
  rw [map_pow]; exact n.rec (pow (n := 0)) fun _ h => h.mul this

theorem eventually (h : Loc (ent v)) (x) : ∀ᶠ n in atTop, ∃ (p : J → MvPolynomial X.Var ℤ) (t : X.points Qbar → Qbar),
    t x ≠ 0 ∧ ∀ j, (p j).IsHomogeneous n ∧ ∀ y, aeval y.1.rep (p j) = t y * v y j := by
  obtain ⟨m, t, z, h⟩ := h x; obtain ⟨l, k⟩ := exists_rep x
  choose F d e using fun j => mem_pow.1 (h _ (mem_ent v j))
  filter_upwards [eventually_ge_atTop m] with n le
  obtain ⟨c, p, G, q⟩ := exists_multiple (F · * .X l ^ (n - m))
  refine ⟨G, fun y => c * t y * y.1.rep l ^ (n - m), by simp [z, p, k], fun j => ⟨.of_map (algebraMap ℤ ℚ).injective_int (q j ▸ zsmul_mem (K := homogeneousSubmodule ..) ?_ c),
    fun y => by rw [← aeval_map_algebraMap ℚ, q]; simp [e]; ring⟩⟩
  simpa [le] using (d j).mul (isHomogeneous_X_pow l (n - m))

end Loc

theorem free_ent : Free (ent v) ↔ Loc (ent v) ∧ ∀ x, v x ≠ 0 :=
  ⟨fun h => ⟨h.1, fun x z => have ⟨_, m, n⟩ := h.ne x; n (ent_le (S := (LinearMap.proj x).ker) |>.2 (congrFun z) m)⟩,
    fun h => ⟨h.1, fg_span (Set.finite_range _), fun x => have ⟨j, n⟩ := Function.ne_iff.1 (h.2 x); ⟨_, mem_ent v j, n⟩⟩⟩

namespace Free

theorem linear : Free (linear X) := free_ent.2 ⟨by simpa using! Loc.pow (X := X) (n := 1), (·.1.rep_nonzero)⟩

theorem one : Free (1 : System X) := ⟨.pow (n := 0), one_eq_span (R := ℚ) (A := X.points Qbar → Qbar) ▸ fg_span_singleton _, fun _ => ⟨1, one_le.1 le_rfl, one_ne_zero⟩⟩

theorem mul (h : Free S) (k : Free T) : Free (S * T) :=
  ⟨h.1.mul k.1, h.2.mul k.2, fun x => have ⟨_, p, y⟩ := h.ne x; have ⟨_, q, z⟩ := k.ne x; ⟨_, mul_mem_mul p q, mul_ne_zero y z⟩⟩

theorem pow (h : Free S) (n : ℕ) : Free (S ^ n) := n.rec one fun _ k => k.mul h

theorem back (h : Free S) (g : Morphism Y X) : Free (back g S) := ⟨h.1.back g, h.2.map _, fun y => have ⟨f, m, n⟩ := h.ne (g y); ⟨_, ⟨f, m, rfl⟩, n⟩⟩

end Free

variable {φ : X.points Qbar → (J → Qbar) →ₗ[Qbar] K → Qbar}

def Over (S : System X) (φ : X.points Qbar → (J → Qbar) →ₗ[Qbar] K → Qbar) : Prop := ∀ v, ent (fun x => φ x (v x)) ≤ S * ent v

theorem Over.of {M : X.points Qbar → Matrix K J Qbar} (h : ∀ k j, (M · k j) ∈ S) : Over S (M · |>.mulVecLin) := fun v => ent_le.2 fun k =>
  Set.mem_of_eq_of_mem (by ext; simp [Matrix.mulVec, dotProduct]) (sum_mem (t := .univ) fun j _ => mul_mem_mul (h k j) (mem_ent v j))

theorem Over.comp {ψ : X.points Qbar → (I → Qbar) →ₗ[Qbar] _} (h : Over S φ) (k : Over T ψ) : Over (S * T) fun x => φ x ∘ₗ ψ x :=
  fun v => (h _).trans (by rw [mul_assoc]; exact mul_le_mul_right (k v) _)

theorem Over.column [DecidableEq J] (h : Over S φ) (j) : ent (φ · (Pi.single j 1)) ≤ S :=
  (h fun _ => _).trans (mul_le_of_le_one_right' (ent_le.2 fun l => mem_one.2 ⟨if l = j then 1 else 0, by ext; split_ifs <;> simp [*]⟩))

theorem Over.back (h : Over S φ) (g : Morphism Y X) : Over (back g S) (φ <| g ·) := by
  classical
  convert Over.of (S := Flag.back g S) (M := (LinearMap.toMatrix' <| φ <| g ·)) fun k j => ⟨_, h.column j (mem_ent _ k), rfl⟩
  exact (Matrix.toLin'_toMatrix' _).symm

theorem Over.id : Over (X := X) (J := J) 1 fun _ => .id := fun _ => (one_mul _).ge

theorem Over.smul (h : Over S φ) (m : f ∈ T) : Over (T * S) fun x => f x • φ x := fun v => by
  rw [mul_assoc]; exact ent_le.2 fun k => (mul_mem_mul m (h v (mem_ent (fun x => φ x (v x)) k)) :)

theorem Arrow.over (M : Arrow X J K) : Over (linear X ^ M.deg) M.at := .of fun _ _ => aeval_mem_pow (M.homogeneous ..)

theorem exists_morphism {v : X.points Qbar → Y.Var → Qbar} (h : Free (ent v)) (z : ∀ x, ∀ f ∈ Y.eqs, aeval (v x) f = 0) : ∃ g : Morphism X Y, ∀ x, LiesOnLine₂ (v x) (g x) := by
  obtain ⟨h, n⟩ := free_ent.1 h
  choose g o using fun x => Weil.exists_on (v := v x) (Function.ne_iff.1 (n x)) (z x)
  refine ⟨⟨g, fun x => ?_⟩, o⟩
  obtain ⟨m, t, z, h⟩ := h x
  choose F d e using fun j => mem_pow.1 (h _ (mem_ent v j))
  exact ⟨m, F, d, by simpa [e, z] using Function.ne_iff.1 (n x), fun y => (o y).mul (w := fun j => aeval y.1.rep (F j)) (t y) (by simp [e])⟩

end Arakelov.Flag
