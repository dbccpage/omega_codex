import Gln.GaussianModel.ArthurParameters.Degeneration.Stack.TwistSupport
import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.FibreDegree
import Gln.GaussianModel.Ramanujan.Variety.Dimension.GeneralPosition
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedMaps

noncomputable section
namespace ArthurParameters.Cut.Hyper
open RamanujanBound Variety Covering Filter Module
open Test (twist chern)
variable {k : Type} [Field k] [IsGround k] {N : Variety k} [N.Projective] {u v g : N.G} {j : ℕ} {V : N.Mod}
set_option linter.unusedSectionVars false

variable (N) in
abbrev Class : Type 1 := (Covering.trivial N Unit ⊥).Test (.trivial ℂ Unit ℂ)

def cl (V : N.Mod) : Class N := Covering.of _ _ (fun _ => 1) V

theorem on_dom (o : N.Coherent V) : V.IsCoherentSupportedIn ((Covering.trivial N Unit ⊥).dom (.trivial ℂ Unit ℂ) fun _ => 1) :=
  ⟨o, fun _ _ => ⟨bot_le (α := Ideal N.A), fun _ _ => rfl⟩⟩

variable (u v) in
def Small (j : ℕ) (V : N.Mod) : Prop := Module.Finite N.A V ∧ ∀ a b, j ≤ a + b → (chern u ^ a * chern v ^ b : End ℂ (Class N)) (cl V) = 0

variable (u v) in
def plane : AddSubgroup N.G := (Submodule.span ℂ {chern u, chern v} : Submodule ℂ (End ℂ (Class N))).toAddSubgroup.comap (Test.chernHom ..)

theorem todd_twist (g : N.G) : (chern g : End ℂ (Class N)) = Test.todd g * twist (-g) * (twist g - 1) := by
  rw [mul_assoc, mul_sub (twist (-g)), ← Test.twist_add, neg_add_cancel, Test.twist_zero, mul_one]; rfl

theorem chern_pow {n : ℕ} (o : N.Coherent V) (s : Fin n → N.A) (d : ∀ i, s i ∈ N.deg g) (free : ∀ x ∈ N.supp V, ∃ i, s i ∉ x.ideal) :
    (chern g ^ n : End ℂ (Class N)) (cl V) = 0 := by
  have c : Commute (Test.todd g * twist (-g) : End ℂ (Class N)) (twist g - 1) :=
    .sub_right (.mul_left (LinearMap.ext (Test.twist_todd _ _)).symm (Test.commute_twist ..)) (.one_right _)
  rw [todd_twist, c.mul_pow, End.mul_apply, cl, Stack.koszul s d (Stack.of_mem_on (on_dom o) le_rfl) fun x _ => free x, map_zero]

theorem small_of_pow [Module.Finite N.A V] {m n : ℕ} (hu : (chern u ^ (m + 1) : End ℂ (Class N)) (cl V) = 0)
    (hv : (chern v ^ n : End ℂ (Class N)) (cl V) = 0) (l : m + n ≤ j) : Small u v j V := ⟨‹_›, fun a b le => by
  obtain h | h : m + 1 ≤ a ∨ n ≤ b := by omega
  · rw [(Blow.commute u v).pow_pow, End.mul_apply, End.pow_map_zero_of_le h hu, map_zero]
  · rw [End.mul_apply, End.pow_map_zero_of_le h hv, map_zero]⟩

theorem Small.mono {i : ℕ} (h : Small u v i V) (l : i ≤ j) : Small u v j V := ⟨h.1, fun a b le => h.2 a b (l.trans le)⟩

theorem Small.notMem (h : Small u v 0 V) (x : N.Point) : x ∉ N.supp V := fun m => by
  have := h.1
  obtain ⟨g, a⟩ := N.exists_ample
  obtain ⟨w, m, top⟩ := Set.Finite.exists_maximalFor' Point.dim (N.supp V) ((Set.finite_Iic N.dim).subset (Set.image_subset_iff.2 fun x _ => x.dim_le)) ⟨x, m⟩
  obtain ⟨n, p, e⟩ := Blow.total_pos (C := .trivial N Unit ⊥) a (V := V) (.of_finite fun _ _ => bot_le (α := Ideal N.A)) m
    fun y s => (le_total _ _).elim id (top s)
  have z : cl V = 0 := h.2 0 0 le_rfl
  rw [← cl, z, map_zero, map_zero] at e
  exact p.ne (mod_cast e)

theorem Small.cut (h : Small u v (j + 1) V) (s : N.Form) (p : s.deg ∈ plane u v) (n : ∀ x ∈ N.ass V, s.val ∉ x.ideal) :
    ∃ W : N.Mod, Small u v j W ∧ ∀ x ∈ N.supp V, s.val ∈ x.ideal → x ∈ N.supp W := by
  have := h.1
  have o : V.IsCoherentSupportedIn .univ := .of_finite (Set.subset_univ _)
  have e : (twist s.deg - 1 : End ℂ (Class N)) (cl V) = cl (Mod.coker (V.mul s)) := (Stack.twist_sub_of (on_dom o.1) s).trans <|
    sub_eq_self.2 (of_null (Tor.null_of_disjoint (injOn_iff_disjoint.1 ((V.injOn_smul_iff).2 fun _ _ x a _ => n x a))))
  refine ⟨Mod.coker (V.mul s), ⟨inferInstanceAs (Module.Finite N.A (V ⧸ _)), fun a b l => ?_⟩, fun x m z => ?_⟩
  · let M : End ℂ (Class N) := chern u ^ a * chern v ^ b
    have c {φ : End ℂ (Class N)} (h : ∀ g, Commute φ (chern g)) : Commute φ M := ((h u).pow_right a).mul_right ((h v).pow_right b)
    obtain ⟨α, β, z⟩ := Submodule.mem_span_pair.1 p
    have : M (chern s.deg (cl V)) = 0 := by
      rw [show chern s.deg = _ from z.symm, LinearMap.add_apply, map_add, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul,
        ← End.mul_apply M, ← End.mul_apply M, ← c (Blow.commute u), ← mul_assoc, ← pow_succ', mul_assoc, ← pow_succ, h.2 _ _ (by omega), h.2 _ _ (by omega)]
      simp
    rw [todd_twist, End.mul_apply _ (_ - 1), e, ← End.mul_apply M,
      ← c fun g => .mul_left (LinearMap.ext (Test.chern_todd _ _)).symm (LinearMap.ext (Test.twist_chern _ _)), mul_assoc, End.mul_apply,
      map_eq_zero_iff _ ((End.isUnit_iff _).1 (Test.isUnit_todd _)).1] at this
    simpa [Test.twist_twist, M] using congrArg (twist s.deg) this
  refine supp_subset_of_surjective (Submodule.factor (p' := Ideal.span {s.val} • (⊤ : Submodule N.A V)) ?_) (Submodule.factor_surjective _)
    (supp_modIdeal.ge ⟨m, (Ideal.span_singleton_le_iff_mem _).2 z⟩)
  rintro _ ⟨w, rfl⟩
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial

theorem Small.dim_lt (h : Small u v j V) {Q : Variety k} [Q.Projective] (f : Map N Q) [f.Linear] (p : ∀ g, f.deg g ∈ plane u v) {x : N.Point}
    (m : x ∈ N.supp V) : (f.pt x).dim < j := by
  induction j generalizing V x with
  | zero => exact (h.notMem x m).elim
  | succ j ih =>
    by_cases z : (f.pt x).dim = 0
    · omega
    obtain ⟨g, a, free⟩ := Q.exists_polarises_generated
    have := h.1
    obtain ⟨s, d, n⟩ := exists_avoid (V := Q.deg g) ((finite_associatedPoints_of_finite (X := N) V).image f.pt) fun x _ => free x
    obtain ⟨W, small, mem⟩ := h.cut (f.form ⟨g, s, d⟩) (p g) fun x m => (f.mem_pt d).not.1 (n _ ⟨x, m, rfl⟩)
    obtain ⟨q, l, zero, dim⟩ := Point.exists_zero ⟨g, s, d⟩ a.ample z
    obtain ⟨y, le, rfl⟩ := f.exists_ge l
    have := ih small (mem y (mem_supp_of_le m le) ((f.mem_pt d).1 zero))
    omega

end ArthurParameters.Cut.Hyper
