import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.ClassFormula

noncomputable section
namespace FormsAsCovers.Summit.Exact
open FormsAsCovers.Tests Filter Topology FormsAsCovers.Infinity FormsAsCovers.Near.Arch
open FormsAsCovers.Infinity.Norm (Setup)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Near.Copy (whole)
open MvPolynomial (X rename)
variable {P : Type} [Divisors P] {F : Setup (whole P)} {r : P → P} {u W D : P → ℝ} {m n : ℕ} {A : Norm.Atlas n F.toFibre} {π : Patches P}

variable (F r) in
structure Retracts : Prop where
  pulls : Pulls r
  idem : r ∘ r = r
  z (p) : F.z (r p) = F.z p
  convex : IsConvex ((2 : ℝ) • F.H - F.H ∘ r)

variable (r) in
def Plain (a : Norm.Term F m) : Prop := a.f.1 ∘ r = a.f.1 ∧ ∀ i, (a.u i).1 ∘ r = (a.u i).1

namespace Retracts
variable (h : Retracts F r)
include h

theorem tame : u ∈ F.Tame → u ∘ r ∈ F.Tame
  | ⟨R, p, d⟩ => ⟨R * 2, by positivity, (h.pulls.dominates d).mono ((h.convex.const_mul p).congr fun _ => by dsimp; ring)⟩

def term (a : Norm.Term F m) : Norm.Term F m :=
  ⟨⟨a.f.1 ∘ r, a.f.2.bdd.imp fun _ => .imp_right fun l _ => l _, by convert h.tame a.f.2.one using 1; ext; simp [h.z],
    by convert h.tame a.f.2.two using 1; ext; simp [h.z]⟩, fun i => ⟨_, h.tame (a.u i).2⟩⟩

variable (same : ∀ p, A.At (r p) = A.At p)
include same

theorem convexNear {x ε} {f : P → _ → ℝ} (p : 0 < ε) : F.Over A.At x (ε / 2) f → F.Over A.At x ε (f ∘ r) := by
  classical
  rintro ⟨N, mem, s, cover, convex⟩
  refine ⟨N, mem, s.image (· ∘ r), fun p y i a => ?_, Finset.forall_mem_image.2 fun E i => ?_⟩
  · obtain ⟨E, i, le⟩ := cover (r p) y i (same p ▸ a); exact ⟨_, Finset.mem_image_of_mem _ i, h.z p ▸ le⟩
  obtain ⟨d, v, c, eq⟩ := convex E i
  refine ⟨h.pulls.div d, _, (h.pulls c).add (h.convex.const_mul (half_pos p).le), fun p y i a pos => ?_⟩
  dsimp; rw [eq (r p) y i (same p ▸ a) pos]; ring

theorem enough : True.Enough (Plain (m := m + 1) r) A := fun w piece => by
  obtain ⟨G, vanish, present⟩ := piece.exists_green
  refine ⟨G.map h.term, List.forall_mem_map.2 fun a i => ⟨⟨congrArg (a.f.1 ∘ ·) h.idem, fun i => congrArg ((a.u i).1 ∘ ·) h.idem⟩, fun U e => ?_⟩, fun x => ?_⟩
  · obtain ⟨E, d, le, zero⟩ := vanish a i (U.map r) ⟨by simpa [h.z] using e.1, fun x m c => e.2 x m fun N n => by simpa [same] using c N n⟩
    exact ⟨_, h.pulls.div d, (eventually_map.1 le).mono fun p l => h.z p ▸ l, fun p a _ => zero (r p) (h.z p ▸ a) (h.z p ▸ a)⟩
  replace present := present x
  clear vanish piece
  induction present with
  | zero z => exact .zero (List.forall_mem_map.2 fun a i => (z a i).mono fun y k p a => k (r p) (same p ▸ a))
  | term c f k e reads =>
    refine .term c f k (e.mono fun y k p a => k (r p) (same p ▸ a)) fun i ε p => ?_
    simpa only [Function.comp_def, h.z, term] using (reads i _ (half_pos p)).imp (h.convexNear same p) (h.convexNear same p)
  | add _ _ a b => exact List.map_append ▸ a.add b
  | congr _ e a => exact a.congr e

end Retracts

def patch (π : Patches P) (i : ℕ) : Term P := π.c i • ⟨π.w i, π.e i, π.Θ i⟩

omit [Divisors P] in
@[simp] theorem patch_poly (i) : (patch π i).poly D = π.c i • π.cycle D i := Term.smul_poly

def Class.Extends (ζ : Class P) (z : P → ℝ) (t : ℕ → Term P) : Prop :=
  ∀ j, ∃ I ≥ j, ∃ s, ζ.terms j = (Multiset.range I).map t + s ∧ ∀ t ∈ s, ∃ c : ℝ, t.e ≤ c • z

def Class.IsLinear (ζ : Class P) (z W : P → ℝ) (l : ℕ → ℕ) : Prop := ∀ j ⦃D E G : P → ℝ⦄ (c : ℝ), (D ∈ (whole P).Div ∧ 0 ≤ D ∧ D ≤ W ⊔ 0) → (E ∈ (whole P).Div ∧ 0 ≤ E ∧ E ≤ W ⊔ 0) →
  (∀ p, 0 < G p → W p ≤ (l j + 2) * z p ∧ D p = c * E p) → (whole P).toChow G (ζ.poly D j) = c • (whole P).toChow G (ζ.poly E j)

theorem toChow_smul {G : P → ℝ} (c : ℝ) (θ : Tests.Poly P) : (whole P).toChow G (c • θ) = c • (whole P).toChow G θ := rfl

theorem Term.toChow_eq {s t : Term P} {E G : P → ℝ} (c : ℝ) (a : s.first D ∈ (whole P).Div) (b : t.first E ∈ (whole P).Div) (e : s.Θ = t.Θ)
    (h : ∀ p, 0 < G p → s.first D p = c * t.first E p) : (whole P).toChow G (s.poly D) = c • (whole P).toChow G (t.poly E) := by
  rw [poly, poly, map_mul, map_mul, Space.mk_X, Space.mk_X, Space.cls_congr (v := c • t.first E) h a (Submodule.smul_mem _ c b), Space.cls_smul c b, ← Algebra.smul_def, smul_mul_assoc, e]

theorem exists_terms {l : ℕ → ℕ} {θ : ℕ → _} (late : ∀ j, j ≤ l j) (trimmed : ∀ j, True.IsTrimmed (l j) (Plain (F := F) (m := m + 1) r) W D π (θ j))
    (dW : W ∈ (whole P).Div) (le : D ≤ W ⊔ 0) (ez : F.z ∘ r = F.z) (eW : W ∘ r = W)
    (valid : ∀ i, (patch π i).IsValid (m + 1) ∧ (patch π i).pull r = patch π i) :
    ∃ ξ : Class P, ξ.poly D = (fun j => θ j + π.upto D (2 * l j + 5)) ∧ ξ.IsLinear F.z W l ∧ ξ.IsValid (m + 1) ∧ ξ.pull r = ξ ∧ ξ.Extends F.z (patch π) := by
  choose g G trim plain formula using trimmed
  have dz := F.dom.div
  let e j : P → ℝ := (W ⊔ 0) ⊓ (((2 * l j + 4 : ℝ) • F.z - W) ⊔ 0)
  have de j : e j ∈ (whole P).Div := by unfold e; divisor
  have pe j : 0 ≤ e j := le_inf le_sup_right le_sup_right
  have low j : e j ≤ (2 * l j + 4 : ℝ) • F.z := fun p => by
    have := mul_nonneg (show 0 ≤ (2 * l j + 4 : ℝ) by positivity) (F.nonneg p)
    dsimp [e]; generalize (2 * l j + 4 : ℝ) * F.z p = x at this; clear * - this; grind
  have keep j : e j ∘ r = e j := congr(($eW ⊔ 0) ⊓ (((2 * l j + 4 : ℝ) • $ez - $eW) ⊔ 0))
  have cut j : D ⊓ e j = F.z * (g j).1 := by rw [trim, ← inf_assoc, inf_of_le_left le]; rfl
  let s j : Multiset (Term P) := ((G j).map fun a => (⟨a.f.1, e j, ∏ i, X (a.u i).1⟩ : Term P)) +
    (Multiset.range (2 * l j + 5)).map fun i => (-1 : ℝ) • (⟨(patch π i).f, e j ⊓ (patch π i).e, (patch π i).Θ⟩ : Term P)
  have all j : ∀ t ∈ s j, (t.IsValid (m + 1) ∧ t.pull r = t) ∧ t.e ≤ e j := fun t both => by
    obtain mem | mem := Multiset.mem_add.1 both
    · obtain ⟨a, i, rfl⟩ := List.mem_map.1 mem
      have v : (Term.mk a.f.1 F.z (∏ i, X (a.u i).1)).IsValid (m + 1) := ⟨F.nonneg, a.f.2.bdd.imp fun _ => And.right, ⟨dz, mul_comm F.z _ ▸ Setup.tame_div a.f.2.one⟩,
        Subalgebra.prod_mem (R := ℝ) (t := .univ) _ fun i _ => MvPolynomial.X_mem_supported.2 (Setup.tame_div (a.u i).2),
        by simpa using MvPolynomial.IsHomogeneous.prod .univ _ _ fun i _ => MvPolynomial.isHomogeneous_X ℝ (a.u i).1⟩
      replace v := Term.IsValid.inf (t := ⟨a.f.1, (2 * l j + 4 : ℝ) • F.z, ∏ i, X (a.u i).1⟩)
        ⟨(pe j).trans (low j), v.2, ⟨Submodule.smul_mem _ _ dz, (mul_smul_comm (2 * l j + 4 : ℝ) a.f.1 F.z).symm ▸ Submodule.smul_mem _ _ v.3.2⟩, v.4, v.5⟩ (de j) (pe j)
      exact ⟨⟨by simpa only [inf_of_le_left (low j)] using v, by simp [Term.pull, keep, (plain j a i).1, (plain j a i).2]⟩, le_rfl⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 mem
    exact ⟨⟨((valid i).1.inf (de j) (pe j)).smul _, Term.pull_smul.trans (congrArg _ (congrArg₂ (fun (t : Term P) e => Term.mk t.f (e ⊓ t.e) t.Θ) (valid i).2 (keep j)))⟩, inf_le_left⟩
  have each j : ∀ t ∈ (Multiset.range (2 * l j + 5)).map (patch π) + s j, t.IsValid (m + 1) ∧ t.pull r = t := fun t i =>
    (Multiset.mem_add.1 i).elim (fun i => let ⟨i, _, e⟩ := Multiset.mem_map.1 i; e ▸ valid i) (all j t · |>.1)
  refine ⟨⟨fun j => (Multiset.range (2 * l j + 5)).map (patch π) + s j⟩, funext fun j => ?_, fun j D E B c x y on => ?_, (each · · · |>.1),
    congrArg Class.mk (funext fun j => (Multiset.map_congr rfl (each j · · |>.2)).trans (Multiset.map_id _)),
    fun j => ⟨_, by have := late j; omega, _, rfl, fun t i => ⟨_, (all j t i).2.trans (low j)⟩⟩⟩
  swap
  · have full {D : P → ℝ} (le : D ≤ W ⊔ 0) {p} (q : 0 < B p) : min (D p) (e j p) = D p :=
      min_eq_left (le_min (le p) ((le p).trans (max_le_max_right _ (by dsimp; linarith [(on p q).1]))))
    have green {D} (h : D ∈ (whole P).Div ∧ 0 ≤ D ∧ D ≤ W ⊔ 0) i := Term.toChow_eq (G := B) 1 (((valid i).1.inf (de j) (pe j)).first h.1 h.2.1) ((valid i).1.first h.1 h.2.1) rfl
      fun p q => by simp [Term.first, ← min_assoc, full h.2.2 q]
    simp only [Class.poly, s, Multiset.map_add, Multiset.sum_add, map_add, map_multiset_sum, Multiset.map_map, Function.comp_def, Term.smul_poly, neg_smul, one_smul, map_neg, green x,
      green y, Multiset.sum_map_neg, add_add_neg_cancel'_right, Multiset.smul_sum]
    refine congrArg _ (Multiset.map_congr rfl fun t i => ?_)
    have v := (all j t (Multiset.mem_add.2 (.inl i))).1.1
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 i
    exact Term.toChow_eq c (v.first x.1 x.2.1) (v.first y.1 y.2.1) rfl fun p q => by dsimp only [Term.first, Pi.mul_apply, Pi.inf_apply]; rw [full x.2.2 q, full y.2.2 q, (on p q).2]; ring
  rw [formula, add_comm (_ - _), sub_eq_add_neg]
  simp only [Class.poly, s, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_coe, Multiset.sum_coe, List.map_map, Function.comp_def, patch_poly, Term.smul_poly]
  refine congrArg₂ _ rfl (congrArg₂ _ (by simp [Norm.poly, Term.poly, Term.first, cut, mul_comm, mul_left_comm]) (.trans ?_ (Finset.sum_neg_distrib ..)))
  exact Finset.sum_congr (s₁ := .range _) rfl fun i _ => by simp [Term.poly, Term.first, ← inf_assoc, cut, Patches.cycle, show patch π i = ⟨_, _, π.c i • π.Θ i⟩ from rfl]

end FormsAsCovers.Summit.Exact
