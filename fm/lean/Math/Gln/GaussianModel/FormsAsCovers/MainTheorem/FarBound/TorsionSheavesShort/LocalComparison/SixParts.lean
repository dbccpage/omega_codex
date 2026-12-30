import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.PencilLifts

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Lift
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Worlds Finset
open FormsAsCovers.Bound.Flat (Values)
open scoped Grand.GradedComplexes

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} [Ring R] [BigLength R] {D : Support A} {μ a s : ℝ}

namespace Support

theorem IsTest.neg {t : 𝔸.Mod R → ℝ} (h : D.IsTest t) : D.IsTest (-t) :=
  ⟨fun _ _ _ e x y z => (congrArg (-·) (h.add e x y z)).trans (neg_add ..), fun _ x => by simpa using h.le x⟩

theorem lean_add (h : G) {X Y Z : 𝔸.Mod R} (e : IsExt X Y Z) : lean h Y = lean h X + lean h Z := by
  have chi g : Y.obj.chi g = X.obj.chi g + Z.obj.chi g := GenericFibreTheory.Test.additive_chi g e
  simp only [lean, charge, chi, Complex.ofReal_add, mul_add, sum_add_distrib, Complex.add_re]

theorem isTest_zero (D : Support A) : D.IsTest (R := R) 0 := ⟨by simp, fun X _ => by simpa using size_nonneg D.h X⟩

theorem isTest_tilt [Algebra ℚ R] (D : Support A) {t : 𝔸.Mod R → ℝ} (add : ∀ ⦃X Y Z⦄, IsExt X Y Z → D.Has X → D.Has Y → D.Has Z → t Y = t X + t Z)
    (le : ∀ ⦃X⦄, D.Has X → |t X| ≤ a * size D.h X) (tiny : huge r * (|s| * a + |μ| * huge r) ≤ 1) : D.IsTest fun X => s * t X - μ * lean D.h X := by
  refine ⟨fun X Y Z e x y z => by rw [add e x y z, lean_add _ e]; ring, fun X x => ?_⟩
  have p := huge_pos (r := r); have z := size_nonneg D.h X; have c := C_pos (r := r)
  have big : (numbers r).C ≤ huge r := by linarith [le_huge (r := r) (n := 1)]
  grw [abs_sub, abs_mul, abs_mul, D.abs_lean_le, (D.window R).mass_le, big, le x]; linear_combination size D.h X * tiny

abbrev raise (D : Support A) (h : G) (le : h - D.h ∈ A.nef) : Support A := { D with
  h
  ample := D.ample.imp fun _ => .imp_right fun m => by simpa using add_mem le m
  small := fun y m => ((D.small y m).add (.zero (A.nef.smul_mem (inv_pos.2 (huge_pos (r := r))).le le))).congr (by module) (add_zero _) }

end Support

def first : Fin 3 ↪ Fin 3 × Bool := .sectL _ true

variable (D) (t : Fin 3 → ∀ V : Values, 𝔸.Mod V.R → ℝ) (test : ∀ c V, D.IsTest (t c V))

def six : Fin 3 × Bool → Worlds.Part A
  | (c, true) => ⟨D, t c, test c⟩
  | (c, false) => ⟨D, -t c, fun V => (test c V).neg⟩

@[simp] theorem six_D : ∀ k, (six D t test k).D = D | (_, true) | (_, false) => rfl

open Classical in
def sixPartsOrZero : Fin 3 × Bool → Worlds.Part A := six D (fun c => if ∀ V, D.IsTest (t c V) then t c else 0) fun c => by split_ifs with h; exacts [h, fun _ => D.isTest_zero]

theorem sixPartsOrZero_eq : sixPartsOrZero D t = six D t test := by unfold sixPartsOrZero; congr 1; exact funext fun c => if_pos (test c)

variable (r) in
def coefficient (j : ℕ) : ℝ := ∑ n : Fin (r + 1) with n.1 + (numbers r).o = j, 6 * ((numbers r).z n).re

theorem sums_six {L : ℕ} (far : (numbers r).N < L) {𝒰 𝒩} (sub : D.charts ⊆ 𝒰)
    (has : ∀ {V : Values} {Q : 𝔸.Mod V.R}, Inv 𝒰 Q → (∀ q ∈ 𝒩, ∃ n : ℕ, Grand.GradedComplexes.Kills (Chart.s (Sigma.fst q) q.2 ^ n) (𝟙 Q.obj)) → D.Has Q) :
    Line.Sums L D.h 𝒰 (six D t test) (coefficient r) 𝒩 := by
  refine ⟨by simp, by simpa, fun a b _ => by simpa using has a b, fun {V Q} _ => ?_⟩
  have order := (numbers r).order
  simp only [coefficient, sum_mul]
  rw [sum_congr rfl fun j _ => sum_congr rfl fun (n : Fin (r + 1)) m => congrArg (fun j : ℕ => 6 * ((numbers r).z n).re * Q.obj.chi (j • D.h)) (mem_filter.1 m).2.symm,
    sum_fiberwise_of_maps_to fun n _ => mem_Ico.2 (by omega)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, six, Pi.neg_apply, add_add_add_comm _ (t ..), add_neg_cancel, charge, Complex.re_sum, Complex.re_mul_ofReal, add_smul,
    mul_assoc, ← mul_sum, sum_const, card_univ, Fintype.card_fin]
  ring

theorem below_of_near {u v : ∀ V : Values, 𝔸.Mod V.R → ℝ} (pos : 0 ≤ a) (near : ∀ V Y, D.Has Y → u V Y - v V Y ≤ a * size D.h Y) (x y) :
    (Worlds.Part.mk D (fun V Y => u V Y - huge r * a * lean D.h Y) x).family.Below (Worlds.Part.mk D v y).family :=
  Worlds.Part.below _ _ rfl pos fun V Y k => by linarith [near V Y k]

end FormsAsCovers.Summit.Far.Lift
