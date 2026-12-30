import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Data.Finsupp.Order

noncomputable section

namespace Grand

open MeasureTheory Set
open scoped NNReal

structure CappedLatticeSystems (X : Type) [TopologicalSpace X] where
  Sys : Type
  deg : Sys → ℝ
  deg_nonneg (S) : 0 ≤ deg S
  Basic : Type
  sys : Basic → Sys
  fn : Basic → C(X, ℝ)
  trap : Basic → Set X → ℝ
  basicInnerMassNonneg (b Z) : 0 ≤ trap b Z
  capturedWeight_mono (b) : Monotone (trap b)

namespace CappedLatticeSystems

variable {X : Type} [TopologicalSpace X] (W : CappedLatticeSystems X)

open Classical in
def minTrap (f g : C(X, ℝ)) (t : Set X → ℝ) (Z : Set X) : ℝ := if {x | g x ≤ f x} ⊆ Z then t Z else 0

inductive Has : (W.Sys →₀ ℝ≥0) → C(X, ℝ) → (Set X → ℝ) → Prop
  | plain (σ) (c : ℝ) : Has σ (.const X c) 0
  | basic (b) : Has (.single (W.sys b) 1) (W.fn b) (W.trap b)
  | add {σ f t σ' f' t'} : Has σ f t → Has σ' f' t' → Has (σ + σ') (f + f') (t + t')
  | smul (c : ℝ≥0) {σ f t} : Has σ f t → Has (c • σ) (c • f) (c • t)
  | inf {σ f t σ' f' t'} : Has σ f t → Has σ' f' t' → Has (σ ⊔ σ') (f ⊓ f') (minTrap f f' t ⊔ minTrap f' f t')

@[ext] structure Weight where
  sys : W.Sys →₀ ℝ≥0
  fn : C(X, ℝ)
  trap : Set X → ℝ
  has : W.Has sys fn trap

instance : CoeFun W.Weight fun _ => X → ℝ := ⟨fun u => u.fn⟩

def degree : (W.Sys →₀ ℝ≥0) →ₗ[ℝ≥0] ℝ := Finsupp.linearCombination ℝ≥0 W.deg

@[simps] def plain (σ : W.Sys →₀ ℝ≥0) (c : ℝ) : W.Weight := ⟨_, _, _, .plain σ c⟩

@[simps] def basic (b : W.Basic) : W.Weight := ⟨_, _, _, .basic b⟩

@[simp] theorem degree_single (S) (c : ℝ≥0) : W.degree (.single S c) = c * W.deg S := by simp [degree, NNReal.smul_def]

@[simp] theorem degree_nonneg (σ) : 0 ≤ W.degree σ := Finset.sum_nonneg fun S _ => mul_nonneg (σ S).2 (W.deg_nonneg S)

@[gcongr] theorem degree_mono {σ τ} (h : σ ≤ τ) : W.degree σ ≤ W.degree τ := by
  obtain ⟨ρ, rfl⟩ := exists_add_of_le h
  simp

namespace Weight

variable {W} (u w : W.Weight) (c : ℝ≥0) {Z Z' : Set X} {I : Type*}

instance instZero : Zero W.Weight := ⟨W.plain 0 0⟩
instance instAdd : Add W.Weight := ⟨fun u w => ⟨_, _, _, u.has.add w.has⟩⟩
instance : SMul ℝ≥0 W.Weight := ⟨fun c u => ⟨_, _, _, u.has.smul c⟩⟩

instance : Min W.Weight := ⟨fun u w => ⟨_, _, _, u.has.inf w.has⟩⟩

@[simp] theorem zero_sys : (0 : W.Weight).sys = 0 := rfl
@[simp] theorem zero_fn : (0 : W.Weight).fn = 0 := rfl
@[simp] theorem trap_zero : (0 : W.Weight).trap = 0 := rfl
@[simp] theorem add_sys : (u + w).sys = u.sys + w.sys := rfl
@[simp] theorem add_fn : (u + w).fn = u.fn + w.fn := rfl
@[simp] theorem trap_add : (u + w).trap = u.trap + w.trap := rfl
@[simp] theorem smul_sys : (c • u).sys = c • u.sys := rfl
@[simp] theorem smul_fn : (c • u).fn = (c : ℝ) • u.fn := rfl
@[simp] theorem trap_smul : (c • u).trap = (c : ℝ) • u.trap := rfl
@[simp] theorem min_sys : (min u w).sys = u.sys ⊔ w.sys := rfl
@[simp] theorem min_fn : (min u w).fn = u.fn ⊓ w.fn := rfl
theorem trap_min_eq_max : (min u w).trap Z = max (minTrap u.fn w.fn u.trap Z) (minTrap w.fn u.fn w.trap Z) := rfl

instance instAddCommMonoid : AddCommMonoid W.Weight where
  add_assoc _ _ _ := Weight.ext (add_assoc ..) (add_assoc ..) (add_assoc ..)
  add_comm _ _ := Weight.ext (add_comm ..) (add_comm ..) (add_comm ..)
  zero_add _ := Weight.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := Weight.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec

instance : Module ℝ≥0 W.Weight where
  one_smul _ := Weight.ext (one_smul ..) (one_smul ..) (one_smul ..)
  mul_smul _ _ _ := Weight.ext (mul_smul ..) (mul_smul ..) (mul_smul ..)
  smul_zero _ := Weight.ext (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := Weight.ext (smul_add ..) (smul_add ..) (smul_add ..)
  add_smul _ _ _ := Weight.ext (add_smul ..) (add_smul ..) (add_smul ..)
  zero_smul _ := Weight.ext (zero_smul ..) (zero_smul ..) (zero_smul ..)

protected theorem min_comm : min u w = min w u := Weight.ext (sup_comm ..) (inf_comm ..) (sup_comm ..)

def deg : ℝ := W.degree u.sys

@[simp] theorem deg_nonneg : 0 ≤ u.deg := W.degree_nonneg _
@[simp] theorem zero_deg : (0 : W.Weight).deg = 0 := map_zero W.degree
@[simp] theorem add_deg : (u + w).deg = u.deg + w.deg := map_add W.degree ..
@[simp] theorem smul_deg : (c • u).deg = c * u.deg := map_smul W.degree ..
@[simp] theorem plain_deg (σ t) : (W.plain σ t).deg = W.degree σ := rfl
@[simp] theorem basic_deg (b) : (W.basic b).deg = W.deg (W.sys b) := by simp [deg]

theorem min_deg (h : w.sys ≤ u.sys) : (min u w).deg = u.deg := by simp [deg, h]

theorem min_deg_le : (min u w).deg ≤ u.deg + w.deg := (W.degree_mono (sup_le le_self_add le_add_self)).trans_eq (add_deg u w)

section
variable (s : Finset I) (u : I → W.Weight)

@[simp] theorem sum_sys : (∑ i ∈ s, u i).sys = ∑ i ∈ s, (u i).sys := map_sum (⟨⟨sys, rfl⟩, add_sys⟩ : W.Weight →+ _) ..
@[simp] theorem sum_fn : (∑ i ∈ s, u i).fn = ∑ i ∈ s, (u i).fn := map_sum (⟨⟨fn, rfl⟩, add_fn⟩ : W.Weight →+ _) ..
@[simp] theorem trap_sum : (∑ i ∈ s, u i).trap = ∑ i ∈ s, (u i).trap := map_sum (⟨⟨trap, rfl⟩, trap_add⟩ : W.Weight →+ _) ..
@[simp] theorem sum_deg : (∑ i ∈ s, u i).deg = ∑ i ∈ s, (u i).deg := map_sum (⟨⟨deg, zero_deg⟩, add_deg⟩ : W.Weight →+ _) ..
end

@[simp] theorem capturedWeight_nonneg (Z) : 0 ≤ u.trap Z := by
  obtain ⟨σ, f, t, h⟩ := u
  dsimp only
  induction h with
  | plain => rfl
  | basic => exact W.basicInnerMassNonneg ..
  | add _ _ a b => exact add_nonneg a b
  | smul c _ a => exact mul_nonneg c.2 a
  | inf _ _ a => exact le_max_of_le_left (by unfold minTrap; split <;> simp [a])

@[gcongr] theorem capturedWeight_mono (l : Z ⊆ Z') : u.trap Z ≤ u.trap Z' := by
  have k {σ f t} (g) (h : W.Has σ f t) (a : t Z ≤ t Z') : minTrap f g t Z ≤ minTrap f g t Z' := by
    have := capturedWeight_nonneg ⟨σ, f, t, h⟩ Z'
    unfold minTrap; split_ifs with p q
    exacts [a, (q (p.trans l)).elim, this, le_rfl]
  obtain ⟨σ, f, t, h⟩ := u
  dsimp only
  induction h with
  | plain => rfl
  | basic => exact W.capturedWeight_mono _ l
  | add _ _ a b => exact add_le_add a b
  | smul c _ a => exact mul_le_mul_of_nonneg_left a c.2
  | inf h h' a b => exact max_le_max (k _ h a) (k _ h' b)

theorem trap_le_trap_min_left (h : {x | w x ≤ u x} ⊆ Z) : u.trap Z ≤ (min u w).trap Z := le_max_of_le_left (ite_eq_left h).ge

theorem trap_le_trap_min_right (h : {x | u x ≤ w x} ⊆ Z) : w.trap Z ≤ (min u w).trap Z := le_max_of_le_right (ite_eq_left h).ge

structure Fits [MeasurableSpace X] (μ : Measure X) : Prop where
  finite : IsFiniteMeasure μ
  regular : μ.Regular
  total : μ.real univ = u.deg
  trap (A : Set X) : u.trap A ≤ μ.real A

end Weight

class ClosedPaths [MeasurableSpace X] : Prop where
  out : ∃ vol : W.Weight → ℝ, ∀ u u' : W.Weight, u.sys = u'.sys → ∃ μ, (u + u').Fits μ ∧ vol u - vol u' = ∫ x, (u x - u' x) ∂μ

end CappedLatticeSystems

end Grand
