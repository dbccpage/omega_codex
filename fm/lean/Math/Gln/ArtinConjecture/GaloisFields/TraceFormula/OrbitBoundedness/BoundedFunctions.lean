import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Analysis.Normed.Field.Basic
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.OrbitBoundedCoordinates

variable {α K : Type} [NormedField K] (s : Set α)

def Bd (f : α → K) : Prop := ∃ C : ℝ, ∀ x ∈ s, ‖f x‖ ≤ C

def HasBoundedEntriesOn {m l : Type} (A : α → Matrix m l K) : Prop := ∀ i c, Bd s (fun x => A x i c)

variable {s}

theorem bd_const (k : K) : Bd s (fun _ => k) := ⟨‖k‖, fun _ _ => le_rfl⟩

theorem Bd.congr {f g : α → K} (hg : Bd s g) (h : ∀ x ∈ s, f x = g x) : Bd s f := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨C, fun x hx => by rw [h x hx]; exact hC x hx⟩

theorem Bd.add {f g : α → K} (hf : Bd s f) (hg : Bd s g) : Bd s (fun x => f x + g x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun x hx => (norm_add_le _ _).trans (add_le_add (hC x hx) (hD x hx))⟩

theorem Bd.neg {f : α → K} (hf : Bd s f) : Bd s (fun x => -f x) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun x hx => by rw [norm_neg]; exact hC x hx⟩

theorem Bd.sub {f g : α → K} (hf : Bd s f) (hg : Bd s g) : Bd s (fun x => f x - g x) :=
  (hf.add hg.neg).congr fun x _ => sub_eq_add_neg _ _

theorem Bd.mul {f g : α → K} (hf : Bd s f) (hg : Bd s g) : Bd s (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨max C 0 * max D 0, fun x hx => ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((hC x hx).trans (le_max_left _ _)) ((hD x hx).trans (le_max_left _ _)) (norm_nonneg _)
    (le_max_right _ _)

theorem Bd.of_mul_const {f : α → K} (c : K) (hf : Bd s (fun x => f x * c)) (hc : c ≠ 0) : Bd s f :=
  (hf.mul (bd_const c⁻¹)).congr fun x _ => by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]

theorem bounded_finset_sum {ι : Type} (t : Finset ι) (f : ι → α → K) (h : ∀ i ∈ t, Bd s (f i)) :
    Bd s (fun x => ∑ i ∈ t, f i x) := by
  choose! C hC using h
  exact ⟨∑ i ∈ t, C i, fun x hx => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hC i hi x hx)⟩

theorem bd_sum {ι : Type} [Fintype ι] (f : ι → α → K) (h : ∀ i, Bd s (f i)) : Bd s (fun x => ∑ i, f i x) :=
  bounded_finset_sum _ f fun i _ => h i

theorem bd_prod {ι : Type} [Fintype ι] (f : ι → α → K) (h : ∀ i, Bd s (f i)) : Bd s (fun x => ∏ i, f i x) := by
  choose C hC using h
  refine ⟨∏ i, max (C i) 0, fun x hx => ?_⟩
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => (hC i x hx).trans (le_max_left _ _)

theorem hasBoundedEntriesOn_const {m l : Type} (A : Matrix m l K) : HasBoundedEntriesOn s (fun _ => A) := fun _ _ => bd_const _

theorem HasBoundedEntriesOn.mul {m l p : Type} [Fintype l] {A : α → Matrix m l K} {B : α → Matrix l p K} (hA : HasBoundedEntriesOn s A)
    (hB : HasBoundedEntriesOn s B) : HasBoundedEntriesOn s (fun x => A x * B x) := fun i c =>
  (bd_sum _ fun k => (hA i k).mul (hB k c)).congr fun x _ => Matrix.mul_apply

theorem HasBoundedEntriesOn.sub {m l : Type} {A B : α → Matrix m l K} (hA : HasBoundedEntriesOn s A) (hB : HasBoundedEntriesOn s B) :
    HasBoundedEntriesOn s (fun x => A x - B x) := fun i c => ((hA i c).sub (hB i c)).congr fun x _ => Matrix.sub_apply _ _ _ _

theorem HasBoundedEntriesOn.congr {m l : Type} {A B : α → Matrix m l K} (hB : HasBoundedEntriesOn s B) (h : ∀ x ∈ s, A x = B x) : HasBoundedEntriesOn s A :=
  fun i c => (hB i c).congr fun x hx => by rw [h x hx]

theorem HasBoundedEntriesOn.det {m : Type} [Fintype m] [DecidableEq m] {A : α → Matrix m m K} (hA : HasBoundedEntriesOn s A) :
    Bd s (fun x => (A x).det) :=
  (bd_sum _ fun σ : Equiv.Perm m => (bd_const _).mul (bd_prod _ fun i => hA (σ i) i)).congr fun x _ => Matrix.det_apply' _

theorem HasBoundedEntriesOn.adj {m : Type} [Fintype m] [DecidableEq m] {A : α → Matrix m m K} (hA : HasBoundedEntriesOn s A) :
    HasBoundedEntriesOn s (fun x => (A x).adjugate) := by
  intro i c
  refine (HasBoundedEntriesOn.det (A := fun x => (A x).updateRow c (Pi.single i (1 : K))) fun a b => ?_).congr
    fun x _ => Matrix.adjugate_apply _ _ _
  by_cases h : a = c
  · subst h
    refine (bd_const ((Pi.single i (1 : K) : m → K) b)).congr fun x _ => ?_
    beta_reduce
    rw [Matrix.updateRow_self]
  · exact (hA a b).congr fun x _ => by beta_reduce; rw [Matrix.updateRow_ne h]

theorem HasBoundedEntriesOn.inv {m : Type} [Fintype m] [DecidableEq m] {A : α → Matrix m m K} (hA : HasBoundedEntriesOn s A) (d : K)
    (hd : ∀ x ∈ s, (A x).det = d) : HasBoundedEntriesOn s (fun x => (A x)⁻¹) := fun i c =>
  ((bd_const (Ring.inverse d)).mul (hA.adj i c)).congr fun x hx => by
    beta_reduce; rw [Matrix.inv_def, hd x hx, Matrix.smul_apply, smul_eq_mul]

theorem bd_unif {ι : Type} [Finite ι] (f : α → ι → K) (h : ∀ t, Bd s (fun x => f x t)) :
    ∃ C : ℝ, ∀ x ∈ s, ∀ t, ‖f x t‖ ≤ C := by
  have := Fintype.ofFinite ι
  choose C hC using h
  exact ⟨∑ t, max (C t) 0, fun x hx t => (hC t x hx).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f := fun t => max (C t) 0) (fun t _ => le_max_right _ _) (Finset.mem_univ t)))⟩

end ArtinGaloisProofs.OrbitBoundedCoordinates
