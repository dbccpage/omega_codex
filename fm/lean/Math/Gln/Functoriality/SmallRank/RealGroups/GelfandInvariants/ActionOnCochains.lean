import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
def Eab (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ := Matrix.single a b 1
def hp {V : Type} [AddCommGroup V] [Module ℂ V] (D : Matrix (Fin N) (Fin N) ℂ → V → V) (h : Bool) (a b : Fin N) (v : V) : V :=
  (1 / 2 : ℂ) • (D (Eab a b) v + (if h then -Complex.I else Complex.I) • D (Complex.I • Eab a b) v)
def gelfandInvariant₂ {V : Type} [AddCommGroup V] [Module ℂ V] (D : Matrix (Fin N) (Fin N) ℂ → V → V) (h r : Bool) (k : ℕ) (v : V) : V :=
  ∑ i : Fin k → Fin N, (List.ofFn fun j : Fin k => if r then (i (finRotate k j), i j) else (i j, i (finRotate k j))).foldr
    (fun p u => hp D h p.1 p.2 u) v
def DLp (π : UnitaryContinuousRep (GC N)) (Z : Matrix (Fin N) (Fin N) ℂ) (v : π.E) : π.E := (SymmetricComplexGL N).DL π ⟨Z, Submodule.mem_top⟩ v
def zC (π : UnitaryContinuousRep (GC N)) (h r : Bool) (k : ℕ) (c : CH π δ) : CH π δ := (WithLp.equiv 2 _).symm fun p => gelfandInvariant₂ (DLp π) h r k (c p)
def cW (h r : Bool) (k : ℕ) : ℂ :=
  (gelfandInvariant₂ (fun Z (M : Matrix δ δ ℂ) => -(w.dW ⟨Z, Submodule.mem_top⟩)ᵀ * M) h r k 1).trace / (Fintype.card δ : ℂ)
def GelfandInvariantAdjoint : Prop := ∀ (π : UnitaryContinuousRep (GC N)) (h r : Bool) (k : ℕ) (v u : π.E), (SymmetricComplexGL N).SmV π v → (SymmetricComplexGL N).SmV π u →
  ⟪gelfandInvariant₂ (DLp π) h r k v, u⟫_ℂ = (-1 : ℂ) ^ k * ⟪v, gelfandInvariant₂ (DLp π) (!h) (!r) k u⟫_ℂ
def GelfandInvariantWignerHomotopy : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)), μ.IsHaarMeasure →
  ∀ (h r : Bool) (k : ℕ),
  gelfandInvariant₂ (fun Z (M : Matrix δ δ ℂ) => -(w.dW ⟨Z, Submodule.mem_top⟩)ᵀ * M) h r k 1 = cW w h r k • (1 : Matrix δ δ ℂ) →
  ∀ (A : GC N → CochainMatrix N δ), Chain w A → ∃ A' hh, Chain w A' ∧ Ker w hh ∧ LowersDegreeByOne hh ∧
    (∀ x, A' x - cW w h r k • A x = dK w 1 hh x) ∧
    ∀ (π : UnitaryContinuousRep (GC N)) (c : CH π δ), c ∈ CoK w π → SmC π c → opF μ π A' c = opF μ π A (zC π h r k c)
def NelsonCochainBound : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (h r : Bool) (k : ℕ), ∃ (C : ℝ) (m : ℕ),
  ∀ (π : UnitaryContinuousRep (GC N)) (c : CH π δ), c ∈ CoK w π → (∀ j ≤ m, SmC π ((fun x => x + Lap w π x)^[j] c)) →
    ‖zC π h r k c‖ ≤ C * ‖(fun x => x + Lap w π x)^[m] c‖
end TwistedTraceFormula
end
end
section
open Matrix Filter Topology LocalHarmonicAnalysis
open scoped InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange
variable {N : ℕ}
namespace GelfandInvariantAction₂
def wl {ι : Type} (r : Bool) (k : ℕ) (i : Fin k → ι) : List (ι × ι) :=
  List.ofFn fun j : Fin k => if r then (i (finRotate k j), i j) else (i j, i (finRotate k j))
theorem gel_eq_sum_foldr {V : Type} [AddCommGroup V] [Module ℂ V] (D : Matrix (Fin N) (Fin N) ℂ → V → V) (h r : Bool) (k : ℕ) (v : V) :
    gelfandInvariant₂ D h r k v = ∑ i : Fin k → Fin N, (wl r k i).foldr (fun p u => hp D h p.1 p.2 u) v := rfl
theorem rot_rev : ∀ {k : ℕ} (j : Fin k), finRotate k (Fin.rev (finRotate k j)) = Fin.rev j
  | 0, j => j.elim0
  | n + 1, j => by
    apply Fin.ext
    simp only [coe_finRotate, Fin.val_rev, Fin.ext_iff, Fin.val_last]
    have := j.2
    split_ifs <;> simp_all <;> omega
def sg (k : ℕ) : Equiv.Perm (Fin k) := Fin.revPerm.trans (finRotate k)
theorem ofFn_rev {α : Type} {k : ℕ} (f : Fin k → α) : (List.ofFn f).reverse = List.ofFn (f ∘ Fin.rev) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_reverse, List.getElem_ofFn, Function.comp]
  congr 1
  apply Fin.ext
  simp only [List.length_ofFn, Fin.val_rev] at *
  omega
theorem reverse_wl {ι : Type} (r : Bool) (k : ℕ) (i : Fin k → ι) : (wl r k i).reverse = wl (!r) k (i ∘ sg k) := by
  simp only [wl, ofFn_rev]
  congr 1; funext j
  have e1 : sg k (finRotate k j) = Fin.rev j := rot_rev j
  have e2 : sg k j = finRotate k (Fin.rev j) := rfl
  cases r <;> simp only [Function.comp_apply, e1, e2] <;> simp
theorem sum_rev {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M] (r : Bool) (k : ℕ) (f : List (ι × ι) → M) :
    ∑ i : Fin k → ι, f (wl r k i).reverse = ∑ i : Fin k → ι, f (wl (!r) k i) := by
  simp only [reverse_wl]
  exact Equiv.sum_comp (Equiv.arrowCongr (sg k).symm (Equiv.refl ι)) fun i => f (wl (!r) k i)
variable (π : UnitaryContinuousRep (GC N))
theorem hp_mem (h : Bool) (a b : Fin N) {v : π.E} (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) : hp (DLp π) h a b v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ (SmoothVectorEstimates.DL_mem_smooth hv _) (Submodule.smul_mem _ _ (SmoothVectorEstimates.DL_mem_smooth hv _)))
theorem inner_derivedRep_skew (Z : Matrix (Fin N) (Fin N) ℂ) {v u : π.E} (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) (hu : u ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) :
    ⟪DLp π Z v, u⟫_ℂ = -⟪v, DLp π Z u⟫_ℂ := SmoothVectorEstimates.skew _ ⟨v, hv⟩ ⟨u, hu⟩
theorem hp_adj (h : Bool) (a b : Fin N) {v u : π.E} (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) (hu : u ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) :
    ⟪hp (DLp π) h a b v, u⟫_ℂ = -⟪v, hp (DLp π) (!h) a b u⟫_ℂ := by
  simp only [hp, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_derivedRep_skew π _ hv hu]
  cases h <;> simp [map_ofNat] <;> ring
theorem fold_mem (h : Bool) (l : List (Fin N × Fin N)) {v : π.E} (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) :
    l.foldr (fun p u => hp (DLp π) h p.1 p.2 u) v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π := by
  induction l with
  | nil => exact hv
  | cons p t ih => exact hp_mem π h _ _ ih
theorem fold_adj (h : Bool) (l : List (Fin N × Fin N)) {v u : π.E} (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) (hu : u ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) :
    ⟪l.foldr (fun p u => hp (DLp π) h p.1 p.2 u) v, u⟫_ℂ =
      (-1 : ℂ) ^ l.length * ⟪v, l.reverse.foldr (fun p u => hp (DLp π) (!h) p.1 p.2 u) u⟫_ℂ := by
  induction l generalizing u with
  | nil => simp
  | cons p t ih =>
    simp only [List.foldr_cons, List.reverse_cons, List.foldr_append, List.foldr_nil, List.length_cons]
    rw [hp_adj π h _ _ (fold_mem π h t hv) hu, ih (hp_mem π _ _ _ hu), pow_succ]
    ring
end GelfandInvariantAction₂
open GelfandInvariantAction₂
theorem zAdj : GelfandInvariantAdjoint (N := N) := by
  intro π h r k v u hv hu
  simp only [gel_eq_sum_foldr, sum_inner, inner_sum, Finset.mul_sum]
  rw [← sum_rev r k fun l => (-1 : ℂ) ^ k * ⟪v, l.foldr (fun p u => hp (DLp π) (!h) p.1 p.2 u) u⟫_ℂ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fold_adj π h _ hv hu]
  simp [wl]
end TwistedTraceFormula
end
end
