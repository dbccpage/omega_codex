import Gln.Functoriality.SmallRank.LieTheory.CommutingSL2.LowestWeight
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
section
open scoped InnerProductSpace
open UnitaryBaseChange Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
variable {ι I V : Type} [Fintype ι] [LinearOrder ι] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
def mE (B : Matrix (Finset ι) (Finset ι) ℂ) : Module.End ℂ (Finset ι → V) where
  toFun c P := ∑ Q, B P Q • c Q
  map_add' c c' := by ext P; simp [Finset.sum_add_distrib]
  map_smul' z c := by ext P; simp [Finset.smul_sum, smul_comm z]
def mL (A : Module.End ℂ V) : Module.End ℂ (Finset ι → V) where
  toFun c P := A (c P)
  map_add' c c' := by ext P; simp
  map_smul' z c := by ext P; simp
theorem mE_apply (B : Matrix (Finset ι) (Finset ι) ℂ) (c : Finset ι → V) (P) : mE B c P = ∑ Q, B P Q • c Q := rfl
theorem mL_apply_eq (A : Module.End ℂ V) (c : Finset ι → V) (P) : mL A c P = A (c P) := rfl
theorem exteriorMatrixEnd_mul (B B' : Matrix (Finset ι) (Finset ι) ℂ) : (mE (B * B') : Module.End ℂ (Finset ι → V)) = mE B * mE B' :=
  LinearMap.ext fun c => funext fun P => by
    simp only [mE_apply, Module.End.mul_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
theorem mE_matrix_add (B B' : Matrix (Finset ι) (Finset ι) ℂ) : (mE (B + B') : Module.End ℂ (Finset ι → V)) = mE B + mE B' :=
  LinearMap.ext fun c => funext fun P => by
    simp [mE_apply, add_smul, Finset.sum_add_distrib]
theorem mE_matrix_sub (B B' : Matrix (Finset ι) (Finset ι) ℂ) : (mE (B - B') : Module.End ℂ (Finset ι → V)) = mE B - mE B' :=
  LinearMap.ext fun c => funext fun P => by
    simp [mE_apply, sub_smul, Finset.sum_sub_distrib]
theorem mE_matrix_smul (z : ℂ) (B : Matrix (Finset ι) (Finset ι) ℂ) : (mE (z • B) : Module.End ℂ (Finset ι → V)) = z • mE B :=
  LinearMap.ext fun c => funext fun P => by
    simp [mE_apply, Finset.smul_sum, smul_smul]
theorem exteriorMatrixEnd_sum {J : Type} (s : Finset J) (B : J → Matrix (Finset ι) (Finset ι) ℂ) :
    (mE (∑ j ∈ s, B j) : Module.End ℂ (Finset ι → V)) = ∑ j ∈ s, mE (B j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact LinearMap.ext fun c => funext fun P => by simp [mE_apply]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, mE_matrix_add, ih]
theorem exteriorMatrixEnd_one : (mE (1 : Matrix (Finset ι) (Finset ι) ℂ) : Module.End ℂ (Finset ι → V)) = 1 :=
  LinearMap.ext fun c => funext fun P => by
    simp [mE_apply, Matrix.one_apply]
theorem mE_matrix_zero : (mE (0 : Matrix (Finset ι) (Finset ι) ℂ) : Module.End ℂ (Finset ι → V)) = 0 :=
  LinearMap.ext fun c => funext fun P => by
    simp [mE_apply]
theorem coefficientEnd_mul (A B : Module.End ℂ V) : (mL (A * B) : Module.End ℂ (Finset ι → V)) = mL A * mL B := rfl
theorem mE_mL_comm (B : Matrix (Finset ι) (Finset ι) ℂ) (A : Module.End ℂ V) (c : Finset ι → V) : mE B (mL A c) = mL A (mE B c) :=
  funext fun P => by simp [mE_apply, mL_apply_eq, map_sum]
theorem coefficientEnd_sum {J : Type} (s : Finset J) (A : J → Module.End ℂ V) (c : Finset ι → V) :
    mL (∑ j ∈ s, A j) c = ∑ j ∈ s, mL (A j) c := funext fun P => by simp [mL_apply_eq, LinearMap.sum_apply]
variable (V) in
abbrev ee (i : ι) : Module.End ℂ (Finset ι → V) := mE (eps ℂ i)
variable (V) in
abbrev ff (i : ι) : Module.End ℂ (Finset ι → V) := mE (eps ℂ i)ᵀ
theorem exteriorMul_anticomm (i j : ι) (c : Finset ι → V) : ee V i (ee V j c) = -ee V j (ee V i c) := by
  have := congrArg (fun B => (mE B : Module.End ℂ (Finset ι → V)) c) (eps_eps (R := ℂ) i j)
  simp only [mE_matrix_add, exteriorMatrixEnd_mul, mE_matrix_zero, LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply] at this
  exact eq_neg_of_add_eq_zero_left this
theorem ff_ee_anticommutation (i j : ι) (c : Finset ι → V) : ff V i (ee V j c) = (if j = i then c else 0) - ee V j (ff V i c) := by
  have := congrArg (fun B => (mE B : Module.End ℂ (Finset ι → V)) c) (eps_iota (R := ℂ) j i)
  simp only [mE_matrix_add, exteriorMatrixEnd_mul, LinearMap.add_apply, Module.End.mul_apply] at this
  rw [eq_sub_iff_add_eq, add_comm, this]
  split_ifs <;> simp [exteriorMatrixEnd_one, mE_matrix_zero]
theorem dLam_exteriorMul (M : Matrix ι ι ℂ) (k : ι) (c : Finset ι → V) :
    mE (dLam M) (ee V k c) = ee V k (mE (dLam M) c) + ∑ i, M i k • ee V i c := by
  have := congrArg (fun B => (mE B : Module.End ℂ (Finset ι → V)) c) (dLam_eps (R := ℂ) M k)
  simp only [mE_matrix_sub, exteriorMatrixEnd_mul, exteriorMatrixEnd_sum, mE_matrix_smul, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply] at this
  rw [← this]; abel
theorem mE_dLam_eq_sum (M : Matrix ι ι ℂ) (c : Finset ι → V) : mE (dLam M) c = ∑ i, ∑ j, M i j • ee V i (ff V j c) := by
  simp only [dLam, exteriorMatrixEnd_sum, mE_matrix_smul, exteriorMatrixEnd_mul, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
theorem exteriorMul_degree_succ (i : ι) {c : Finset ι → V} {k : ℕ} (h : ∀ P, P.card ≠ k → c P = 0) (P) (hP : P.card ≠ k + 1) : ee V i c P = 0 := by
  rw [mE_apply]
  refine Finset.sum_eq_zero fun Q _ => ?_
  by_cases e : eps ℂ i P Q = 0
  · rw [e, zero_smul]
  · have := eps_deg i P Q e
    rw [h Q (by omega), smul_zero]
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open scoped InnerProductSpace
open UnitaryBaseChange Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
variable {ι I V : Type} [Fintype ι] [LinearOrder ι] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace Tw
variable (T : Tw V)
def ops : Set (Module.End ℂ V) := {T.j0, T.jp, T.jm, T.c0, T.cp, T.cm}
abbrev cen : Subalgebra ℂ (Module.End ℂ V) := Subalgebra.centralizer ℂ T.ops
variable {T} {A : Module.End ℂ V}
theorem cm_j0 (h : A ∈ T.cen) : T.j0 * A = A * T.j0 := (Subalgebra.mem_centralizer_iff ℂ).1 h _ (by simp [ops])
theorem jp_comm_of_mem_cen (h : A ∈ T.cen) : T.jp * A = A * T.jp := (Subalgebra.mem_centralizer_iff ℂ).1 h _ (by simp [ops])
theorem jm_comm_of_mem_cen (h : A ∈ T.cen) : T.jm * A = A * T.jm := (Subalgebra.mem_centralizer_iff ℂ).1 h _ (by simp [ops])
theorem cm_c0 (h : A ∈ T.cen) : T.c0 * A = A * T.c0 := (Subalgebra.mem_centralizer_iff ℂ).1 h _ (by simp [ops])
theorem cp_comm_of_mem_cen (h : A ∈ T.cen) : T.cp * A = A * T.cp := (Subalgebra.mem_centralizer_iff ℂ).1 h _ (by simp [ops])
theorem cm_cm (h : A ∈ T.cen) : T.cm * A = A * T.cm := (Subalgebra.mem_centralizer_iff ℂ).1 h _ (by simp [ops])
theorem Ph_comm_of_mem_cen (h : A ∈ T.cen) (Z : M2) : A * T.LoweringPolynomialOperator Z = T.LoweringPolynomialOperator Z * A := by
  have e := jm_comm_of_mem_cen h
  have e2 : A * (T.jm * T.jm) = T.jm * T.jm * A := by rw [← mul_assoc, ← e, mul_assoc, ← e, mul_assoc]
  simp only [LoweringPolynomialOperator, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, e2, ← e]
theorem mul_Po_comm_of_mem_cen (h : A ∈ T.cen) (Z : M2) : A * T.NoncompactPartAction Z = T.NoncompactPartAction Z * A := by
  simp only [NoncompactPartAction, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, cm_c0 h, cp_comm_of_mem_cen h, cm_cm h]
theorem mul_Jo_comm_of_mem_cen (h : A ∈ T.cen) (Z : M2) : A * T.CompactPartAction Z = T.CompactPartAction Z * A := by
  simp only [CompactPartAction, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, cm_j0 h, jp_comm_of_mem_cen h, jm_comm_of_mem_cen h]
variable {T' : Tw V}
theorem Ph_mem_cen_of_ops_subset (h : T'.ops ⊆ T.cen) (Z : M2) : T'.LoweringPolynomialOperator Z ∈ T.cen := by
  have m : T'.jm ∈ T.cen := h (by simp [ops])
  simp only [LoweringPolynomialOperator]
  exact Subalgebra.sub_mem _ (Subalgebra.sub_mem _ (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
    (Subalgebra.smul_mem _ m _)) (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ m m) _)
theorem Po_mem_cen (h : T'.ops ⊆ T.cen) (Z : M2) : T'.NoncompactPartAction Z ∈ T.cen := by
  simp only [NoncompactPartAction]
  exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.smul_mem _ (h (by simp [ops])) _)
    (Subalgebra.smul_mem _ (h (by simp [ops])) _)) (Subalgebra.smul_mem _ (h (by simp [ops])) _)
theorem Jo_mem_cen (h : T'.ops ⊆ T.cen) (Z : M2) : T'.CompactPartAction Z ∈ T.cen := by
  simp only [CompactPartAction]
  exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.smul_mem _ (h (by simp [ops])) _)
    (Subalgebra.smul_mem _ (h (by simp [ops])) _)) (Subalgebra.smul_mem _ (h (by simp [ops])) _)
variable (T)
def PhL : M2 →ₗ[ℂ] Module.End ℂ V where
  toFun := T.LoweringPolynomialOperator
  map_add' Z Z' := by simp only [LoweringPolynomialOperator, tt, Matrix.add_apply]; module
  map_smul' c Z := by simp only [LoweringPolynomialOperator, tt, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; module
theorem Ph_sum_smul {J : Type} (s : Finset J) (c : J → ℂ) (Z : J → M2) : T.LoweringPolynomialOperator (∑ j ∈ s, c j • Z j) = ∑ j ∈ s, c j • T.LoweringPolynomialOperator (Z j) := by
  show T.PhL _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul T.PhL _ _
def SpinOneVectors : Submodule ℂ V where
  carrier := {f | T.Gd f}
  zero_mem' := ⟨⟨by simp, by simp⟩, by simp [low]⟩
  add_mem' {a b} h h' := ⟨⟨by rw [map_add, h.hw.up, h'.hw.up, add_zero], by rw [map_add, h.hw.wt, h'.hw.wt, smul_add]⟩, by
    have e1 := h.lw
    have e2 := h'.lw
    simp only [low, map_add, smul_add] at e1 e2 ⊢
    rw [← add_zero (0 : V)]
    nth_rw 1 [← e1]
    rw [← e2]
    abel⟩
  smul_mem' c a h := ⟨⟨by rw [map_smul, h.hw.up, smul_zero], by rw [map_smul, h.hw.wt, smul_comm]⟩, by
    have e1 := h.lw
    simp only [low, map_smul] at e1 ⊢
    rw [smul_comm, ← smul_add, e1, smul_zero]⟩
variable {T}
theorem mem_spinOneVectors {f : V} : f ∈ T.SpinOneVectors ↔ T.Gd f := Iff.rfl
theorem apply_mem_spinOne_of_mem_cen (h : A ∈ T.cen) {f : V} (hf : f ∈ T.SpinOneVectors) : A f ∈ T.SpinOneVectors := by
  have a1 := fun x => LinearMap.congr_fun (jp_comm_of_mem_cen h) x
  have a2 := fun x => LinearMap.congr_fun (cm_j0 h) x
  have a3 := fun x => LinearMap.congr_fun (jm_comm_of_mem_cen h) x
  have a4 := fun x => LinearMap.congr_fun (cp_comm_of_mem_cen h) x
  have a5 := fun x => LinearMap.congr_fun (cm_cm h) x
  simp only [Module.End.mul_apply] at a1 a2 a3 a4 a5
  refine ⟨⟨by rw [a1, hf.hw.up, map_zero], by rw [a2, hf.hw.wt, map_smul]⟩, ?_⟩
  have e := congrArg A hf.lw
  simp only [low, map_add, map_smul, map_zero] at e ⊢
  rw [a5, a4, a3, a3]
  exact e
end Tw
structure PlacewiseSL2Data (ι I V : Type) [Fintype ι] [LinearOrder ι] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  pl : ι → I
  T : I → Tw V
  y : ι → M2
  κ : ℂ
  κ0 : κ ≠ 0
  ten : ∀ w a b c d, ∑ j ∈ Finset.univ.filter (pl · = w), y j a b * y j c d = κ * if a = d ∧ b = c then 1 else 0
  com : ∀ w w', w ≠ w' → (T w').ops ⊆ (T w).cen
namespace PlacewiseSL2Data
variable (D : PlacewiseSL2Data ι I V)
abbrev ats (w : I) : Finset ι := Finset.univ.filter (D.pl · = w)
abbrev Pi' (i : ι) : Module.End ℂ V := (D.T (D.pl i)).NoncompactPartAction (D.y i)
variable {D}
theorem sum_entry_zero_one_sq_eq_zero (w) : ∑ j ∈ D.ats w, D.y j 0 1 * D.y j 0 1 = 0 := by rw [D.ten]; simp
theorem C2 {w : I} {f : V} (h : (D.T w).Gd f) : ∑ j ∈ D.ats w, (D.T w).NoncompactPartAction (D.y j) ((D.T w).LoweringPolynomialOperator (D.y j) f) = 0 := by
  simp only [Tw.noncompactPartAction_Ph h, Tw.tt]
  have s1 : ∑ j ∈ D.ats w, D.y j 0 1 * D.y j 0 1 = 0 := by rw [D.ten]; simp
  have s2 : ∑ j ∈ D.ats w, ((D.y j 0 0 - D.y j 1 1) * D.y j 0 1 + D.y j 0 1 * (D.y j 0 0 - D.y j 1 1)) / 4 = 0 := by
    have : ∑ j ∈ D.ats w, ((D.y j 0 0 - D.y j 1 1) * D.y j 0 1 + D.y j 0 1 * (D.y j 0 0 - D.y j 1 1)) / 4 =
        (1 / 2) * ∑ j ∈ D.ats w, D.y j 0 0 * D.y j 0 1 - (1 / 2) * ∑ j ∈ D.ats w, D.y j 1 1 * D.y j 0 1 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, D.ten, D.ten]; simp
  have s3 : ∑ j ∈ D.ats w, ((D.y j 0 0 - D.y j 1 1) * (D.y j 0 0 - D.y j 1 1) - D.y j 0 1 * D.y j 1 0 - D.y j 1 0 * D.y j 0 1) / 12 = 0 := by
    have : ∑ j ∈ D.ats w, ((D.y j 0 0 - D.y j 1 1) * (D.y j 0 0 - D.y j 1 1) - D.y j 0 1 * D.y j 1 0 - D.y j 1 0 * D.y j 0 1) / 12 =
        (1 / 12) * ∑ j ∈ D.ats w, D.y j 0 0 * D.y j 0 0 - (2 / 12) * ∑ j ∈ D.ats w, D.y j 0 0 * D.y j 1 1 +
        (1 / 12) * ∑ j ∈ D.ats w, D.y j 1 1 * D.y j 1 1 - (2 / 12) * ∑ j ∈ D.ats w, D.y j 0 1 * D.y j 1 0 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, D.ten, D.ten, D.ten, D.ten]; simp; ring
  have s4 : ∑ j ∈ D.ats w, ((D.y j 0 0 - D.y j 1 1) * D.y j 1 0 + D.y j 1 0 * (D.y j 0 0 - D.y j 1 1)) / 24 = 0 := by
    have : ∑ j ∈ D.ats w, ((D.y j 0 0 - D.y j 1 1) * D.y j 1 0 + D.y j 1 0 * (D.y j 0 0 - D.y j 1 1)) / 24 =
        (1 / 12) * ∑ j ∈ D.ats w, D.y j 0 0 * D.y j 1 0 - (1 / 12) * ∑ j ∈ D.ats w, D.y j 1 1 * D.y j 1 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, D.ten, D.ten]; simp
  have s5 : ∑ j ∈ D.ats w, (D.y j 1 0 * D.y j 1 0) / 24 = 0 := by
    rw [← Finset.sum_div, D.ten]; simp
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, s1, s2, s3, s4, s5]
  simp
theorem diag_sum (w : I) : ∑ j ∈ D.ats w, (D.y j 0 0 - D.y j 1 1) • D.y j = D.κ • (!![1, 0; 0, -1] : M2) := by
  ext c d
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, D.ten]
  fin_cases c <;> fin_cases d <;> simp
end PlacewiseSL2Data
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open scoped InnerProductSpace
open UnitaryBaseChange Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
variable {ι I V K : Type} [Fintype ι] [LinearOrder ι] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace PlacewiseSL2Data
variable (D : PlacewiseSL2Data ι I V)
def SpinOneFormMul (w : I) (c : Finset ι → V) : Finset ι → V := ∑ j ∈ D.ats w, ee V j (mL ((D.T w).LoweringPolynomialOperator (D.y j)) c)
def dT (l : List I) (c : Finset ι → V) : Finset ι → V := ∑ i, if D.pl i ∈ l then ee V i (mL (D.Pi' i) c) else 0
def sT (l : List I) (c : Finset ι → V) : Finset ι → V := ∑ i, if D.pl i ∈ l then ff V i (mL (D.Pi' i) c) else 0
structure CompactDirections₂ (D : PlacewiseSL2Data ι I V) (K : Type) where
  X : K → M2
  pk : K → I
  M : K → Matrix ι ι ℂ
  anti : ∀ a i j, M a i j = -M a j i
  supp : ∀ a i j, D.pl j ≠ pk a → M a i j = 0
  br : ∀ a j, D.pl j = pk a → X a * D.y j - D.y j * X a = ∑ i ∈ D.ats (pk a), M a i j • D.y i
structure Inv (C : D.CompactDirections₂ K) (l : List I) (x : Finset ι → V) : Prop where
  gd : ∀ w, w ∉ l → ∀ P, x P ∈ (D.T w).SpinOneVectors
  ctr : ∀ j, D.pl j ∉ l → ff V j x = 0
  deg : ∀ P, P.card ≠ l.length → x P = 0
  ne : x ≠ 0
  cl : D.dT l x = 0
  co : D.sT l x = 0
  kk : ∀ a, C.pk a ∈ l → mE (dLam (C.M a)) x + mL ((D.T (C.pk a)).CompactPartAction (C.X a)) x = 0
  hz : ∀ z : ι → ℂ, (∀ w, (D.T w).LoweringPolynomialOperator (∑ j ∈ D.ats w, z j • D.y j) = 0) → ∑ k, z k • ff V k x = 0
variable {D}
theorem ff_Ew_anticommutator (w : I) (k : ι) (c : Finset ι → V) :
    ff V k (D.SpinOneFormMul w c) = (if D.pl k = w then mL ((D.T w).LoweringPolynomialOperator (D.y k)) c else 0) - D.SpinOneFormMul w (ff V k c) := by
  have e : ∀ j, ff V k (ee V j (mL ((D.T w).LoweringPolynomialOperator (D.y j)) c)) = (if j = k then mL ((D.T w).LoweringPolynomialOperator (D.y j)) c else 0) -
      ee V j (mL ((D.T w).LoweringPolynomialOperator (D.y j)) (ff V k c)) := fun j => by rw [ff_ee_anticommutation, mE_mL_comm (eps ℂ k)ᵀ]
  simp only [SpinOneFormMul, map_sum, e, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_ite_eq']
  simp [ats]
theorem mL_Ew_comm_of_mem_cen {w : I} {A : Module.End ℂ V} (h : A ∈ (D.T w).cen) (c : Finset ι → V) : mL A (D.SpinOneFormMul w c) = D.SpinOneFormMul w (mL A c) := by
  simp only [SpinOneFormMul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mE_mL_comm]
  congr 1
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← coefficientEnd_mul, ← coefficientEnd_mul, Tw.Ph_comm_of_mem_cen h]
theorem dLam_Ew_commutator (w : I) (M : Matrix ι ι ℂ) (c : Finset ι → V) : mE (dLam M) (D.SpinOneFormMul w c) =
    D.SpinOneFormMul w (mE (dLam M) c) + ∑ j ∈ D.ats w, ∑ i, M i j • ee V i (mL ((D.T w).LoweringPolynomialOperator (D.y j)) c) := by
  have e : ∀ j, mE (dLam M) (ee V j (mL ((D.T w).LoweringPolynomialOperator (D.y j)) c)) = ee V j (mL ((D.T w).LoweringPolynomialOperator (D.y j)) (mE (dLam M) c)) +
      ∑ i, M i j • ee V i (mL ((D.T w).LoweringPolynomialOperator (D.y j)) c) := fun j => by rw [dLam_exteriorMul, mE_mL_comm (dLam M)]
  simp only [SpinOneFormMul, map_sum, e, Finset.sum_add_distrib]
theorem dT_cons_eq_sum_add {l : List I} {w : I} (hw : w ∉ l) (c : Finset ι → V) :
    D.dT (w :: l) c = ∑ i ∈ D.ats w, ee V i (mL ((D.T w).NoncompactPartAction (D.y i)) c) + D.dT l c := by
  simp only [dT, Finset.sum_filter, ← Finset.sum_add_distrib, List.mem_cons]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : D.pl i = w
  · subst e
    simp [hw, Pi']
  · simp [e]
theorem sT_cons {l : List I} {w : I} (hw : w ∉ l) (c : Finset ι → V) :
    D.sT (w :: l) c = ∑ i ∈ D.ats w, ff V i (mL ((D.T w).NoncompactPartAction (D.y i)) c) + D.sT l c := by
  simp only [sT, Finset.sum_filter, ← Finset.sum_add_distrib, List.mem_cons]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : D.pl i = w
  · subst e
    simp [hw, Pi']
  · simp [e]
theorem mem_indicesAtPlace_iff {w : I} {j : ι} : j ∈ D.ats w ↔ D.pl j = w := by simp [ats]
theorem cen_of {l : List I} {w : I} (hw : w ∉ l) {i : ι} (hi : D.pl i ∈ l) : D.Pi' i ∈ (D.T w).cen :=
  Tw.Po_mem_cen (D.com w _ fun e => hw (e ▸ hi)) _
variable {C : D.CompactDirections₂ K} {l : List I} {x : Finset ι → V} {w : I}
section step
variable (I0 : D.Inv C l x) (hw : w ∉ l)
include I0 hw
theorem good : ∀ P, (D.T w).Gd (x P) := I0.gd w hw
theorem spinOneFormMul_mem_spinOneVectors : ∀ w', w' ∉ w :: l → ∀ P, D.SpinOneFormMul w x P ∈ (D.T w').SpinOneVectors := fun w' h P => by
  simp only [List.mem_cons, not_or] at h
  simp only [SpinOneFormMul, Finset.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mE_apply]
  refine Submodule.sum_mem _ fun Q _ => Submodule.smul_mem _ _ ?_
  exact Tw.apply_mem_spinOne_of_mem_cen (Tw.Ph_mem_cen_of_ops_subset (D.com w' w h.1) _) (I0.gd w' h.2 Q)
theorem ff_Ew_eq_zero_of_place_notMem : ∀ j, D.pl j ∉ w :: l → ff V j (D.SpinOneFormMul w x) = 0 := fun j h => by
  simp only [List.mem_cons, not_or] at h
  rw [ff_Ew_anticommutator, if_neg h.1, I0.ctr j h.2]
  simp [SpinOneFormMul, map_zero, mE_mL_comm]
theorem spinOneFormMul_zero : D.SpinOneFormMul w (0 : Finset ι → V) = 0 := by simp [SpinOneFormMul]
theorem st_deg : ∀ P : Finset ι, P.card ≠ (w :: l).length → D.SpinOneFormMul w x P = 0 := fun P h => by
  simp only [SpinOneFormMul, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => exteriorMul_degree_succ j (k := l.length) (fun Q hQ => ?_) P h
  rw [mL_apply_eq, I0.deg Q hQ, map_zero]
theorem st_ne : D.SpinOneFormMul w x ≠ 0 := fun e => I0.ne <| funext fun P => by
  have a : ∀ k ∈ D.ats w, (D.T w).LoweringPolynomialOperator (D.y k) (x P) = 0 := fun k hk => by
    have := ff_Ew_anticommutator (D := D) w k x
    rw [e, map_zero, if_pos (mem_indicesAtPlace_iff.1 hk), I0.ctr k (by rw [mem_indicesAtPlace_iff.1 hk]; exact hw), spinOneFormMul_zero I0 hw, sub_zero] at this
    exact (congrFun this P).symm
  have b : (D.T w).LoweringPolynomialOperator (D.κ • (!![1, 0; 0, -1] : M2)) (x P) = 0 := by
    rw [← diag_sum, Tw.Ph_sum_smul, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun k hk => by rw [LinearMap.smul_apply, a k hk, smul_zero]
  have c : (D.T w).LoweringPolynomialOperator (!![1, 0; 0, -1] : M2) (x P) = -(D.T w).jm (x P) := by
    simp [Tw.LoweringPolynomialOperator, Tw.tt]
  have d : (D.T w).LoweringPolynomialOperator (D.κ • (!![1, 0; 0, -1] : M2)) = D.κ • (D.T w).LoweringPolynomialOperator (!![1, 0; 0, -1] : M2) := map_smul (D.T w).PhL _ _
  rw [d, LinearMap.smul_apply, c, smul_neg, neg_eq_zero] at b
  have b' := (smul_eq_zero.1 b).resolve_left D.κ0
  by_contra h0
  exact Tw.jm_apply_ne_zero (good I0 hw P) h0 b'
end step
end PlacewiseSL2Data
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open scoped InnerProductSpace
open UnitaryBaseChange Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
variable {ι I V K : Type} [Fintype ι] [LinearOrder ι] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace PlacewiseSL2Data
variable (D : PlacewiseSL2Data ι I V)
def EwL (w : I) : Module.End ℂ (Finset ι → V) := ∑ j ∈ D.ats w, ee V j * mL ((D.T w).LoweringPolynomialOperator (D.y j))
theorem spinOneFormMulLinear_apply (w : I) (c : Finset ι → V) : D.EwL w c = D.SpinOneFormMul w c := by
  simp [EwL, SpinOneFormMul, LinearMap.sum_apply]
variable {D}
theorem sum_Ew_eq_Ew_sum (w : I) (c : ι → Finset ι → V) : ∑ i, D.SpinOneFormMul w (c i) = D.SpinOneFormMul w (∑ i, c i) := by
  simp only [← spinOneFormMulLinear_apply, map_sum]
theorem Ew_apply_neg (w : I) (c : Finset ι → V) : D.SpinOneFormMul w (-c) = -D.SpinOneFormMul w c := by
  simp only [← spinOneFormMulLinear_apply, map_neg]
theorem Ew_apply_zero (w : I) : D.SpinOneFormMul w (0 : Finset ι → V) = 0 := by simp only [← spinOneFormMulLinear_apply, map_zero]
theorem Ew_apply_smul (w : I) (z : ℂ) (c : Finset ι → V) : D.SpinOneFormMul w (z • c) = z • D.SpinOneFormMul w c := by
  simp only [← spinOneFormMulLinear_apply, map_smul]
theorem exteriorMul_Ew_anticomm (w : I) (i : ι) (c : Finset ι → V) : ee V i (D.SpinOneFormMul w c) = -D.SpinOneFormMul w (ee V i c) := by
  simp only [SpinOneFormMul, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [exteriorMul_anticomm, mE_mL_comm (eps ℂ i)]
theorem mL_Ew_eq_sum_exteriorMul (A : Module.End ℂ V) (w : I) (c : Finset ι → V) :
    mL A (D.SpinOneFormMul w c) = ∑ j ∈ D.ats w, ee V j (mL (A * (D.T w).LoweringPolynomialOperator (D.y j)) c) := by
  simp only [SpinOneFormMul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mE_mL_comm, coefficientEnd_mul, Module.End.mul_apply]
theorem Ew_apply_add (w : I) (c c' : Finset ι → V) : D.SpinOneFormMul w (c + c') = D.SpinOneFormMul w c + D.SpinOneFormMul w c' := by
  simp only [← spinOneFormMulLinear_apply, map_add]
variable {C : D.CompactDirections₂ K} {l : List I} {x : Finset ι → V} {w : I}
section step
variable (I0 : D.Inv C l x) (hw : w ∉ l)
include I0 hw
theorem G_sym (i j : ι) : mL ((D.T w).NoncompactPartAction (D.y i) * (D.T w).LoweringPolynomialOperator (D.y j)) x = mL ((D.T w).NoncompactPartAction (D.y j) * (D.T w).LoweringPolynomialOperator (D.y i)) x :=
  funext fun P => Tw.P_sym (good I0 hw P) _ _
theorem st_cl : D.dT (w :: l) (D.SpinOneFormMul w x) = 0 := by
  have hA : D.dT l (D.SpinOneFormMul w x) = 0 := by
    have : D.dT l (D.SpinOneFormMul w x) = -D.SpinOneFormMul w (D.dT l x) := by
      rw [dT, dT, ← sum_Ew_eq_Ew_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : D.pl i ∈ l
      · simp only [if_pos h]
        rw [mL_Ew_comm_of_mem_cen (cen_of hw h), exteriorMul_Ew_anticomm]
      · simp only [if_neg h, Ew_apply_zero, neg_zero]
    rw [this, I0.cl, Ew_apply_zero, neg_zero]
  rw [dT_cons_eq_sum_add hw, hA, add_zero]
  simp only [mL_Ew_eq_sum_exteriorMul, map_sum]
  set S := ∑ i ∈ D.ats w, ∑ j ∈ D.ats w, ee V i (ee V j (mL ((D.T w).NoncompactPartAction (D.y i) * (D.T w).LoweringPolynomialOperator (D.y j)) x)) with hS
  have e : S = -S := by
    conv_lhs => rw [hS, Finset.sum_comm]
    rw [hS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [exteriorMul_anticomm, G_sym I0 hw i j]
  have t : (2 : ℂ) • S = 0 := by
    rw [two_smul]; nth_rw 1 [e]; simp
  exact (smul_eq_zero.1 t).resolve_left two_ne_zero
theorem st_co : D.sT (w :: l) (D.SpinOneFormMul w x) = 0 := by
  have hA : D.sT l (D.SpinOneFormMul w x) = 0 := by
    have : D.sT l (D.SpinOneFormMul w x) = -D.SpinOneFormMul w (D.sT l x) := by
      rw [sT, sT, ← sum_Ew_eq_Ew_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : D.pl i ∈ l
      · simp only [if_pos h]
        have ne : D.pl i ≠ w := fun e => hw (e ▸ h)
        rw [mL_Ew_comm_of_mem_cen (cen_of hw h), ff_Ew_anticommutator, if_neg ne, zero_sub]
      · simp only [if_neg h, Ew_apply_zero, neg_zero]
    rw [this, I0.co, Ew_apply_zero, neg_zero]
  rw [sT_cons hw, hA, add_zero]
  have e : ∀ i ∈ D.ats w, ff V i (mL ((D.T w).NoncompactPartAction (D.y i)) (D.SpinOneFormMul w x)) =
      mL ((D.T w).NoncompactPartAction (D.y i) * (D.T w).LoweringPolynomialOperator (D.y i)) x := fun i hi => by
    have hc : ff V i x = 0 := I0.ctr i (by rw [mem_indicesAtPlace_iff.1 hi]; exact hw)
    rw [mL_Ew_eq_sum_exteriorMul, map_sum]
    have : ∀ j, ff V i (ee V j (mL ((D.T w).NoncompactPartAction (D.y i) * (D.T w).LoweringPolynomialOperator (D.y j)) x)) =
        if j = i then mL ((D.T w).NoncompactPartAction (D.y i) * (D.T w).LoweringPolynomialOperator (D.y j)) x else 0 := fun j => by
      rw [ff_ee_anticommutation, mE_mL_comm (eps ℂ i)ᵀ, hc, map_zero, map_zero, sub_zero]
    simp only [this]
    rw [Finset.sum_ite_eq', if_pos hi]
  rw [Finset.sum_congr rfl e]
  exact funext fun P => by
    simpa [mL_apply_eq, Finset.sum_apply] using C2 (good I0 hw P)
theorem spinOneFormMul_compact_invariant : ∀ a, C.pk a ∈ w :: l → mE (dLam (C.M a)) (D.SpinOneFormMul w x) + mL ((D.T (C.pk a)).CompactPartAction (C.X a)) (D.SpinOneFormMul w x) = 0 := fun a h => by
  by_cases e : C.pk a = w
  · subst e
    have dz : mE (dLam (C.M a)) x = 0 := by
      rw [mE_dLam_eq_sum]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases p : D.pl j = C.pk a
      · rw [I0.ctr j (by rw [p]; exact hw), map_zero, smul_zero]
      · rw [C.supp a i j p, zero_smul]
    have t2 : ∀ j ∈ D.ats (C.pk a), mL ((D.T (C.pk a)).CompactPartAction (C.X a) * (D.T (C.pk a)).LoweringPolynomialOperator (D.y j)) x =
        ∑ i ∈ D.ats (C.pk a), C.M a i j • mL ((D.T (C.pk a)).LoweringPolynomialOperator (D.y i)) x := fun j hj => funext fun P => by
      show (D.T (C.pk a)).CompactPartAction (C.X a) ((D.T (C.pk a)).LoweringPolynomialOperator (D.y j) (x P)) = _
      rw [Tw.compactPartAction_Ph (good I0 hw P), C.br a j (mem_indicesAtPlace_iff.1 hj), Tw.Ph_sum_smul, LinearMap.sum_apply]
      simp [Finset.sum_apply, mL_apply_eq]
    have t1 : ∀ j ∈ D.ats (C.pk a), ∑ i, C.M a i j • ee V i (mL ((D.T (C.pk a)).LoweringPolynomialOperator (D.y j)) x) =
        ∑ i ∈ D.ats (C.pk a), C.M a i j • ee V i (mL ((D.T (C.pk a)).LoweringPolynomialOperator (D.y j)) x) := fun j hj =>
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        rw [C.anti, C.supp a j i (fun p => hi (mem_indicesAtPlace_iff.2 p)), neg_zero, zero_smul]).symm
    rw [dLam_Ew_commutator, dz, Ew_apply_zero, zero_add, mL_Ew_eq_sum_exteriorMul, Finset.sum_congr rfl t1, Finset.sum_congr rfl fun j hj => congrArg _ (t2 j hj)]
    simp only [map_sum, map_smul]
    rw [Finset.sum_comm (s := D.ats (C.pk a)) (t := D.ats (C.pk a)) (f := fun j i => C.M a i j • ee V j (mL ((D.T (C.pk a)).LoweringPolynomialOperator (D.y i)) x)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [C.anti a j i, neg_smul, add_neg_cancel]
  · have m : C.pk a ∈ l := (List.mem_cons.1 h).resolve_left e
    have z : ∑ j ∈ D.ats w, ∑ i, C.M a i j • ee V i (mL ((D.T w).LoweringPolynomialOperator (D.y j)) x) = 0 :=
      Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i _ => by
        rw [C.supp a i j (fun p => e (p.symm.trans (mem_indicesAtPlace_iff.1 hj))), zero_smul]
    rw [dLam_Ew_commutator, z, add_zero, mL_Ew_comm_of_mem_cen (Tw.Jo_mem_cen (D.com w _ (fun p => e p.symm)) _), ← Ew_apply_add, I0.kk a m, Ew_apply_zero]
theorem sum_contraction_spinOneFormMul_eq_zero : ∀ z : ι → ℂ, (∀ w, (D.T w).LoweringPolynomialOperator (∑ j ∈ D.ats w, z j • D.y j) = 0) → ∑ k, z k • ff V k (D.SpinOneFormMul w x) = 0 := fun z hz => by
  have e : ∀ k, z k • ff V k (D.SpinOneFormMul w x) = (if D.pl k = w then z k • mL ((D.T w).LoweringPolynomialOperator (D.y k)) x else 0) - D.SpinOneFormMul w (z k • ff V k x) := fun k => by
    rw [ff_Ew_anticommutator, smul_sub, Ew_apply_smul]
    split_ifs <;> simp
  simp only [e, Finset.sum_sub_distrib]
  rw [sum_Ew_eq_Ew_sum, I0.hz z hz, Ew_apply_zero, sub_zero, ← Finset.sum_filter]
  refine funext fun P => ?_
  have := congrArg (fun A : Module.End ℂ V => A (x P)) (hz w)
  simp only [Tw.Ph_sum_smul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at this
  simpa [Finset.sum_apply, mL_apply_eq] using this
theorem step_inv : D.Inv C (w :: l) (D.SpinOneFormMul w x) :=
  ⟨spinOneFormMul_mem_spinOneVectors I0 hw, ff_Ew_eq_zero_of_place_notMem I0 hw, st_deg I0 hw, st_ne I0 hw, st_cl I0 hw, st_co I0 hw, spinOneFormMul_compact_invariant I0 hw, sum_contraction_spinOneFormMul_eq_zero I0 hw⟩
end step
def emptySetCochain (v : V) : Finset ι → V := Pi.single ∅ v
theorem ff_vac_eq_zero (v : V) (j : ι) : ff V j (emptySetCochain v : Finset ι → V) = 0 := funext fun P => by
  rw [mE_apply]
  refine Finset.sum_eq_zero fun Q _ => ?_
  by_cases e : Q = ∅
  · subst e
    have : (eps ℂ j)ᵀ P ∅ = 0 := by
      simp only [Matrix.transpose_apply, eps, Matrix.of_apply]
      rw [if_neg (fun h => Finset.insert_ne_empty _ _ h.2.symm)]
    rw [this, zero_smul]
  · simp [emptySetCochain, Pi.single_apply, e]
theorem base (C : D.CompactDirections₂ K) {v : V} (v0 : v ≠ 0) (hg : ∀ w, (D.T w).Gd v) : D.Inv C [] (emptySetCochain v) where
  gd w _ P := by
    by_cases e : P = ∅
    · subst e
      rw [show (emptySetCochain v : Finset ι → V) ∅ = v by simp [emptySetCochain]]
      exact hg w
    · rw [show (emptySetCochain v : Finset ι → V) P = 0 by simp [emptySetCochain, Pi.single_apply, e]]
      exact zero_mem _
  ctr j _ := ff_vac_eq_zero v j
  deg P h := by
    have : P ≠ ∅ := fun e => h (by simp [e])
    simp [emptySetCochain, Pi.single_apply, this]
  ne e := v0 (by simpa [emptySetCochain] using congrFun e ∅)
  cl := by simp [dT]
  co := by simp [sT]
  kk a h := by simp at h
  hz z _ := by simp [ff_vac_eq_zero]
theorem ex_inv (C : D.CompactDirections₂ K) {v : V} (v0 : v ≠ 0) (hg : ∀ w, (D.T w).Gd v) (l : List I) (hl : l.Nodup) : ∃ x, D.Inv C l x := by
  induction l with
  | nil => exact ⟨_, base C v0 hg⟩
  | cons w l ih =>
    obtain ⟨x, hx⟩ := ih (List.nodup_cons.1 hl).2
    exact ⟨_, step_inv hx (List.nodup_cons.1 hl).1⟩
end PlacewiseSL2Data
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix
open UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoArchimedeanDatum
variable {ι : Type} [Fintype ι] [LinearOrder ι]

theorem Lam_diag {R : Type} [CommRing R] (e : ι → R) : Lam (diagonal e) = diagonal fun P => ∏ i ∈ P, e i := by
  ext P Q
  by_cases hPQ : P = Q
  · subst hPQ
    rw [ExteriorMultiplicationMatrices.Lam_eq _ P P rfl rfl, diagonal_apply_eq,
      submatrix_diagonal _ _ (P.orderEmbOfFin rfl).injective, det_diagonal]
    have h1 : ∏ j, e (P.orderEmbOfFin rfl j) = ∏ i : P, e i :=
      Fintype.prod_equiv (P.orderIsoOfFin rfl).toEquiv _ _ (fun j => by simp)
    simpa [Function.comp_def, Finset.prod_coe_sort] using h1.trans (P.prod_coe_sort e)
  · rw [diagonal_apply_ne _ hPQ]
    by_cases hc : Q.card = P.card
    · have hex : ∃ i ∈ P, i ∉ Q := by
        by_contra hh
        push Not at hh
        exact hPQ (Finset.eq_of_subset_of_card_le hh hc.le)
      obtain ⟨i, hi, hiQ⟩ := hex
      have hr : i ∈ Set.range (P.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hi
      obtain ⟨a, rfl⟩ := hr
      rw [ExteriorMultiplicationMatrices.Lam_eq _ P Q rfl hc]
      refine det_eq_zero_of_row_eq_zero a fun b => ?_
      have hb : Q.orderEmbOfFin hc b ∈ Q := Finset.orderEmbOfFin_mem _ _ _
      rw [submatrix_apply, diagonal_apply_ne]
      rintro h
      exact hiQ (h ▸ hb)
    · exact ExteriorMultiplicationMatrices.Lam_deg' _ _ _ (fun h => hc h.symm)

theorem ofFn_inter {R : Type} [Monoid R] : ∀ {n : ℕ} (X Y : Fin n → R) (F : R), (∀ j, X j * F = F * Y j) →
    (List.ofFn X).prod * F = F * (List.ofFn Y).prod
  | 0, X, Y, F, _ => by simp
  | n + 1, X, Y, F, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, mul_assoc,
      ofFn_inter _ _ F (fun j => h j.succ), ← mul_assoc, h 0, mul_assoc]

theorem ofFn_diag {m : Type} [DecidableEq m] [Fintype m] {R : Type} [CommRing R] : ∀ {n : ℕ} (d : Fin n → m → R),
    (List.ofFn fun j => diagonal (d j)).prod = diagonal fun P => ∏ j, d j P
  | 0, d => by simp
  | n + 1, d => by
    rw [List.ofFn_succ, List.prod_cons, ofFn_diag, diagonal_mul_diagonal]
    congr 1; funext P; rw [Fin.prod_univ_succ]

theorem lam_prod_zero {n : ℕ} (e : Fin n ≃ Finset ι) (Ms : Fin n → Matrix ι ι ℝ) (lam : Fin n → ι → ℂ)
    (F G : Matrix ι ι ℂ) (hFG : F * G = 1) (h : ∀ j, (Ms j).map Complex.ofReal * F = F * diagonal (lam j)) :
    (List.ofFn fun j => (Lam (Ms j)).map Complex.ofReal - algebraMap ℂ (Matrix (Finset ι) (Finset ι) ℂ) (∏ i ∈ e j, lam j i)).prod = 0 := by
  set d : Fin n → Finset ι → ℂ := fun j P => ∏ i ∈ P, lam j i - ∏ i ∈ e j, lam j i with hd
  have hX : ∀ j, ((Lam (Ms j)).map Complex.ofReal - algebraMap ℂ (Matrix (Finset ι) (Finset ι) ℂ) (∏ i ∈ e j, lam j i)) * Lam F =
      Lam F * diagonal (d j) := by
    intro j
    have h1 : (Lam (Ms j)).map Complex.ofReal * Lam F = Lam F * diagonal fun P => ∏ i ∈ P, lam j i := by
      have e1 : (Lam (Ms j)).map Complex.ofReal = Lam ((Ms j).map Complex.ofReal) := ExteriorMultiplicationMatrices.Lam_map' Complex.ofRealHom (Ms j)
      rw [e1, ← Lam_mul, h j, Lam_mul, Lam_diag]
    have h2 : diagonal (d j) = (diagonal fun P => ∏ i ∈ P, lam j i) - algebraMap ℂ (Matrix (Finset ι) (Finset ι) ℂ) (∏ i ∈ e j, lam j i) := by
      ext P Q
      by_cases hPQ : P = Q
      · subst hPQ; simp [hd, Matrix.algebraMap_matrix_apply]
      · simp [hPQ, Matrix.algebraMap_matrix_apply]
    rw [h2, sub_mul, mul_sub, h1, Algebra.commutes]
  have hz := ofFn_inter _ _ (Lam F) hX
  have hY : (List.ofFn fun j => diagonal (d j)).prod = 0 := by
    rw [ofFn_diag]
    ext P Q
    by_cases hPQ : P = Q
    · subst hPQ
      rw [diagonal_apply_eq]
      exact Finset.prod_eq_zero (Finset.mem_univ (e.symm P)) (by simp [hd])
    · simp [hPQ]
  rw [hY, mul_zero] at hz
  have h1 : Lam F * Lam G = 1 := by rw [← Lam_mul, hFG, Lam_one]
  calc _ = (List.ofFn fun j => (Lam (Ms j)).map Complex.ofReal - algebraMap ℂ (Matrix (Finset ι) (Finset ι) ℂ) (∏ i ∈ e j, lam j i)).prod * (Lam F * Lam G) := by
        rw [h1, mul_one]
    _ = 0 := by rw [← mul_assoc, hz, zero_mul]
end GLTwoArchimedeanDatum
end LocallySymmetricDeRham
end
end
