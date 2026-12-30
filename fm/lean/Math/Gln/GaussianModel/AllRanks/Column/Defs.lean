import Gln.GaussianModel.AllRanks.Column.Basic
import Gln.GaussianModel.AllRanks.Column.FourierTransform
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Adeles
import Gln.GaussianModel.AllRanks.CuspForms.DeterminantCentre

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand
open Matrix 𝔸 Filter Topology
open GaussianFoundations.Ideles (Adele Idele arch)
open RamanujanBound.Cusp (GA global compArch)
open Restriction (adele)
open Cusp (detNorm)

variable {n j : ℕ} [HasField n] {κ μ ν : Type}

def Column.rmul [Fintype κ] (X : Matrix (Fin n) κ 𝔸) (A : Matrix κ μ (Adele (Fld n))) : Matrix (Fin n) μ 𝔸 := (adele n).rmul X A

@[inherit_doc] scoped infixl:70 " *ᶠ " => Column.rmul

namespace Column

variable (n) in
def cols : Matrix (Fin (frank n)) κ (Adele (Fld n)) ≃+ Matrix (Fin n) κ 𝔸 := (adele n).cols

variable (n) in
abbrev rationalColumns : Matrix (Fin (frank n)) κ (Fld n) ≃+ Matrix (Fin n) κ ℚ := (Restriction.rat n).cols

theorem cols_apply (Y : Matrix _ κ (Adele (Fld n))) (i c) : cols n Y i c = adelicCoordinates n (Y · c) i := by rw [adelicCoordinates_eq]; rfl

theorem cols_symm_apply (X : Matrix (Fin n) κ 𝔸) (i c) : (cols n).symm X i c = (adelicCoordinates n).symm (X · c) i := by
  obtain ⟨Y, rfl⟩ := (cols n).surjective X
  simp [cols_apply]

@[fun_prop] theorem continuous_cols : Continuous (cols n (κ := κ)) := continuous_matrix fun i c => by
  simp only [cols_apply]; exact (continuous_apply i).comp ((continuous_adelicCoordinates₃ n).comp (continuous_pi fun _ => continuous_id.matrix_elem ..))

@[fun_prop] theorem continuous_cols_symm : Continuous (cols n (κ := κ)).symm := continuous_matrix fun i c => by
  simp only [cols_symm_apply]; exact (continuous_apply i).comp ((continuous_adelicCoordinates_symm n).comp (continuous_pi fun _ => continuous_id.matrix_elem ..))

theorem resMat_cols (A) (Y : Matrix _ κ (Adele (Fld n))) : resMat n A * cols n Y = cols n (A * Y) := resMat_eq n ▸ (adele n).mat_cols A Y
theorem restrictScalarsGL_mul_cols (g) (Y : Matrix _ κ (Adele (Fld n))) : (resGL n g).1 * cols n Y = cols n (g.1 * Y) := by rw [val_restrictScalarsGL, resMat_cols]
theorem cols_rat (t : Matrix _ κ (Fld n)) : cols n (t.map (algebraMap _ _)) = (rationalColumns n t).map (algebraMap ℚ 𝔸) := (adele n).hom_rat.cols t

variable [Fintype κ]

abbrev rationalRightMul (t : Matrix (Fin n) κ ℚ) (A : Matrix κ μ (Fld n)) := (Restriction.rat n).rmul t A

section
variable (X X' : Matrix (Fin n) κ 𝔸) (A A' : Matrix κ μ (Adele (Fld n)))

theorem rmul_eq : X *ᶠ A = (adele n).rmul X A := rfl
theorem scal_eq : (adele n).scal = adeleMulMatrix n := RingHom.ext fun _ => by rw [adeleMulMatrix_eq, resMat_eq]; rfl
theorem rmul_apply (i c) : (X *ᶠ A) i c = ∑ a, ∑ l, adeleMulMatrix n (A a c) i l * X l a := scal_eq (n := n) ▸ (adele n).rmul_apply ..
theorem rmul_cols (Y : Matrix _ κ (Adele (Fld n))) (A : Matrix κ μ (Adele (Fld n))) : cols n Y *ᶠ A = cols n (Y * A) := (adele n).rmul_cols ..
theorem rmul_rmul [Fintype μ] (B : Matrix μ ν (Adele (Fld n))) : X *ᶠ A *ᶠ B = X *ᶠ (A * B) := (adele n).rmul_rmul ..
@[simp] theorem rmul_one [DecidableEq κ] : X *ᶠ (1 : Matrix κ κ _) = X := (adele n).rmul_one X
@[simp] theorem zero_rmul : (0 : Matrix (Fin n) κ 𝔸) *ᶠ A = 0 := (adele n).zero_rmul A
theorem add_rmul : (X + X') *ᶠ A = X *ᶠ A + X' *ᶠ A := (adele n).add_rmul ..
theorem sub_rmul : (X - X') *ᶠ A = X *ᶠ A - X' *ᶠ A := (adele n).sub_rmul ..
theorem neg_rmul : -X *ᶠ A = -(X *ᶠ A) := (adele n).neg_rmul ..
theorem rmul_sub : X *ᶠ (A - A') = X *ᶠ A - X *ᶠ A' := (adele n).rmul_sub ..
theorem rmul_adeleInclusion (A : Matrix κ μ 𝔸) : X *ᶠ A.map (adeleInclusion n) = X * A := (adele n).rmul_lift ..
theorem rmul_diagonal [DecidableEq κ] (d : κ → _) (i c) : (X *ᶠ diagonal d) i c = (adeleMulMatrix n (d c) * X) i c := scal_eq (n := n) ▸ (adele n).rmul_diagonal ..
theorem rmul_scalar [DecidableEq κ] (a) : X *ᶠ scalar κ a = adeleMulMatrix n a * X := Matrix.ext (rmul_diagonal X _)
theorem fst_rmul : (X *ᶠ A).map Prod.fst = (Restriction.arch n).rmul (X.map Prod.fst) (A.map arch) := ((Restriction.hom_arch n).rmul X A).symm

end

theorem commute_rmul {M} (h : ∀ c, M * multIn n 𝔸 c = multIn n 𝔸 c * M) (X : Matrix (Fin n) κ 𝔸) (A : Matrix κ μ _) : (M * X) *ᶠ A = M * (X *ᶠ A) :=
  (adele n).mul_rmul h ..

theorem mul_rmul {g} (h : g ∈ linearGL n) (X : Matrix (Fin n) κ 𝔸) (A : Matrix κ μ _) : (g.1 * X) *ᶠ A = g.1 * (X *ᶠ A) := commute_rmul (mem_linearIn.1 h) ..

theorem rmul_rat (t : Matrix (Fin n) κ ℚ) (A : Matrix κ μ (Fld n)) :
    t.map (algebraMap ℚ 𝔸) *ᶠ A.map (algebraMap _ _) = (rationalRightMul t A).map (algebraMap ℚ 𝔸) := (adele n).hom_rat.rmul t A

theorem rmul_global (t : Matrix (Fin n) (Fin j) ℚ) (δ) : t.map (algebraMap ℚ 𝔸) *ᶠ (global δ).1 = (rationalRightMul t δ.1).map (algebraMap ℚ 𝔸) := rmul_rat t δ.1

theorem tsum_rmul_global {B : Type*} [AddCommMonoid B] [TopologicalSpace B] (F : Matrix (Fin n) (Fin j) 𝔸 → B) (δ) (γ : GA j (Fld n)) :
    ∑' t : Matrix (Fin n) (Fin j) ℚ, F (t.map (algebraMap ℚ 𝔸) *ᶠ (global δ * γ).1) = ∑' t : Matrix (Fin n) (Fin j) ℚ, F (t.map (algebraMap ℚ 𝔸) *ᶠ γ.1) := by
  simp only [Units.val_mul, ← rmul_rmul, rmul_global]
  exact ((Restriction.rat n).rmulEquiv δ).toEquiv.tsum_eq fun t => F (t.map (algebraMap ℚ 𝔸) *ᶠ γ.1)

@[fun_prop] theorem continuous_rmul {T : Type*} [TopologicalSpace T] {X : T → Matrix (Fin n) κ 𝔸} {A : T → Matrix κ μ (Adele (Fld n))}
    (a : Continuous X) (b : Continuous A) : Continuous fun t => X t *ᶠ A t := continuous_cols.comp ((continuous_cols_symm.comp a).matrix_mul b)

variable (n) in
def adelicColumnGL : GA j (Fld n) →* GL (Fin n × Fin j) 𝔸 := (adele n).columnGL

variable (γ : GA j (Fld n))

theorem adelicColumnGL_eq : adelicColumnGL n γ = (adele n).columnGL γ := rfl
theorem adelicColumnGL_apply (p q) : (adelicColumnGL n γ).1 p q = adeleMulMatrix n (γ⁻¹.1 q.2 p.2) p.1 q.1 := by rw [← scal_eq]; rfl
theorem inv_adelicColumnGL_apply (p q) : (adelicColumnGL n γ)⁻¹.1 p q = adeleMulMatrix n (γ.1 q.2 p.2) p.1 q.1 := by rw [← map_inv, adelicColumnGL_apply, inv_inv]
theorem inv_adelicColumnGL_mulVec (x) : (adelicColumnGL n γ)⁻¹.1 *ᵥ x = fun p => (of (fun i c => x (i, c)) *ᶠ γ.1) p.1 p.2 := (adele n).colMat_mulVec γ.1 x
theorem adelicColumnGL_global (δ : GL (Fin j) (Fld n)) : adelicColumnGL n (global δ) = ratGL ((Restriction.rat n).columnGL δ) := (adele n).hom_rat.columnGL_map δ
theorem realGL_adelicColumnGL : realGL (adelicColumnGL n γ) = (Restriction.arch n).columnGL (compArch γ) := ((Restriction.hom_arch n).columnGL_map γ).symm

attribute [irreducible] rmul cols adelicColumnGL

@[fun_prop] theorem continuous_adelicColumnGL : Continuous (adelicColumnGL n (j := j)) := by
  refine Units.continuous_iff.2 ⟨continuous_matrix fun p q => ?_, continuous_matrix fun p q => ?_⟩ <;> simp only [Function.comp, adelicColumnGL_apply, inv_adelicColumnGL_apply]
  exacts [((continuous_adeleMulMatrix n).comp (Units.continuous_coe_inv.matrix_elem ..)).matrix_elem .., ((continuous_adeleMulMatrix n).comp (Units.continuous_val.matrix_elem ..)).matrix_elem ..]

theorem absDet_adelicColumnGL : absDet (adelicColumnGL n γ) = (detNorm γ ^ frank n)⁻¹ := by
  rw [← inv_eq_iff_eq_inv, ← map_inv, Cusp.detNorm_apply, ← absDet_ideleGL]
  refine congrArg inorm (Units.ext ?_)
  simp only [GeneralLinearGroup.val_det_apply, val_ideleGL]
  rw [← det_transpose γ.1, det_det, ← det_submatrix_equiv_self (.prodComm (Fin j) (Fin n))]
  exact congrArg _ (Matrix.ext fun p q => inv_adelicColumnGL_apply ..)

end Column

namespace Test
open Column

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem mat_ext {ι : Type} [Fintype ι] [Fintype κ] {Φ Ψ : Test (ι × κ) E} (h : ∀ X, Φ.mat X = Ψ.mat X) : Φ = Ψ := ext fun x => h (of fun i c => x (i, c))

def turn (γ : GA j (Fld n)) : Test (Fin n × Fin j) E →ₗ[ℝ] Test (Fin n × Fin j) E :=
  ⟨⟨fun Ψ => ⟨fun x => Ψ.mat (of (fun i c => x (i, c)) *ᶠ γ.1), by
    obtain ⟨_, _, d⟩ := LevelSeminormBound.of_unit (adelicColumnGL n γ)⁻¹
    simpa only [inv_adelicColumnGL_mulVec, mat] using d.isTest Ψ⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable (γ δ : GA j (Fld n)) (Ψ : Test (Fin n × Fin j) E)

theorem turn_apply (x) : turn γ Ψ x = Ψ.mat (of (fun i c => x (i, c)) *ᶠ γ.1) := rfl
@[simp] theorem mat_turn (X) : (turn γ Ψ).mat X = Ψ.mat (X *ᶠ γ.1) := rfl
theorem turn_eq : turn γ Ψ = adelicColumnGL n γ • Ψ := ext fun x => congrArg Ψ (inv_adelicColumnGL_mulVec γ x).symm
theorem turn_turn : turn γ (turn δ Ψ) = turn (γ * δ) Ψ := by simp only [turn_eq, map_mul, mul_smul]
@[simp] theorem turn_one : turn (1 : GA j (Fld n)) Ψ = Ψ := by rw [turn_eq, map_one, one_smul]
theorem turn_map (L : E →L[ℝ] E') : turn γ (map L Ψ) = map L (turn γ Ψ) := rfl
theorem turn_smul {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) : turn γ (c • Ψ) = c • turn γ Ψ := rfl
theorem turn_slide {g} (h : g ∈ linearGL n) : turn γ (slide g 1 Ψ) = slide g 1 (turn γ Ψ) := mat_ext fun X => by simp [mul_rmul h]
theorem integral_turn : ∫ x, turn γ Ψ x = (detNorm γ ^ frank n)⁻¹ • ∫ x, Ψ x := by rw [turn_eq, integral_act, absDet_adelicColumnGL]

theorem seminorm_turn (k : ℕ) : ∃ C ≥ 0, ∀ Ψ : Test (Fin n × Fin j) E, (turn γ Ψ).seminorm k ≤ C * Ψ.seminorm k :=
  have ⟨_, _, d⟩ := LevelSeminormBound.of_unit (adelicColumnGL n γ)⁻¹
  ⟨_, pow_nonneg (zero_le_one.trans d.one_le) k, fun Ψ => d.le (fun x => by rw [turn_eq, act_apply]) k⟩

theorem turn_adeleInclusion (γ : GL (Fin j) 𝔸) (Ψ : Test (Fin n × Fin j) E) : turn (.map (adeleInclusion n) γ) Ψ = slide 1 γ Ψ :=
  mat_ext fun X => congrArg Ψ.mat ((rmul_adeleInclusion X γ.1).trans (by simp; rfl))

theorem turn_rat (δ : GL (Fin j) ℚ) (Ψ : Test (Fin n × Fin j) E) : turn (global (.map (algebraMap ℚ (Fld n)) δ)) Ψ = slide 1 (ratGL δ) Ψ :=
  (congrArg (turn · Ψ) (Units.ext (Matrix.ext fun a b => (adeleInclusion_rat n (δ.1 a b)).symm))).trans (turn_adeleInclusion ..)

theorem turn_scalar (a : Idele (Fld n)) (Ψ : Test (Fin n × Fin j) E) : turn (.scalar _ a) Ψ = slide (ideleGL n a) 1 Ψ :=
  mat_ext fun X => by rw [mat_turn, mat_slide, Units.val_one, Matrix.mul_one, val_ideleGL]; exact congrArg _ (rmul_scalar X a.1)

end Test
end Grand
