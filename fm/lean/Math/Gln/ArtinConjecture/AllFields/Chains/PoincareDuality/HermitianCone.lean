import Mathlib
noncomputable section
open NumberField Matrix
namespace ArtinAllFields.Ch.PD
variable (K : Type) [Field K] [NumberField K] (N : ℕ)

def HermitianFamily.space : Submodule ℝ (InfinitePlace K → Fin N → Fin N → ℂ) where
  carrier := {Q | ∀ w, (of (Q w)).IsHermitian}
  zero_mem' _ := isHermitian_zero
  add_mem' a b w := (a w).add (b w)
  smul_mem' c _ a w := (IsSelfAdjoint.all c).smul (a w).isSelfAdjoint

def HermitianFamily : Type := HermitianFamily.space K N

namespace HermitianFamily
instance : NormedAddCommGroup (HermitianFamily K N) := inferInstanceAs (NormedAddCommGroup (space K N))
instance : NormedSpace ℝ (HermitianFamily K N) := inferInstanceAs (NormedSpace ℝ (space K N))
instance : FiniteDimensional ℝ (HermitianFamily K N) := inferInstanceAs (FiniteDimensional ℝ (space K N))

abbrev InfinitePlaceGeneralLinear : Type := InfinitePlace K → GL (Fin N) ℂ

variable {K N} {M : ℕ}

def mk (A : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ) (h : ∀ w, (A w).IsHermitian) : HermitianFamily K N := ⟨A, h⟩
def mat (Q : HermitianFamily K N) (w : InfinitePlace K) : Matrix (Fin N) (Fin N) ℂ := of (Q.1 w)
instance instOne : One (HermitianFamily K N) := ⟨mk 1 fun _ => isHermitian_one⟩

theorem herm (Q : HermitianFamily K N) (w) : (Q.mat w).IsHermitian := Q.2 w
@[ext] theorem ext {Q Q' : HermitianFamily K N} (h : ∀ w, Q.mat w = Q'.mat w) : Q = Q' := Subtype.ext (funext h)
@[simp] theorem mat_mk (A h) : (mk A h : HermitianFamily K N).mat = A := rfl
@[simp] theorem mat_zero (w) : (0 : HermitianFamily K N).mat w = 0 := rfl
@[simp] theorem mat_one (w) : (1 : HermitianFamily K N).mat w = 1 := rfl
@[simp] theorem mat_add (Q Q' : HermitianFamily K N) (w) : (Q + Q').mat w = Q.mat w + Q'.mat w := rfl
@[simp] theorem mat_smul (c : ℝ) (Q : HermitianFamily K N) (w) : (c • Q).mat w = c • Q.mat w := rfl

@[simps -isSimp] def evC (z : InfinitePlace K → Fin N → ℂ) : HermitianFamily K N →ₗ[ℝ] ℝ where
  toFun Q := ∑ w, (star (z w) ⬝ᵥ Q.mat w *ᵥ z w).re
  map_add' _ _ := by simp [add_mulVec, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [smul_mulVec, Finset.mul_sum]

def hermitianPullback (A : InfinitePlace K → Matrix (Fin M) (Fin N) ℂ) : HermitianFamily K M →ₗ[ℝ] HermitianFamily K N where
  toFun Q := mk (fun w => (A w)ᴴ * Q.mat w * A w) fun w => isHermitian_conjTranspose_mul_mul _ (Q.herm w)
  map_add' _ _ := ext fun w => by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := ext fun w => by simp

@[simp] theorem mat_hermitianPullback (A) (Q : HermitianFamily K M) (w) : (hermitianPullback A Q : HermitianFamily K N).mat w = (A w)ᴴ * Q.mat w * A w := rfl

theorem evalComplex_hermitianPullback (A z) (Q : HermitianFamily K M) : evC z (hermitianPullback A Q : HermitianFamily K N) = evC (fun w => A w *ᵥ z w) Q := by
  simp only [evC_apply, mat_hermitianPullback, star_mulVec, dotProduct_mulVec, vecMul_vecMul]

variable (K N) in
def pos : Set (HermitianFamily K N) := {Q | ∀ z, z ≠ 0 → 0 < evC z Q}

def act (g : InfinitePlaceGeneralLinear K N) (Q : pos K N) : pos K N := ⟨hermitianPullback (fun w => (g w)⁻¹.1) Q.1, fun z n => by
  rw [evalComplex_hermitianPullback]; exact Q.2 _ fun e => n (funext fun w => (smul_eq_zero_iff_eq (g w)⁻¹).1 (congrFun e w))⟩

instance : MulAction (InfinitePlaceGeneralLinear K N) (pos K N) where
  smul := act
  one_smul Q := show act _ _ = _ by ext : 2; simp [act]
  mul_smul g h Q := show act _ _ = act _ (act _ _) by ext : 2; simp [act, Matrix.mul_assoc]

def emb (x : Fin N → K) (w : InfinitePlace K) (i : Fin N) : ℂ := w.embedding (x i)

def toC : GL (Fin N) K →* InfinitePlaceGeneralLinear K N := .mk' (fun g w => GeneralLinearGroup.map w.embedding g) fun _ _ => funext fun _ => _root_.map_mul _ _ _

instance : MulAction (GL (Fin N) K) (pos K N) := .compHom _ toC

def ev (x : Fin N → K) : HermitianFamily K N →ₗ[ℝ] ℝ := evC (emb x)

def pull (A : Matrix (Fin M) (Fin N) K) : HermitianFamily K M →ₗ[ℝ] HermitianFamily K N := hermitianPullback fun w => A.map w.embedding

theorem ev_pull (A : Matrix (Fin M) (Fin N) K) (x Q) : ev x (pull A Q) = ev (A *ᵥ x) Q := by
  rw [ev, pull, evalComplex_hermitianPullback, ev]; congr 2; ext w i; exact (w.embedding.map_mulVec A x i).symm

theorem coe_smul_eq_hermitianPullback (g : InfinitePlaceGeneralLinear K N) (Q : pos K N) : (g • Q).1 = hermitianPullback (fun w => (g w)⁻¹.1) Q.1 := rfl
theorem coe_smul (g : GL (Fin N) K) (Q : pos K N) : (g • Q).1 = pull g⁻¹.1 Q.1 := rfl
theorem ev_smul (g : GL (Fin N) K) (x) (Q : pos K N) : ev x (g • Q).1 = ev (g⁻¹ • x) Q.1 := ev_pull g⁻¹.1 x Q.1

theorem exists_ker (F : Submodule K (Fin N → K)) : ∃ A : Matrix (Fin N) (Fin N) K, ∀ x, A *ᵥ x = 0 ↔ x ∈ F := by
  obtain ⟨E, h⟩ := F.exists_isCompl
  have e := F.quotientEquivOfIsCompl E h
  exact ⟨LinearMap.toMatrix' (E.subtype ∘ₗ e.toLinearMap ∘ₗ F.mkQ), fun x => by simp⟩

def kerMat (F : Submodule K (Fin N → K)) : Matrix (Fin N) (Fin N) K := (exists_ker F).choose

def rat (g : GL (Fin N) K) (F : Submodule K (Fin N → K)) : HermitianFamily K N := pull (kerMat (F.comap g.1.mulVecLin) * g⁻¹.1) 1

end HermitianFamily
end ArtinAllFields.Ch.PD
