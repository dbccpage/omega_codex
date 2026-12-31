import Gln.GaussianModel.Ramanujan.Tube.WittVectors.SquareZero
import Gln.GaussianModel.Ramanujan.Tube.Display.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section
namespace ArthurParameters.Ambient

open RamanujanBound
open RamanujanBound.Witt Matrix

export RamanujanBound.Tube (exists_point mem_radical_of_points nil_of_points isUnit_of_points)

structure Legs where
  F : Local
  k : Type
  [field : Field k]
  [closed : IsAlgClosed k]
  [algebra : Algebra F.𝔽 k]
  N : ℕ
  T : Finset (Fin N)
  four_le : 4 ≤ F.f

namespace Legs
attribute [instance] field closed algebra
variable (𝔖 : Legs) (S : Type) [CommRing S] [Algebra 𝔖.k S] {S' S'' : Type} [CommRing S'] [Algebra 𝔖.k S'] [CommRing S''] [Algebra 𝔖.k S'']

instance : CharP 𝔖.k 𝔖.F.p := charP_of_injective_algebraMap' 𝔖.F.𝔽 _

abbrev Cell : Type := {i // i ∉ 𝔖.T} × {i // i ∈ 𝔖.T}

abbrev Dir : Type := 𝔖.Cell ⊕ 𝔖.Cell
abbrev L : Type := FractionRing (𝔖.F.W 𝔖.k)

def ι₀ : 𝔖.F.𝔽 →+* S := (algebraMap 𝔖.k S).comp (algebraMap _ _)
def ι₁ : 𝔖.F.𝔽 →+* S := (frob (𝔖.ι₀ S) 2).comp (𝔖.ι₀ S)
abbrev W₀ : Type := Witt (𝔖.ι₀ S)
abbrev W₁ : Type := Witt (𝔖.ι₁ S)

theorem step₀ : Step (𝔖.ι₀ S) (𝔖.ι₁ S) 1 := fun _ => rfl

theorem step₁ : Step (𝔖.ι₁ S) (𝔖.ι₀ S) (𝔖.F.f - 3) := fun c => by
  have := 𝔖.four_le
  rw [ι₁, RingHom.comp_apply, frob_apply, frob_apply, ← pow_mul, ← pow_add, ← map_pow, 𝔖.F.pow_p_pow (Eq.dvd (by omega))]

abbrev Gauge : Type := (ParahoricSubring (𝔖.ι₀ S) 𝔖.Tᶜ)ˣ × (ParahoricSubring (𝔖.ι₁ S) 𝔖.T)ˣ

def σL : 𝔖.L →+* 𝔖.L := IsFractionRing.map (A := 𝔖.F.W 𝔖.k) (j := σ.toRingHom) σ_bijective.1
def ϖL : 𝔖.L := algebraMap 𝔖.F.O _ 𝔖.F.ϖ

variable {S}

theorem map_ι₀ (a : S →ₐ[𝔖.k] S') (c : 𝔖.F.𝔽) : a.toRingHom (𝔖.ι₀ S c) = 𝔖.ι₀ S' c := a.commutes _
theorem map_ι₁ (a : S →ₐ[𝔖.k] S') (c : 𝔖.F.𝔽) : a.toRingHom (𝔖.ι₁ S c) = 𝔖.ι₁ S' c := by simp [ι₁, ι₀]

def point (s : S →ₐ[𝔖.k] 𝔖.k) : 𝔖.W₀ S →ₐ[𝔖.F.O] 𝔖.F.W 𝔖.k := Witt.map s.toRingHom (by simp [ι₀])
def map₀ (a : S →ₐ[𝔖.k] S') : 𝔖.W₀ S →ₐ[𝔖.F.O] 𝔖.W₀ S' := Witt.map a.toRingHom (𝔖.map_ι₀ a)
def map₁ (a : S →ₐ[𝔖.k] S') : 𝔖.W₁ S →ₐ[𝔖.F.O] 𝔖.W₁ S' := Witt.map a.toRingHom (𝔖.map_ι₁ a)

def val (s : S →ₐ[𝔖.k] 𝔖.k) : 𝔖.W₀ S →ₐ[𝔖.F.O] 𝔖.L :=
  (IsScalarTower.toAlgHom _ (𝔖.F.W 𝔖.k) _).comp (𝔖.point s)

variable {𝔖} (a : S →ₐ[𝔖.k] S') (b : S' →ₐ[𝔖.k] S'')

@[simp] theorem coeff_map₀ (x : 𝔖.W₀ S) (i : ℕ) : (𝔖.map₀ a x).coeff i = a (x.coeff i) := rfl
@[simp] theorem coeff_map₁ (x : 𝔖.W₁ S) (i : ℕ) : (𝔖.map₁ a x).coeff i = a (x.coeff i) := rfl
@[simp] theorem res_map₀ (x : 𝔖.W₀ S) : res (𝔖.map₀ a x) = a (res x) := rfl
@[simp] theorem res_map₁ (x : 𝔖.W₁ S) : res (𝔖.map₁ a x) = a (res x) := rfl
@[simp] theorem map₀_teich (x : S) : 𝔖.map₀ a (teich _ x) = teich _ (a x) := map_teich ..
@[simp] theorem map₁_teich (x : S) : 𝔖.map₁ a (teich _ x) = teich _ (a x) := map_teich ..
@[simp] theorem val_map₀ (s : S' →ₐ[𝔖.k] 𝔖.k) (x : 𝔖.W₀ S) : 𝔖.val s (𝔖.map₀ a x) = 𝔖.val (s.comp a) x := rfl
@[simp] theorem val_ϖ (s : S →ₐ[𝔖.k] 𝔖.k) : 𝔖.val s (ϖ _) = 𝔖.ϖL := AlgHom.commutes ..
theorem val_σ (s : S →ₐ[𝔖.k] 𝔖.k) (x : 𝔖.W₀ S) : 𝔖.val s (σ x) = 𝔖.σL (𝔖.val s x) := by
  simp only [val, σL, IsFractionRing.map, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, IsLocalization.map_eq]
  exact congrArg _ (map_σ ..)
theorem ϖL_ne_zero : 𝔖.ϖL ≠ 0 := (IsFractionRing.injective (𝔖.F.W 𝔖.k) 𝔖.L).ne isRegular_ϖ.ne_zero |>.trans_eq (map_zero _)
theorem map₁_φ (x : 𝔖.W₀ S) : 𝔖.map₁ a ((𝔖.step₀ S).φ x) = (𝔖.step₀ S').φ (𝔖.map₀ a x) := by ext; simp
theorem map₀_φ (x : 𝔖.W₁ S) : 𝔖.map₀ a ((𝔖.step₁ S).φ x) = (𝔖.step₁ S').φ (𝔖.map₁ a x) := by ext; simp

theorem φ_φ (x : 𝔖.W₀ S) : (𝔖.step₁ S).φ ((𝔖.step₀ S).φ x) = σ x := by
  have := 𝔖.four_le
  ext; rw [Step.coeff_φ, Step.coeff_φ, coeff_σ, 𝔖.F.q_eq, ← pow_mul, ← pow_add]; congr 2; omega

section
variable {F : Local} {R I : Type} [CommRing R] [Fintype I] [DecidableEq I] {ι : F.𝔽 →+* R} (P : I → Prop) {A B : GL I (Witt ι)}

def block (A : GL I (Witt ι)) : Matrix {i // P i} {i // P i} R := .of fun i j => res (A i j)

theorem block_apply (i j) : block P A i j = res (A i j) := rfl

@[simp] theorem block_one : block P (1 : GL I (Witt ι)) = 1 := by ext i j; simp [block, one_apply, apply_ite res, Subtype.ext_iff]

theorem block_mul [Fintype {i // P i}] (h : ∀ i j l, P i → P j → ¬P l → res (A i l) * res (B l j) = 0) :
    block P (A * B) = block P A * block P B := by
  ext i j
  simp only [block_apply, Units.val_mul, mul_apply, map_sum, map_mul]
  exact (Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun l n => h i j l i.2 j.2 (by simpa using n)) fun _ => rfl).symm

end

namespace Gauge
def lin₀ : 𝔖.Gauge S →* GL (Fin 𝔖.N) (𝔖.W₀ S) := (Units.map (Subring.subtype _).toMonoidHom).comp (.fst ..)
def lin₁ : 𝔖.Gauge S →* GL (Fin 𝔖.N) (𝔖.W₁ S) := (Units.map (Subring.subtype _).toMonoidHom).comp (.snd ..)
def Φ₀ : 𝔖.Gauge S →* GL (Fin 𝔖.N) (𝔖.W₁ S) := (Units.map (𝔖.step₀ S).Φ.toMonoidHom).comp (.fst ..)
def Φ₁ : 𝔖.Gauge S →* GL (Fin 𝔖.N) (𝔖.W₀ S) := (Units.map (𝔖.step₁ S).Φ.toMonoidHom).comp (.snd ..)

def map : 𝔖.Gauge S →* 𝔖.Gauge S' :=
  (Units.map (ParahoricSubring.map a.toRingHom (𝔖.map_ι₀ a)).toMonoidHom).prodMap (Units.map (ParahoricSubring.map a.toRingHom (𝔖.map_ι₁ a)).toMonoidHom)

variable (h : 𝔖.Gauge S)

theorem res_lin₀ {i j} (a : i ∉ 𝔖.T) (b : j ∈ 𝔖.T) : res (lin₀ h i j) = 0 := h.1.1.2 _ (by simpa) _ (by simpa)
theorem res_lin₁ {i j} (a : i ∈ 𝔖.T) (b : j ∉ 𝔖.T) : res (lin₁ h i j) = 0 := h.2.1.2 _ a _ b

theorem coe_Φ₀ : (Φ₀ h).1 = (𝔖.step₀ S).conj 𝔖.Tᶜ (lin₀ h) := rfl
theorem coe_Φ₁ : (Φ₁ h).1 = (𝔖.step₁ S).conj 𝔖.T (lin₁ h) := rfl
theorem lin₀_map : lin₀ (map a h) = .map (𝔖.map₀ a).toRingHom (lin₀ h) := rfl
theorem lin₁_map : lin₁ (map a h) = .map (𝔖.map₁ a).toRingHom (lin₁ h) := rfl
theorem Φ₀_map : Φ₀ (map a h) = .map (𝔖.map₁ a).toRingHom (Φ₀ h) := Units.ext (Step.map_conj _ _ _ (𝔖.map_ι₀ a) (𝔖.map_ι₁ a) _).symm
theorem Φ₁_map : Φ₁ (map a h) = .map (𝔖.map₀ a).toRingHom (Φ₁ h) := Units.ext (Step.map_conj _ _ _ (𝔖.map_ι₁ a) (𝔖.map_ι₀ a) _).symm

def inner₀ : 𝔖.Gauge S →* Matrix 𝔖.T 𝔖.T S := ⟨⟨fun h => block _ (lin₀ h), by simp⟩, fun g h => by
  simp only [map_mul]; exact block_mul _ fun i j l _ b c => by rw [res_lin₀ h c b, mul_zero]⟩

def inner₁ : 𝔖.Gauge S →* Matrix 𝔖.T 𝔖.T S := ⟨⟨fun h => block _ (lin₁ h), by simp⟩, fun g h => by
  simp only [map_mul]; exact block_mul _ fun i j l a _ c => by rw [res_lin₁ g a c, zero_mul]⟩

def outer₀ : 𝔖.Gauge S →* Matrix {i // i ∉ 𝔖.T} {i // i ∉ 𝔖.T} S := ⟨⟨fun h => block _ (lin₀ h), by simp⟩, fun g h => by
  simp only [map_mul]; exact block_mul _ fun i j l a _ c => by rw [res_lin₀ g a (not_not.1 c), zero_mul]⟩

def outer₁ : 𝔖.Gauge S →* Matrix {i // i ∉ 𝔖.T} {i // i ∉ 𝔖.T} S := ⟨⟨fun h => block _ (lin₁ h), by simp⟩, fun g h => by
  simp only [map_mul]; exact block_mul _ fun i j l _ b c => by rw [res_lin₁ h (not_not.1 c) b, mul_zero]⟩

theorem inner₀_apply (i j) : inner₀ h i j = res (lin₀ h i j) := rfl
theorem inner₁_apply (i j) : inner₁ h i j = res (lin₁ h i j) := rfl
theorem outer₀_apply (i j) : outer₀ h i j = res (lin₀ h i j) := rfl
theorem outer₁_apply (i j) : outer₁ h i j = res (lin₁ h i j) := rfl

open Kronecker in
def tangent : 𝔖.Gauge S →* Matrix 𝔖.Dir 𝔖.Dir S where
  toFun h := fromBlocks (outer₀ h ⊗ₖ (inner₀ h⁻¹)ᵀ) 0 0 ((outer₁ h⁻¹)ᵀ ⊗ₖ inner₁ h)
  map_one' := by simp
  map_mul' g h := by simp [fromBlocks_multiply, mul_kronecker_mul]

def char : 𝔖.Gauge S →* Sˣ := (detMonoidHom.comp tangent).toHomUnits⁻¹

end Gauge

def slope (U : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₁ S)) (V : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S)) : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S) :=
  V * wt (𝔖.ι₀ S) 𝔖.Tᶜ * U.map (𝔖.step₁ S).φ * wt (𝔖.ι₀ S) 𝔖.T

theorem map_slope (U : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₁ S)) (V : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S)) :
    (slope U V).map (𝔖.map₀ a) = slope (U.map (𝔖.map₁ a)) (V.map (𝔖.map₀ a)) := by
  simp [slope, Matrix.map_mul, Function.comp_def, map₀_φ]

open Gauge in
theorem slope_gauge (h : 𝔖.Gauge S) (U : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₁ S)) (V : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S)) :
    slope ((lin₁ h).1 * U * (Φ₀ h⁻¹).1) ((lin₀ h).1 * V * (Φ₁ h⁻¹).1) = (lin₀ h).1 * slope U V * (lin₀ h⁻¹).1.map σ := by
  have a (h : 𝔖.Gauge S) : (Φ₁ h).1 * wt (𝔖.ι₀ S) 𝔖.Tᶜ = wt (𝔖.ι₀ S) 𝔖.Tᶜ * (lin₁ h).1.map (𝔖.step₁ S).φ := (𝔖.step₁ S).Φ_mul_wt h.2.1
  have b (h : 𝔖.Gauge S) : (Φ₀ h).1.map (𝔖.step₁ S).φ * wt (𝔖.ι₀ S) 𝔖.T = wt (𝔖.ι₀ S) 𝔖.T * (lin₀ h).1.map σ := by
    have := congr($((𝔖.step₀ S).Φ_mul_wt h.1.1).map (𝔖.step₁ S).φ)
    simp only [Matrix.map_mul, map_wt, compl_compl, Matrix.map_map, Function.comp_def, φ_φ] at this; exact this
  have c (M : Matrix (Fin 𝔖.N) (Fin 𝔖.N) _) : (lin₁ h⁻¹).1.map (𝔖.step₁ S).φ * ((lin₁ h).1.map (𝔖.step₁ S).φ * M) = M := by
    rw [← mul_assoc, ← Matrix.map_mul, map_inv, Units.inv_mul]; simp
  rw [slope, mul_assoc (_ * V), a]; simp only [slope, Matrix.map_mul, mul_assoc, b, c]

variable (𝔖 S) in
@[ext] structure Window where
  U : GL (Fin 𝔖.N) (𝔖.W₁ S)
  V : GL (Fin 𝔖.N) (𝔖.W₀ S)

namespace Window

open Gauge

variable (x : 𝔖.Window S)

@[simps] def map (x : 𝔖.Window S) : 𝔖.Window S' := ⟨.map (𝔖.map₁ a).toRingHom x.U, .map (𝔖.map₀ a).toRingHom x.V⟩

@[simp] theorem map_id : x.map (.id _ _) = x := rfl
@[simp] theorem map_map : (x.map a).map b = x.map (b.comp a) := rfl

instance : SMul (𝔖.Gauge S) (𝔖.Window S) := ⟨fun h x => ⟨lin₁ h * x.U * Φ₀ h⁻¹, lin₀ h * x.V * Φ₁ h⁻¹⟩⟩

theorem smul_U (h : 𝔖.Gauge S) : (h • x).U = lin₁ h * x.U * Φ₀ h⁻¹ := rfl
theorem smul_V (h : 𝔖.Gauge S) : (h • x).V = lin₀ h * x.V * Φ₁ h⁻¹ := rfl

instance : MulAction (𝔖.Gauge S) (𝔖.Window S) where
  one_smul x := by ext1 <;> simp [smul_U, smul_V]
  mul_smul g h x := by ext1 <;> simp [-map_inv, smul_U, smul_V, mul_assoc]

theorem map_smul (h : 𝔖.Gauge S) : (h • x).map a = Gauge.map a h • x.map a := by
  ext1 <;> simp only [map_U, map_V, smul_U, smul_V, ← map_inv (Gauge.map a), lin₀_map, lin₁_map, Φ₀_map, Φ₁_map, map_mul]

theorem slope_map : slope (x.map a).U.1 (x.map a).V.1 = (slope x.U.1 x.V.1).map (𝔖.map₀ a) := (map_slope a x.U.1 x.V.1).symm

end Window

def lower {R : Type} [CommRing R] (v : 𝔖.Cell → R) : Matrix (Fin 𝔖.N) (Fin 𝔖.N) R :=
  .of fun i j => if h : i ∉ 𝔖.T ∧ j ∈ 𝔖.T then v (⟨i, h.1⟩, ⟨j, h.2⟩) else 0

@[simp] theorem lower_apply {R : Type} [CommRing R] (v : 𝔖.Cell → R) (i : {i // i ∉ 𝔖.T}) (j : 𝔖.T) : lower v i j = v (i, j) := dite_eq_left ⟨i.2, j.2⟩

theorem lower_mul_lower {R : Type} [CommRing R] (v w : 𝔖.Cell → R) : lower v * lower w = 0 := by
  ext i j; rw [mul_apply]; exact Finset.sum_eq_zero fun l _ => by by_cases h : l ∈ 𝔖.T <;> simp [lower, h]

@[simps] def unip {A : Type} [Ring A] (x : A) (h : x * x = 0) : Aˣ := ⟨1 + x, 1 - x, by simp [add_mul, mul_sub, h], by simp [mul_add, sub_mul, h]⟩

theorem apply_nil (s : S →ₐ[𝔖.k] 𝔖.k) {v : S} (h : IsNilpotent v) : s v = 0 := (h.map s).eq_zero

theorem map_lower {R R' φ : Type} [CommRing R] [CommRing R'] [FunLike φ R R'] [RingHomClass φ R R'] (f : φ) (v : 𝔖.Cell → R) :
    (lower v).map f = lower fun i => f (v i) := by
  ext i j; simp [lower, apply_dite f]

@[simp] theorem lower_zero {R : Type} [CommRing R] : (lower fun _ : 𝔖.Cell => (0 : R)) = 0 := by ext i j; simp [lower]

def move₀ (v : 𝔖.Dir → S) : GL (Fin 𝔖.N) (𝔖.W₀ S) := unip (lower fun i => teich _ (v (.inl i))) (lower_mul_lower ..)
def move₁ (v : 𝔖.Dir → S) : GL (Fin 𝔖.N) (𝔖.W₁ S) := unip (lower fun i => teich _ (v (.inr i)))ᵀ (by rw [← transpose_mul, lower_mul_lower]; rfl)

@[simp] theorem move₀_zero : (𝔖.move₀ fun _ => (0 : S)) = 1 := by ext1; simp [move₀]
@[simp] theorem move₁_zero : (𝔖.move₁ fun _ => (0 : S)) = 1 := by ext1; simp [move₁]

theorem map_move₀ (v : 𝔖.Dir → S) : (move₀ v).1.map (𝔖.map₀ a) = (move₀ fun i => a (v i)).1 := by simp [move₀, Matrix.map_add, map_lower]
theorem map_move₁ (v : 𝔖.Dir → S) : (move₁ v).1.map (𝔖.map₁ a) = (move₁ fun i => a (v i)).1 := by
  simp [move₁, Matrix.map_add, transpose_map, map_lower]

end Legs

export Legs (slope)
end ArthurParameters.Ambient
