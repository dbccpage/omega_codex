import Mathlib
noncomputable section
namespace ArtinSoluble.X.PoincareLemmaSymmetricSpace
open Function Complex
variable {A L : Type} {n : ℕ}

def pair [Ring A] : ∀ n, ((Fin n → A) → ℂ) → (Fin (n + 1) → A) → ℂ
  | 0, _, _ => 0
  | n + 1, f, X => ∑ i : Fin (n + 1), ∑ j ≥ i, (-1) ^ (i + j : ℕ) *
    f (Fin.cons (X i.castSucc * X j.succ - X j.succ * X i.castSucc) (j.removeNth (i.castSucc.removeNth X)))

theorem pair_comp [Ring A] [Ring L] {r : A → L} (h : ∀ a b, r (a * b - b * a) = r a * r b - r b * r a) (f X) :
    pair n (fun X => f (r ∘ X)) X = pair n f (r ∘ X) := by
  cases n <;> simp only [pair, Fin.comp_cons, h]; rfl

section
variable [AddCommGroup L] [Module ℂ L]

variable (L n) in
def MultilinearFunctions : Submodule ℂ ((Fin n → L) → ℂ) := LinearMap.range (⟨⟨(⇑), fun _ _ => rfl⟩, fun _ _ => rfl⟩ : MultilinearMap ℂ (fun _ : Fin n => L) ℂ →ₗ[ℂ] (Fin n → L) → ℂ)

theorem MultilinearFunctions.alt (f : L [⋀^Fin n]→ₗ[ℂ] ℂ) : ⇑f ∈ MultilinearFunctions L n := ⟨f, rfl⟩

theorem MultilinearFunctions.sum {ι : Type} {s : Finset ι} {c : ι → ℂ} {f : ι → (Fin n → L) → ℂ} (h : ∀ i ∈ s, f i ∈ MultilinearFunctions L n) : (fun X => ∑ i ∈ s, c i * f i X) ∈ MultilinearFunctions L n := by
  rw [← Finset.sum_fn]; exact sum_mem fun i m => (MultilinearFunctions L n).smul_mem (c i) (h i m)

theorem MultilinearFunctions.mid (F : L → (Fin n → L) → ℂ) (h : ∀ Z, F Z ∈ MultilinearFunctions L n) (k : ∀ X, IsLinearMap ℂ (F · X)) (i : Fin (n + 1)) :
    (fun X => F (X i) (i.removeNth X)) ∈ MultilinearFunctions L (n + 1) := by
  choose f e using h
  obtain rfl : _ = F := funext e
  exact ⟨LinearMap.uncurryMid i ⟨⟨f, fun a b => MultilinearMap.ext fun X => (k X).1 a b⟩, fun a b => MultilinearMap.ext fun X => (k X).2 a b⟩, rfl⟩

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem MultilinearFunctions.der (f : A → L [⋀^Fin n]→ₗ[ℂ] ℂ) (h : ∀ X, DifferentiableAt ℝ (f · X) 0) (v) : (fun X => fderiv ℝ (f · X) 0 v) ∈ MultilinearFunctions L n :=
  ⟨⟨fun X => fderiv ℝ (f · X) 0 v, fun X i a b => by simp only [AlternatingMap.map_update_add]; rw [fderiv_fun_add (h _) (h _)]; rfl,
    fun X i c a => by simp only [AlternatingMap.map_update_smul]; rw [fderiv_fun_const_smul (h _)]; rfl⟩, rfl⟩

variable [Module ℝ L] [IsScalarTower ℝ ℂ L]

variable (A L) in
structure Cx where
  r : A →ₗ[ℝ] L
  re : L → A
  im : L → A
  dec : ∀ Z, r (re Z) + I • r (im Z) = Z
  re_eq : ∀ a b, re (r a + I • r b) = a
  im_eq : ∀ a b, im (r a + I • r b) = b

namespace Cx
variable (C : Cx A L) {f g : (Fin n → L) → ℂ}

@[simp] theorem re_r (a) : C.re (C.r a) = a := by simpa using C.re_eq a 0
@[simp] theorem im_r (a) : C.im (C.r a) = 0 := by simpa using C.im_eq a 0

theorem linear (f : A →ₗ[ℝ] ℂ) : IsLinearMap ℂ fun Z => f (C.re Z) + I * f (C.im Z) := by
  refine ⟨fun Y Z => ?_, fun c Z => ?_⟩
  · rw [show Y + Z = C.r (C.re Y + C.re Z) + I • C.r (C.im Y + C.im Z) by rw [map_add, map_add, smul_add, add_add_add_comm, C.dec, C.dec],
      C.re_eq, C.im_eq, map_add, map_add]; ring
  · rw [show c • Z = C.r (c.re • C.re Z - c.im • C.im Z) + I • C.r (c.re • C.im Z + c.im • C.re Z) by
      conv_lhs => rw [← C.dec Z]
      simp only [map_add, map_sub, map_smul]; match_scalars <;> simp [Complex.ext_iff], C.re_eq, C.im_eq]
    apply Complex.ext <;> simp <;> ring

theorem expand (h : f ∈ MultilinearFunctions L n) (X) : f X = ∑ s : Fin n → Bool, (∏ i, cond (s i) 1 I) * f (C.r ∘ fun i => cond (s i) (C.re (X i)) (C.im (X i))) := by
  obtain ⟨f, rfl⟩ := h
  have := f.map_sum fun i b => cond b 1 I • C.r (cond b (C.re (X i)) (C.im (X i)))
  simp only [f.map_smul_univ, Fintype.sum_bool, cond_true, cond_false, one_smul, C.dec] at this
  exact this

theorem ext_of (hf : f ∈ MultilinearFunctions L n) (hg : g ∈ MultilinearFunctions L n) (e : ∀ Y, f (C.r ∘ Y) = g (C.r ∘ Y)) (X) : f X = g X := by
  rw [C.expand hf, C.expand hg]; simp only [e]

variable [FiniteDimensional ℝ A]

theorem basis_sum {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ A) (f : MultilinearMap ℝ (fun _ : Fin n => A) ℂ) (v) :
    f v = ∑ s : Fin n → ι, (∏ i, b.repr (v i) (s i)) • f fun i => b (s i) := by
  simpa only [f.map_smul_univ, b.sum_repr] using f.map_sum fun i j => b.repr (v i) j • b j

theorem exists_res (f : L [⋀^Fin n]→ₗ[ℂ] ℂ) : ∃ g : A [⋀^Fin n]→L[ℝ] ℂ, ∀ Y, g Y = f (C.r ∘ Y) :=
  let g := (f.toMultilinearMap.restrictScalars ℝ).compLinearMap fun _ => C.r
  have b := Module.finBasis ℝ A
  ⟨⟨⟨g, (continuous_congr (basis_sum b g)).2 (continuous_finset_sum _ fun s _ => (continuous_finset_prod _ fun i _ =>
    (b.coord (s i)).continuous_of_finiteDimensional.comp (continuous_apply i)).smul continuous_const)⟩,
    fun v _ _ e => f.map_eq_zero_of_eq (C.r ∘ v) (congrArg C.r e)⟩, fun _ => rfl⟩

theorem exists_ext (g : A [⋀^Fin n]→L[ℝ] ℂ) : ∃ f : L [⋀^Fin n]→ₗ[ℂ] ℂ, ∀ Y, f (C.r ∘ Y) = g Y := by
  have b := Module.finBasis ℝ A
  obtain ⟨f, e⟩ : ∃ f : MultilinearMap ℂ (fun _ : Fin n => L) ℂ, ∀ Y : Fin n → A, f (fun i => C.r (Y i)) = g Y :=
    ⟨∑ s : Fin n → _, (MultilinearMap.mkPiRing ℂ (Fin n) (g fun i => b (s i))).compLinearMap fun i =>
      (C.linear (ofRealCLM.toLinearMap ∘ₗ b.coord (s i))).mk', fun Y => .trans (by simp) (basis_sum b g.toMultilinearMap Y).symm⟩
  refine ⟨(n.factorial : ℂ)⁻¹ • f.alternatization, fun Y => (inv_mul_eq_iff_eq_mul₀ (mod_cast n.factorial_ne_zero)).2 ?_⟩
  simpa [MultilinearMap.alternatization_apply, e] using DFunLike.congr_fun g.toAlternatingMap.coe_alternatization Y

end Cx
end

theorem MultilinearFunctions.pair [Ring L] [Algebra ℂ L] (f : L [⋀^Fin n]→ₗ[ℂ] ℂ) : pair n f ∈ MultilinearFunctions L (n + 1) := by
  cases n with | zero => exact zero_mem _ | succ n
  unfold PoincareLemmaSymmetricSpace.pair
  rw [← Finset.sum_fn]
  refine sum_mem fun i _ => MultilinearFunctions.sum fun j m => ?_
  rw [← Fin.succAbove_castSucc_of_le i j (Finset.mem_Ici.1 m)]
  let F := f.curryLeft
  refine MultilinearFunctions.mid (fun a X => F (a * X j - X j * a) (j.removeNth X)) (fun a => MultilinearFunctions.mid (fun b X => F (a * b - b * a) X) (fun _ => MultilinearFunctions.alt _) ?_ j) ?_ i.castSucc <;>
    refine fun X => ⟨fun a b => ?_, fun a b => ?_⟩ <;> simp [mul_add, add_mul] <;> ring

end ArtinSoluble.X.PoincareLemmaSymmetricSpace
