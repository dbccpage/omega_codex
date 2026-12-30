import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.Hecke
import Gln.GaussianModel.FiniteCovers.Statement.ClassicalModularForms

noncomputable section
namespace FiniteCoverTheory.Rational
open NumberField Matrix.GeneralLinearGroup RankTwoForms.Statement Automorphic.Example Statement Topology
open Filter hiding map
open GaussianFoundations.Ideles (ev arch Adele.ext Place pnorm pnorm_pos)
open mixedEmbedding (mixedSpace)
open scoped AdeleRing MatrixGroups Classical
variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {Φ : Mat → ℂ} {φ : GL (Fin 2) 𝔸[ℚ] → ℂ} {s : ℂ} {a : ℕ → ℂ} {u : GL (Fin 2) 𝔸[ℚ]}

def coord (x : mixedSpace ℚ) : ℝ := x.1 ⟨Rat.infinitePlace, IsTotallyReal.isReal _⟩

theorem coord_injective : coord.Injective := fun _ _ h =>
  Prod.ext (funext fun w => Subsingleton.elim ⟨Rat.infinitePlace, IsTotallyReal.isReal _⟩ w ▸ h)
    (funext fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal _)).elim)

theorem eventually_det {X : Type} [TopologicalSpace X] {g : X → Mat} {x} (c : Continuous g) (p : 0 < (g x).det) : ∀ᶠ y in 𝓝 x, 0 < (g y).det :=
  (c.matrix_det.tendsto x).eventually_const_lt p

theorem eventually_line (E : Mat) : ∀ᶠ t : ℝ in 𝓝 0, 0 < (1 + t • E).det := eventually_det (by fun_prop) (by simp)

omit [NeZero N] in
theorem OnGroup.centre (H : OnGroup χ Φ s a) {g : Mat} (p : 0 < g.det) : ∑ i, der i i Φ g = 0 := by
  obtain ⟨D, d⟩ := (H.smooth (g := Matrix.of.symm g) p).differentiableAt two_ne_zero
  have k (E : Mat) : deriv (fun t : ℝ => Φ (g * (1 + t • E))) 0 = D (Matrix.of.symm (g * E)) := by
    simp only [mul_add, mul_one, mul_smul_comm]; exact HasDerivAt.deriv (d.hasLineDerivAt _)
  rw [Fin.sum_univ_two, der, der, k, k, ← map_add]
  refine (congrArg D (mul_add g _ _).symm).trans ((k _).symm.trans (.trans (EventuallyEq.deriv_eq ?_) (deriv_const 0 (Φ g))))
  filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by simp)] with t l
  rw [← H.central p (t := 1 + t) (by linarith), ← Fin.sum_univ_two (fun i => Matrix.single i i (1 : ℝ)), Matrix.sum_single_one]
  simp [mul_add, add_smul]

namespace Lifts
variable (L : Lifts N Φ φ)
include L

theorem near_eq (γ) (h : u ∈ level N) {A} {B : Mat} (e : ∀ i j, coord (A i j) = B i j) (p : 0 < (1 + B).det) :
    near φ (map rat γ * u) A = Φ (part u * (1 + B)) := by
  obtain ⟨w, r, o⟩ := exists_real p
  have k : w.1 = 1 + (Matrix.of A).map infiniteAdele := Matrix.ext fun i j => by
    refine Adele.ext (coord_injective ((congrFun₂ r i j).trans ?_)) fun v => (congrArg (·.1 i j) (o v)).trans ?_
    · have : real (infiniteAdele (A i j)) = B i j := (congrArg coord ((InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).apply_symm_apply _)).trans (e i j)
      change _ = real _; simp [this, Matrix.one_apply]
    · simp [show ev v (infiniteAdele (A i j)) = 0 from rfl, Matrix.one_apply]
  rw [near, dite_eq_left ⟨w, k⟩, ← r, ← map_mul part, ← L γ _ (mul_mem h (level_of_real o (r ▸ p))), mul_assoc]
  congr 3; exact Units.ext k.symm

theorem lie (σ i j) : Lifts N (der i j Φ) (lie σ i j φ) := fun γ u h => by
  have k (z : ℂ) : deriv (fun t : ℝ => near φ (map rat γ * u) (t • Matrix.single i j (atEmbedding σ z))) 0 =
      deriv (fun t : ℝ => Φ (part u * (1 + t • Matrix.single i j z.re))) 0 :=
    EventuallyEq.deriv_eq ((eventually_line (.single i j z.re)).mono fun t => L.near_eq γ h fun k l => by
      change coord (t • Matrix.single i j (atEmbedding σ z) k l) = _
      simp only [Matrix.smul_apply, Matrix.single_apply]; split_ifs <;> simp [coord, atEmbedding, Subsingleton.elim _ σ])
  simp only [Statement.lie, k]
  simp [der]

theorem hasExponents (H : OnGroup χ Φ s a) (σ) : HasExponents φ σ s (-s) := by
  constructor <;> intro g <;> obtain ⟨γ, u, h, rfl⟩ := exists_level N g
  · let B (A : Fin 2 → Fin 2 → mixedSpace ℚ) : Mat := .of fun i j => coord (A i j)
    have z : B 0 = 0 := rfl
    have c : ContDiff ℝ 2 fun A i j => (part u * (1 + B A)) i j := by
      simp only [Matrix.mul_apply, Matrix.add_apply, B, Matrix.of_apply, coord]; fun_prop
    refine ((H.smooth ?_).comp 0 c.contDiffAt).congr_of_eventuallyEq ((eventually_det (g := (1 + B ·)) ?_ (by simp [z])).mono
      fun A => L.near_eq γ h fun _ _ => rfl)
    · rw [z, add_zero, mul_one]; exact det_part h.1
    · exact continuous_const.add (continuous_matrix fun i j => by simp only [B, Matrix.of_apply, coord]; fun_prop)
  · simp only [L.lie σ _ _ γ u h, H.centre (det_part h.1), add_neg_cancel, zero_mul]
  · simp only [(L.lie σ _ _).lie σ _ _ γ u h, H.casimir (det_part h.1), L γ u h]; ring

end Lifts

open Polynomial in
theorem OnGroup.hasAdelicForm {w : ℕ} (H : OnGroup χ Φ s fun p => a p / (√p : ℝ) ^ w) : HasAdelicForm χ a w s := by
  obtain ⟨φ, L⟩ := H.exists_lift
  obtain ⟨f, rfl, l, e⟩ := L.exists_eigenform H
  refine ⟨f, L.hasExponents H, fun v => ⟨l ▸ dvd_level_iff, fun _ => ?_⟩⟩
  have p := pnorm_pos v
  obtain ⟨t, d⟩ := e v
  rw [eq_div_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (by positivity)))] at t
  have q : (pnorm v : ℂ) = (√(pnorm v) : ℝ) ^ 2 := by exact_mod_cast (Real.sq_sqrt p.le).symm
  simp only [polynomial, heckePolynomial, satake, show v.asIdeal.absNorm = pnorm v from rfl, ← t, ← d]
  rw [q]; simp; ring

end FiniteCoverTheory.Rational
