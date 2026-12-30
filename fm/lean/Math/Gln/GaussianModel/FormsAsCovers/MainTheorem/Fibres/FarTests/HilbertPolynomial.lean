import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Finite.Defs
import Gln.GaussianModel.FormsAsCovers.Period.Local.InverseOfDirectImage

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves Filter Topology
open Grand.Limit (Divisors)

theorem exists_linearLimit : ∃ Λ : (ℕ → ℝ) →ₗ[ℝ] ℝ, ∀ ⦃u a⦄, Tendsto u (hyperfilter ℕ) (𝓝 a) → Λ u = a := by
  let V : Submodule ℝ (ℕ → ℝ) := ⟨⟨⟨{u | ∃ a, Tendsto u (hyperfilter ℕ) (𝓝 a)}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩⟩, 0, tendsto_const_nhds⟩, fun c _ ⟨_, a⟩ => ⟨_, a.const_mul c⟩⟩
  choose f lim using fun u : V => u.2
  obtain ⟨Λ, e⟩ := LinearMap.exists_extend (p := V) ⟨⟨f, fun u v => tendsto_nhds_unique (lim _) ((lim u).add (lim v))⟩, fun c u => tendsto_nhds_unique (lim _) ((lim u).const_mul c)⟩
  exact ⟨Λ, fun u a h => (LinearMap.congr_fun e ⟨u, a, h⟩).trans (tendsto_nhds_unique (lim _) h)⟩

variable {P : Type} [Divisors P] (H : (convex P).Convex) (C : ℕ)

def translate : AddMonoidAlgebra ℝ (Deg H) →ₐ[ℝ] Module.End ℝ (Deg H → ℝ) :=
  AddMonoidAlgebra.lift _ _ _ ⟨⟨fun u => .funLeft ℝ ℝ (u.toAdd + ·), by ext; simp⟩, fun u v => by ext; simp [add_assoc, add_left_comm]⟩

open Classical in
def difference (u : P → ℝ) : AddMonoidAlgebra ℝ (Deg H) := 1 - if h : -u ∈ Deg H then .single ⟨-u, h⟩ 1 else 1

def derive : Tests.Poly P →ₐ[ℝ] Module.End ℝ (Deg H → ℝ) :=
  (translate H).comp (MvPolynomial.aeval fun u => Polynomial.aeval (difference H u) (.X * (exists_logPoly (2 * C)).choose))

def hilbertTest (d : ℕ) [NeZero d] (ζ : Exact.Class P) (D : P → ℝ) : (Deg H → ℝ) →ₗ[ℝ] ℝ :=
  exists_linearLimit.choose ∘ₗ .pi fun j => .proj 0 ∘ₗ derive H (Cox.const d 0) (ζ.poly D j)

variable {H} {T : Sheaves P} (div : T.Div = Deg H)
include div

theorem derive_eq (θ) (χ : T.Ob → ℝ) (M) : derive H T.C θ (fun g => χ (T.twist g M)) = fun g : Deg H => T.op θ χ (T.twist g M) := by
  induction θ using MvPolynomial.induction_on generalizing χ with
  | C c => simp only [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
  | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]; rfl
  | mul_X θ u a =>
    rw [op_mul, ← a, map_mul, Module.End.mul_apply]
    have one (χ : T.Ob → ℝ) : translate H (difference H u) (fun g => χ (T.twist g M)) = fun g : Deg H => T.act (1 - T.shift (-u)) χ (T.twist g M) := by
      by_cases m : -u ∈ Deg H
      · ext g; rw [difference, dite_eq_left m]; simp [translate, act_shift (div.ge m), T.twist_add (div.ge m) (div.ge g.2)]
      · rw [difference, shift, dite_eq_right m, dite_eq_right (div ▸ m)]; simp; rfl
    have all (q : Polynomial ℝ) : ∀ χ : T.Ob → ℝ,
        translate H (q.aeval (difference H u)) (fun g => χ (T.twist g M)) = fun g : Deg H => T.act (q.aeval (1 - T.shift (-u))) χ (T.twist g M) := by
      induction q using Polynomial.induction_on with intro χ
      | C c => simp only [Polynomial.aeval_C, AlgHom.commutes]; rfl
      | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]; rfl
      | monomial n c a => rw [pow_succ, ← mul_assoc]; simp only [map_mul _ _ Polynomial.X, map_mul (translate H), map_mul T.act, Module.End.mul_apply, Polynomial.aeval_X, one, a]
    congr 1
    rw [derive, AlgHom.comp_apply, MvPolynomial.aeval_X, all, op_X, map_mul _ Polynomial.X, Polynomial.aeval_X]; rfl

theorem hilbertTest_eq {d : ℕ} [NeZero d] (const : T.C = Cox.const d 0) {ζ : Exact.Class P} {D χ M a} (h : Tendsto (fun j => T.op (ζ.poly D j) χ M) (hyperfilter ℕ) (𝓝 a)) :
    hilbertTest H d ζ D (fun g => χ (T.twist g M)) = a :=
  exists_linearLimit.choose_spec (h.congr fun j => by simp [← const, derive_eq div, T.twist_zero])

omit div

variable {d : ℕ} [NeZero d] {X : Model P d} (Y : X.Over) (H)

abbrev theory : Sheaves P := (Y.all.cox H).sheaves (Y.all.regular H) Y.Cᵐᵒᵖ

theorem isTrue_theory : IsTrue d (theory H Y) := ⟨_, _, _, _, _, _, _, _, _, rfl⟩

theorem div_theory : (theory H Y).Div = Deg H := Submodule.ext fun u => (Y.all.cox H).mem_div.trans ⟨fun ⟨g, e⟩ => e ▸ g.2, fun m => ⟨⟨u, m⟩, rfl⟩⟩

theorem chi_eq_euler (E : Y.Cx H) : E.obj.chi = fun g : Deg H => Period.Local.euler ((theory H Y).twist g (Cox.ob E)) := funext fun g => by
  erw [Cox.twist_eq (K := Y.all.cox H) (g := g), Period.Local.euler_ob_eq_chi]
  exact ((Grand.GradedComplexes.chi_twist ..).trans (by simp)).symm

end FormsAsCovers.Summit.Fibres
