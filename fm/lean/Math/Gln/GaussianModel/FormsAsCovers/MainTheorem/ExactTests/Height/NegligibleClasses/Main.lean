import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.NegligibleClasses.ExponentialDichotomy
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.NegligibleClasses.ConstantPaths

noncomputable section
namespace FormsAsCovers.Summit.Height
open Filter Topology TensorProduct FormsAsCovers.Infinity FormsAsCovers.Tests
open FormsAsCovers.Summit.Exact (TheoryConstantsCost Fit)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X aeval)
variable {P I : Type} [Divisors P]

def Tames (κ : TheoryConstantsCost) (z W H F : P → ℝ) (R : ℝ) (θ : Tests.Poly P) (ε : ℝ) : Prop :=
  ∀ᶠ T in (whole P).rich, Fit κ T → R • T.H - H ∈ T.Nef → Near.Tame T z W F (aeval T.log θ) ε ε

namespace Scope
variable {S : Scope P I}

theorem exists_tames {σ τ : Type} {u : σ → I → P → ℝ} {c : τ → I → ℝ} (hu : ∀ s, u s ∈ moderate P S.l) (hc : ∀ t, Slow S.l (c t)) (g : S.Δ ∈ growing P) (pos : 0 ≤ S.Δ)
    {Φ : MvPolynomial (σ ⊕ τ) ℝ} (h : MvPolynomial.eval₂ ((algebraMap ℂ S.A).comp Complex.ofRealHom) (Sum.elim (S.cl ∘ u) (S.scalar ∘ c)) Φ = 0) :
    ∃ H, IsConvex H ∧ ∀ R, ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, S.l i = n →
      Tames S.κ S.z S.W H (S.piece i) R (X (S.Δ n) * aeval (Sum.elim (fun s => X (u s i)) fun t => .C (c t i)) Φ) ε := by
  let x : σ ⊕ τ → S.normed := Sum.elim (fun s => var (hu s)) fun t => ⟨_, normed_slow (hc t)⟩
  have zero : aeval x Φ ∈ S.null := ComplexifiedQuotient.of_eq_zero.1 <| .trans (by
    rw [MvPolynomial.comp_aeval_apply]; exact congrArg (MvPolynomial.eval₂ _ · Φ) (funext (Sum.rec (fun s => (cl_eq (hu s)).symm) fun t => (scalar_eq (hc t)).symm))) h
  obtain ⟨H, cH, nil⟩ := (eventually_convex.and (zero _ g pos le_rfl)).exists
  refine ⟨H, cH, fun R ε p => ?_⟩
  filter_upwards [eventually_comap.1 (nil R 1), tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p] with n nil small i e
  subst e
  have same : (aeval x Φ).1 i = aeval (Sum.elim (fun s => X (u s i)) fun t => .C (c t i)) Φ :=
    (MvPolynomial.comp_aeval_apply x ((Pi.evalAlgHom ℝ _ i).comp S.normed.val) Φ).trans (congrArg (aeval · Φ) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  exact same ▸ (eventually_inf_principal.1 ((nil i rfl).mono (small.trans' (by rw [pow_one]; gcongr; simp)))).mono fun _ => and_imp.1

end Scope
end FormsAsCovers.Summit.Height
