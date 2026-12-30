import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Derivation.WordSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top
  AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra Filter Topology
noncomputable section

variable (p : ℕ) [Fact p.Prime]

def der_Lin {V : Type} {R : ℕ} (μ : V → List (Fin R) → ℤ_[p]) (n : ℕ) (T : V → V) : Prop :=
  ∃ M : Matrix (W0 R n) (W0 R n) ℤ_[p], ∀ v (w : W0 R n), μ (T v) w.1 = ∑ w', M w w' * μ v w'.1

theorem der_mul_app {V : Type} {R : ℕ} (μ : V → List (Fin R) → ℤ_[p]) (n : ℕ)
    (M1 M2 : Matrix (W0 R n) (W0 R n) ℤ_[p]) (v : V) (w : W0 R n) :
    ∑ w', (M1 * M2) w w' * μ v w'.1 = ∑ w', M1 w w' * ∑ w'', M2 w' w'' * μ v w''.1 := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem der_Lin_comp {V : Type} {R : ℕ} {μ : V → List (Fin R) → ℤ_[p]} {n : ℕ} {T1 T2 : V → V}
    (h1 : der_Lin p μ n T1) (h2 : der_Lin p μ n T2) : der_Lin p μ n (fun v => T1 (T2 v)) := by
  obtain ⟨M1, h1⟩ := h1
  obtain ⟨M2, h2⟩ := h2
  refine ⟨M1 * M2, fun v w => ?_⟩
  rw [h1, der_mul_app]
  simp only [h2]

variable {V : Type} [Group V] [TopologicalSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
  {μ : V → List (Fin R) → ℤ_[p]}

theorem der_Lin_left (hμ : IsMagnusSeries₂ p b μ) (n : ℕ) (g : V) : der_Lin p μ n (fun v => g * v) := by
  refine ⟨Matrix.of fun w w' => ∑ u : W0 R n, if u.1 ++ w'.1 = w.1 then μ g u.1 else 0,
    fun v w => ?_⟩
  have := congrFun (der_m_mul p (RingHom.id _) hμ n g v) w
  simp only [der_m, RingHom.id_apply, truncMul] at this
  rw [this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

theorem der_Lin_right (hμ : IsMagnusSeries₂ p b μ) (n : ℕ) (g : V) : der_Lin p μ n (fun v => v * g) := by
  refine ⟨Matrix.of fun w w' => ∑ u : W0 R n, if w'.1 ++ u.1 = w.1 then μ g u.1 else 0,
    fun v w => ?_⟩
  have := congrFun (der_m_mul p (RingHom.id _) hμ n v g) w
  simp only [der_m, RingHom.id_apply, truncMul] at this
  rw [this]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · ring
  · simp

theorem apply_one_eq_one_of_cocycle_on_subgroup {H : Subgroup (padicInertiaSubgroup p)} {ρ : H →* MulAut V} {f : H → V}
    {Hf : Subgroup (padicInertiaSubgroup p)}
    (h : ∀ σ τ : H, (σ : padicInertiaSubgroup p) ∈ Hf → (τ : padicInertiaSubgroup p) ∈ Hf → f (σ * τ) = f σ * ρ σ (f τ)) :
    f 1 = 1 := by
  have := h 1 1 Hf.one_mem Hf.one_mem
  rw [mul_one, map_one, MulAut.one_apply] at this
  simpa using this

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation
