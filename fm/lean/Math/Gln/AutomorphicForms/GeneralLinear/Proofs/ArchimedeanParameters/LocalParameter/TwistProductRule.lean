import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.RankOneEigenvalues
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.TransposeOperator

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantCharacterTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.MatrixDerivatives (ex ex_zero)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H)

section rho
variable {ρ : H → ℂ} (hρ : ∀ g y, ρ (g * j y) = ρ g)
include hρ

theorem lie_rho (X : Matrix (Fin n) (Fin n) 𝕜) (F : H → ℂ) : lie j X (fun g => F g * ρ g) = fun g => lie j X F g * ρ g := by
  funext g
  unfold lie
  simp only [hρ]
  exact deriv_mul_const_field _

theorem dE_mul_invariant (a b : Fin n) (F : H → ℂ) : elementaryLieDerivative j a b (fun g => F g * ρ g) = fun g => elementaryLieDerivative j a b F g * ρ g := by
  funext g
  unfold elementaryLieDerivative
  rw [lie_rho j hρ, lie_rho j hρ]
  ring

theorem inf_rho (w : H → ℂ) (l : Multiset ℂ) (h : InfAt j w l) : InfAt j (fun g => w g * ρ g) l := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun g => ?_, fun u g => ?_⟩
  · obtain ⟨Φ, a, b⟩ := h2 g
    exact ⟨fun y => Φ y * ρ g, a.mul contDiffOn_const, fun y => by show w (g * j y) * ρ (g * j y) = Φ y.val * ρ g; rw [hρ, b]⟩
  · have key : ∀ (σ : Equiv.Perm (Fin n)) (L : List (Fin n)),
        L.foldr (fun b f x => elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) (fun g => w g * ρ g) =
          fun g => L.foldr (fun b f x => elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) w g * ρ g := by
      intro σ L
      induction L with
      | nil => rfl
      | cons b L ih =>
        rw [List.foldr_cons, ih, dE_mul_invariant j hρ]
        funext x
        rw [List.foldr_cons]
        split_ifs <;> ring
    have := h3 u g
    unfold capelli at this ⊢
    simp only [key]
    rw [← mul_assoc, ← this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ => by ring
end rho

theorem smoothAt_id_comp_mul_left {φ : H → ℂ} (h : SmoothAt j φ) (g : H) : SmoothAt (MonoidHom.id _) fun y => φ (g * j y) := by
  intro y
  obtain ⟨Φ, a, b⟩ := h (g * j y)
  exact ⟨Φ, a, fun z => by rw [← b z]; show φ (g * j (y * z)) = _; rw [map_mul, mul_assoc]⟩

theorem lie_dif {φ : H → ℂ} (h : SmoothAt j φ) (X : Matrix (Fin n) (Fin n) 𝕜) (g : H) :
    HasDerivAt (fun t : ℝ => φ (g * j (ex X t))) (lie j X φ g) 0 := by
  have := (GeneralLinearForms.Proofs₂.PeelingRankOne.lie_has (smoothAt_id_comp_mul_left j h g) X 1).differentiableAt
  simp only [one_mul] at this
  exact this.hasDerivAt

theorem lie_lin {φ φ' : H → ℂ} (h : SmoothAt j φ) (h' : SmoothAt j φ') (b : ℂ) (X : Matrix (Fin n) (Fin n) 𝕜) :
    lie j X (fun g => φ g + b * φ' g) = fun g => lie j X φ g + b * lie j X φ' g := by
  funext g
  exact ((lie_dif j h X g).add ((lie_dif j h' X g).const_mul b)).deriv

theorem lie_chr {φ c : H → ℂ} {κ : GL (Fin n) 𝕜 → ℂ} (h : SmoothAt j φ) (hκ : SmoothAt (MonoidHom.id _) κ) (h1 : κ 1 = 1)
    (hc : ∀ g y, c (g * j y) = c g * κ y) (X : Matrix (Fin n) (Fin n) 𝕜) :
    lie j X (fun g => φ g * c g) = fun g => (lie j X φ g + lie (MonoidHom.id _) X κ 1 * φ g) * c g := by
  funext g
  have a := lie_dif j h X g
  have b := lie_dif (MonoidHom.id _) hκ X 1
  simp only [one_mul, MonoidHom.id_apply] at b
  have := a.mul (b.const_mul (c g))
  have e : lie j X (fun g => φ g * c g) g = deriv (fun t : ℝ => φ (g * j (ex X t)) * (c g * κ (ex X t))) 0 := by
    unfold lie; simp only [hc]; rfl
  refine e.trans (this.deriv.trans ?_)
  rw [ex_zero, map_one, mul_one, h1]; ring

end GeneralLinearForms.Proofs₂.DeterminantCharacterTwist
