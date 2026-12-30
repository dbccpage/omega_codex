import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Purity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.LevelDescent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Gaussian
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open SliceTheory SliceTheory.Can Filter Function
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] {D : Setting p}
  {X : R.Slice D.toR} [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower ℚ_[p] (PadicAlgCl p) C] [NormedAlgebra (Ultra ℂ_[p]) C]
  [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) C] {Q : Finset D.Probe} {𝒯 : Fam.Tower D X.Λ}

theorem IsMax.lift {S n γ} (m : IsMax (D := D) (S := S) (n := n) Q γ) {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
    (y : Cl D.K.toSubgroup S →ₜ* G) (k : ∀ q ∈ Q, y (cl D.K S q.φ) = 1) : ∃ l : _ →ₜ* G, ∀ g, l (γ g) = y g := by
  obtain ⟨r, φ, σ, b⟩ : ∃ (n : ℕ) (φ : G →* Multiplicative (Fin n → ℤ_[p])) (σ : Multiplicative (Fin n → ℤ_[p]) →* G), ∀ g, σ (φ g) = g := by
    obtain ⟨n, e, -⟩ := IsFiniteZpModule.exists_equiv (p := p) G
    exact ⟨n, .comp (.snd _ _) e.toMonoidHom, .comp e.symm.toMonoidHom (.inr _ _),
      fun g => e.symm_apply_eq.2 (Prod.ext (Subtype.ext (IsOfFinOrder.eq_one' (e g).1.2).symm) rfl)⟩
  choose l e using fun i => m.max (.comp ⟨.mk' (fun g => .ofAdd ((φ g).toAdd i)) (by simp), IsFiniteZpModule.continuous (p := p) _⟩ y)
    fun q h => by rw [ContinuousMonoidHom.coe_comp, comp_apply, k q h, map_one]
  exact ⟨⟨σ.comp (.mk' (fun g => .ofAdd fun i => (l i g).toAdd) fun a b => funext fun i => map_mul (l i) a b), IsFiniteZpModule.continuous (p := p) _⟩,
    fun g => (congrArg σ (funext fun i => DFunLike.congr_fun (e i) g)).trans (b (y g))⟩

end ArtinSoluble.L.Purity₂.Tr
