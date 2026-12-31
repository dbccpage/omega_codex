import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.PairingStokes
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.Main
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.PairingStokes
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem extDeriv_zero' {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} (x : E) :
    extDeriv (fun _ : E => (0 : E [⋀^Fin n]→L[ℝ] F)) x = 0 := by
  rw [extDeriv, fderiv_const_apply, ContinuousAlternatingMap.alternatizeUncurryFin, map_zero]

theorem closed_zero (X : Setup K N) (d : Bool) {n : ℕ} : X.Closed d (0 : X.ValuedDifferentialForm n) where
  smooth := fun _ => contDiffOn_const
  eqv := by intros; simp
  lev := by intros; simp
  scale := by intros; simp
  basic := by intros; simp
  closed := by intros; exact extDeriv_zero' _
  cpt := ⟨∅, ∅, isCompact_empty, Set.empty_subset _, fun _ _ _ h => absurd rfl h⟩

theorem eqv_zero (X : Setup K N) (d : Bool) {n : ℕ} : X.Eqv d (0 : X.ValuedDifferentialForm n) :=
  ArtinGaloisProofs.z6quo.eqv_of (closed_zero X d)

theorem eqv_sub (X : Setup K N) {d : Bool} {n : ℕ} {β₁ β₂ : X.ValuedDifferentialForm n} (h₁ : X.Closed0 d β₁)
    (h₂ : X.Closed0 d β₂) : X.Eqv d (β₁ - β₂) where
  smooth := fun a => (h₁.smooth a).sub (h₂.smooth a)
  eqv := by
    intro g x hx a v
    simp [h₁.eqv g x hx a v, h₂.eqv g x hx a v, Matrix.mulVec_sub]
  lev := by
    intro u hu x hx a
    simp [h₁.lev u hu x hx a, h₂.lev u hu x hx a]
  scale := by
    intro r hr x hx a v
    simp [h₁.scale r hr x hx a v, h₂.scale r hr x hx a v]
  basic := by
    intro x hx a v i hi
    simp [h₁.basic x hx a v i hi, h₂.basic x hx a v i hi]

theorem exact_sub (X : Setup K N) {β₁ β₂ : X.ValuedDifferentialForm X.q} (h : ArtinGalois.StraightSimplexDeRham.AreCohomologousForms X false β₁ β₂) :
    X.Exact false (β₁ - β₂) := by
  rcases h with h | ⟨m, hm, γ, hγ, hd⟩
  · refine ⟨fun _ x hx a => by simp [h a x hx], fun m' _ => ⟨0, eqv_zero X false, fun x hx a v => ?_⟩⟩
    simp [h a x hx, extDeriv_zero']
  · refine ⟨fun h0 => by omega, fun m' hm' => ?_⟩
    obtain rfl : m' = m := by omega
    exact ⟨γ, ⟨hγ.smooth, hγ.eqv, hγ.lev, hγ.scale, hγ.basic⟩, fun x hx a v => by simpa using hd a x hx v⟩

theorem top_sub (X : Setup K N) (x : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β₁ β₂ : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) : X.top x α (β₁ - β₂) = X.top x α β₁ - X.top x α β₂ := by
  simp only [Setup.top, ContinuousAlternatingMap.sub_apply, dotProduct_sub, mul_sub, Finset.sum_sub_distrib]

theorem pairingStokes_of_divergence (hD : ArtinGalois.QuotientStokesForms.QuotientStokesVanishing) : ArtinGalois.CyclePoincareDualitySplit.PairStokes := by
  unfold ArtinGalois.CyclePoincareDualitySplit.PairStokes
  intro K _ _ N X _ D hFD η' β₁ β₂ hη' h₁ h₂ hc
  have hQ := ArtinGalois.Z.quo_holds (↥K) N X D η' 0 hFD hη' (closed_zero X false)
  have hS := ArtinGalois.QuotientStokesForms.quotientStokesOfDivergence_holds hD ArtinGalois.Z.quo_holds ArtinGalois.Z.quoL_holds (↥K) N X D η' 0 hFD hη' (closed_zero X false)
  have i₁ := (hQ.2 β₁ ⟨h₁.smooth, h₁.eqv, h₁.lev, h₁.scale, h₁.basic⟩).1
  have i₂ := (hQ.2 β₂ ⟨h₂.smooth, h₂.eqv, h₂.lev, h₂.scale, h₂.basic⟩).1
  have h0 := hS.1 (β₁ - β₂) (eqv_sub X h₁ h₂) (exact_sub X hc)
  have ht : ∀ z : X.Z, X.top z.1 (η' z.1 z.2.out) ((β₁ - β₂) z.1 z.2.out) =
      X.top z.1 (η' z.1 z.2.out) (β₁ z.1 z.2.out) - X.top z.1 (η' z.1 z.2.out) (β₂ z.1 z.2.out) :=
    fun z => top_sub X _ _ _ _
  unfold Setup.pair at h0 ⊢
  simp only [ht] at h0
  rw [← sub_eq_zero, ← integral_sub i₁ i₂]
  exact h0

end ArtinGaloisProofs.PairingStokes

theorem ArtinGalois.PairStokesFromDivergence.pairStokesJ_holds : ArtinGalois.PairStokesFromDivergence.PairStokesJ := by
  unfold ArtinGalois.PairStokesFromDivergence.PairStokesJ
  exact ArtinGaloisProofs.PairingStokes.pairingStokes_of_divergence
