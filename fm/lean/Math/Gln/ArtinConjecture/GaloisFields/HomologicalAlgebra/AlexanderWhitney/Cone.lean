import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.WedgeAndStokes
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.ClosedForms
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.CycleGeometry
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open ArtinGalois.Z ArtinGalois.CupProductOnCone
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.ConeAlexanderWhitney
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def dotProductPairing : (X.δ → ℂ) →L[ℝ] (X.δ → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((X.δ → ℂ) →ₗ[ℝ] ℂ) ≃ₗ[ℝ] ((X.δ → ℂ) →L[ℝ] ℂ)).toLinearMap.comp
      (LinearMap.mk₂ ℝ (fun v w : X.δ → ℂ => v ⬝ᵥ w) (fun a b c => add_dotProduct a b c)
        (fun r a c => smul_dotProduct r a c) (fun a b c => dotProduct_add a b c) (fun r a c => dotProduct_smul r a c)))

theorem dotProductPairing_apply (v w : X.δ → ℂ) : dotProductPairing X v w = v ⬝ᵥ w := rfl

theorem good {dual : Bool} {n : ℕ} {η : X.ValuedDifferentialForm n} (h : X.Closed0 dual η) (a : FiniteAdelicGeneralLinear₂ K N) :
    ArtinGalois.StokesWedgeAlexanderWhitney.Good X.cone (fun x => η x a) := ⟨h.smooth a, h.closed a⟩

theorem cast_rec {m n : ℕ} (e : n = m) (j : Fin m) : (e ▸ j : Fin n) = Fin.cast e.symm j := by
  subst e; rfl

theorem succAbove_cast {m n : ℕ} (h : m = n) (k : Fin (m + 1)) (i : Fin m) :
    ((Fin.cast (congrArg (· + 1) h) k).succAbove (Fin.cast h i)).val = (k.succAbove i).val := by
  subst h; rfl

theorem simplexIntegral_eq_wedgeSimplexIntegral (hm : X.q + X.q' + 1 = Fintype.card X.ι) (β : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N)
    (σ : Fin (Fintype.card X.ι) → X.Z) :
    sint X hm β η a σ = ArtinGalois.StokesWedgeAlexanderWhitney.wedgeSimplexIntegral (dotProductPairing X) (fun x => β x a) (fun x => η x a) (reindexedSimplexVertices X hm σ) := by
  unfold sint ArtinGalois.StokesWedgeAlexanderWhitney.wedgeSimplexIntegral
  congr 1
  funext t
  simp only [wedgeProductValue, ArtinGalois.StokesWedgeAlexanderWhitney.gw, dotProductPairing_apply, Complex.real_smul]
  push_cast
  rfl

theorem capTerm_eq (hm : X.q + X.q' + 1 = Fintype.card X.ι) (β : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N)
    (σ : Fin (Fintype.card X.ι) → X.Z) (hs : ∀ i, (σ i).1 ∈ X.cone) (hβ : X.Closed0 true β) :
    capTerm X hm β η a σ = ArtinGalois.StokesWedgeAlexanderWhitney.genericCapTerm (dotProductPairing X) (fun x => β x a) (fun x => η x a) (reindexedSimplexVertices X hm σ) := by
  unfold capTerm ArtinGalois.StokesWedgeAlexanderWhitney.genericCapTerm
  set back : Fin (X.q' + 1) → X.H := fun b => (σ ⟨X.q + b.val, by have := b.isLt; omega⟩).1 with hb
  set c : X.δ → ℂ := X.straightSimplexDeRhamMap η a (fun i : Fin (X.q + 1) => (σ ⟨i.val, by have := i.isLt; omega⟩).1) with hc
  show (∫ t in Setup.simp X.q', β (X.pt back t) a (fun i => back i.succ - back 0) ⬝ᵥ c) =
    dotProductPairing X (∫ t in Setup.simp X.q', β (X.pt back t) a (fun i => back i.succ - back 0)) c
  have hint : IntegrableOn (fun t => β (X.pt back t) a (fun i => back i.succ - back 0)) (Setup.simp X.q') :=
    ((ArtinGaloisProofs.DeRhamCocycleStokes.coef_smooth X (hβ.smooth a) _).continuousOn.comp (ArtinGaloisProofs.DeRhamCocycleStokes.pt_cont X back).continuousOn
      (fun t ht => ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X (fun i => hs _) ht)).integrableOn_compact (ArtinGaloisProofs.DeRhamCocycleStokes.simp_compact _)
  exact ((dotProductPairing X).flip c).integral_comp_comm hint

theorem main (hA : ArtinGalois.StokesWedgeAlexanderWhitney.AlexanderWhitneyConvex) (X₀ : Setup K N) : ∃ ε : ℤˣ,
    ∀ (X : Setup K N) (hm : X.q + X.q' + 1 = Fintype.card X.ι), Fix X X₀ →
    ∀ (η : X.ValuedDifferentialForm X.q), X.Closed0 false η → ∀ β : X.ValuedDifferentialForm X.q', X.Closed0 true β →
    ∃ T : FiniteAdelicGeneralLinear₂ K N → (Fin (Fintype.card X.ι - 1) → X.H) → ℂ,
      (∀ (g : GL (Fin N) K) a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
        T (iK K N g * a * u) (fun i => X.act g (y i)) = T a y) ∧
      (∀ a y, (∀ i, y i ∈ X.cone) → (∀ x ∈ convexHull ℝ (Set.range y), η x a = 0) → T a y = 0) ∧
      (Fintype.card X.ι - 1 = 0 → ∀ a a' y, T a y = T a' y) ∧
      ∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (a : FiniteAdelicGeneralLinear₂ K N) (σ : Fin (Fintype.card X.ι) → X.Z),
        (∀ i, (σ i).1 ∈ X.cone) →
        sint X hm β η a σ = ((ε : ℤ) : ℂ) * capTerm X hm β η a σ +
          ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1 : ℂ) ^ k.val * T a (fun i => (σ (e ▸ k.succAbove i)).1) := by
  obtain ⟨ε, hε⟩ := hA X₀.q X₀.q'
  refine ⟨ε, fun X hm hF η hη β hβ => ?_⟩
  rw [← hF.2.1, ← hF.2.2.1] at hε
  obtain ⟨T, hloc, hnat, hzero, hid⟩ := hε X.H (X.δ → ℂ) (X.δ → ℂ) ℂ (dotProductPairing X) X.cone (ArtinGaloisProofs.StabilizerFiniteness.cone_open X)
    (ArtinGaloisProofs.CapProductCycle.cone_convex X)
  have h0 : X.q' + X.q = Fintype.card X.ι - 1 := by omega
  refine ⟨fun a y => T (fun x => β x a) (fun x => η x a) (fun i => y (Fin.cast h0 i)), ?_, ?_, ?_, ?_⟩
  · intro g a u hu y hy
    let A : X.H →L[ℝ] X.H := LinearMap.toContinuousLinearMap (ArtinGaloisProofs.CapProductCycle.hermitianActionLinear X g)
    let M : Bool → (X.δ → ℂ) →L[ℝ] (X.δ → ℂ) := fun d =>
      LinearMap.toContinuousLinearMap ((Matrix.mulVecLin (X.ρ d g)).restrictScalars ℝ)
    refine hnat (fun x => β x a) (fun x => β x (iK K N g * a * u)) (fun x => η x a)
      (fun x => η x (iK K N g * a * u)) A (M true) (M false) (good X hβ a) (good X hβ _) (good X hη a) (good X hη _)
      (fun x hx => ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hx) ?_ ?_ ?_ _ (fun i => hy _)
    · intro x hx v
      show β (X.act g x) (iK K N g * a * u) (fun i => X.act g (v i)) = X.ρ true g *ᵥ β x a v
      rw [hβ.lev u hu _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hx), hβ.eqv g x hx]
    · intro x hx v
      show η (X.act g x) (iK K N g * a * u) (fun i => X.act g (v i)) = X.ρ false g *ᵥ η x a v
      rw [hη.lev u hu _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hx), hη.eqv g x hx]
    · intro v w
      exact ArtinGaloisProofs.CapProductCycle.dot_rho X g v w
  · intro a y hy h
    refine hloc _ _ _ (good X hβ a) (good X hη a) (fun i => hy _) fun x hx => h x (convexHull_mono ?_ hx)
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · intro h a a' y
    exact (hzero (by omega) _ _ _).trans (hzero (by omega) _ _ _).symm
  · intro e a σ hs
    rw [simplexIntegral_eq_wedgeSimplexIntegral, capTerm_eq X hm β η a σ hs hβ, hid _ _ (good X hβ a) (good X hη a) (reindexedSimplexVertices X hm σ) (fun i => hs _)]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp [Complex.real_smul]
    · refine Fintype.sum_equiv (finCongr (congrArg (· + 1) h0)) _ _ fun k => ?_
      simp only [Complex.real_smul, finCongr_apply, Fin.val_cast]
      push_cast
      congr 2
      funext i
      simp only [Function.comp_apply, reindexedSimplexVertices]
      congr 2
      rw [cast_rec e]
      exact Fin.ext (succAbove_cast h0 k i).symm

end ArtinGaloisProofs.ConeAlexanderWhitney

namespace ArtinGalois.StokesWedgeAlexanderWhitney
theorem pointwiseHomotopyOfConvex_holds : ArtinGalois.StokesWedgeAlexanderWhitney.PointwiseHomotopyOfConvex := by
  unfold ArtinGalois.StokesWedgeAlexanderWhitney.PointwiseHomotopyOfConvex ArtinGalois.PointwiseConeHomotopy.PointwiseHomotopyOperator
  intro hA K _ _ N X₀
  exact ArtinGaloisProofs.ConeAlexanderWhitney.main hA X₀
end ArtinGalois.StokesWedgeAlexanderWhitney
