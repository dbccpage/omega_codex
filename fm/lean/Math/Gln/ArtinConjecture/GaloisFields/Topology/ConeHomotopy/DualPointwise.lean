import Gln.ArtinConjecture.GaloisFields.Topology.ConeHomotopy.DualCapProduct
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open ArtinGalois.Z ArtinGalois.CupProductOnCone
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.PointwiseHomotopyCap
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem main (hA : ArtinGalois.StokesWedgeAlexanderWhitney.AlexanderWhitneyConvex) (hm : X.q + X.q' + 1 = Fintype.card X.ι) (hm' : X.q' + X.q + 1 = Fintype.card X.ι)
    (η' : X.ValuedDifferentialForm X.q') (hη : X.Closed0 true η') (β : X.ValuedDifferentialForm X.q) (hβ : X.Closed0 false β) :
    ∃ (ε : ℤˣ) (T : FiniteAdelicGeneralLinear₂ K N → (Fin (Fintype.card X.ι - 1) → X.H) → ℂ),
      (∀ (g : GL (Fin N) K) a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
        T (iK K N g * a * u) (fun i => X.act g (y i)) = T a y) ∧
      (∀ a y, (∀ i, y i ∈ X.cone) → (∀ x ∈ convexHull ℝ (Set.range y), η' x a = 0) → T a y = 0) ∧
      (Fintype.card X.ι - 1 = 0 → ∀ a a' y, T a y = T a' y) ∧
      ∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (a : FiniteAdelicGeneralLinear₂ K N) (σ : Fin (Fintype.card X.ι) → X.Z),
        (∀ i, (σ i).1 ∈ X.cone) →
        sint X hm η' β a σ = ((ε : ℤ) : ℂ) * ArtinGalois.PoincarePairingNondegeneracy.capTermDual X hm' η' β a σ +
          ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1 : ℂ) ^ k.val * T a (fun i => (σ (e ▸ k.succAbove i)).1) := by
  obtain ⟨ε, hε⟩ := hA X.q' X.q
  obtain ⟨T, hloc, hnat, hzero, hid⟩ := hε X.H (X.δ → ℂ) (X.δ → ℂ) ℂ (ArtinGaloisProofs.ConeAlexanderWhitney.dotProductPairing X) X.cone
    (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (ArtinGaloisProofs.CapProductCycle.cone_convex X)
  have h0 : X.q + X.q' = Fintype.card X.ι - 1 := by omega
  refine ⟨sg X.q' X.q * ε, fun a y => ((sg X.q' X.q : ℤ) : ℂ) *
    T (fun x => β x a) (fun x => η' x a) (fun i => y (Fin.cast h0 i)), ?_, ?_, ?_, ?_⟩
  · intro g a u hu y hy
    let A : X.H →L[ℝ] X.H := LinearMap.toContinuousLinearMap (ArtinGaloisProofs.CapProductCycle.hermitianActionLinear X g)
    let M : Bool → (X.δ → ℂ) →L[ℝ] (X.δ → ℂ) := fun d =>
      LinearMap.toContinuousLinearMap ((Matrix.mulVecLin (X.ρ d g)).restrictScalars ℝ)
    refine congrArg (_ * ·) (hnat (fun x => β x a) (fun x => β x (iK K N g * a * u)) (fun x => η' x a)
      (fun x => η' x (iK K N g * a * u)) A (M false) (M true) (ArtinGaloisProofs.ConeAlexanderWhitney.good X hβ a) (ArtinGaloisProofs.ConeAlexanderWhitney.good X hβ _)
      (ArtinGaloisProofs.ConeAlexanderWhitney.good X hη a) (ArtinGaloisProofs.ConeAlexanderWhitney.good X hη _)
      (fun x hx => ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hx) ?_ ?_ ?_ _ (fun i => hy _))
    · intro x hx v
      show β (X.act g x) (iK K N g * a * u) (fun i => X.act g (v i)) = X.ρ false g *ᵥ β x a v
      rw [hβ.lev u hu _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hx), hβ.eqv g x hx]
    · intro x hx v
      show η' (X.act g x) (iK K N g * a * u) (fun i => X.act g (v i)) = X.ρ true g *ᵥ η' x a v
      rw [hη.lev u hu _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hx), hη.eqv g x hx]
    · intro v w
      show (X.ρ false g *ᵥ v) ⬝ᵥ (X.ρ true g *ᵥ w) = v ⬝ᵥ w
      rw [dotProduct_comm, dotProduct_comm v]
      exact ArtinGaloisProofs.CapProductCycle.dot_rho X g w v
  · intro a y hy h
    beta_reduce
    rw [hloc _ _ _ (ArtinGaloisProofs.ConeAlexanderWhitney.good X hβ a) (ArtinGaloisProofs.ConeAlexanderWhitney.good X hη a) (fun i => hy _)
      fun x hx => h x (convexHull_mono ?_ hx), mul_zero]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · intro h a a' y
    beta_reduce
    rw [hzero (by omega) _ _ _, hzero (by omega) _ _ _]
  · intro e a σ hs
    rw [simplexIntegral_eq_wedgeSimplexIntegral_dual, capTermDual_eq X hm hm' η' β a σ hs hβ,
      hid _ _ (ArtinGaloisProofs.ConeAlexanderWhitney.good X hβ a) (ArtinGaloisProofs.ConeAlexanderWhitney.good X hη a) (yq X hm σ) (fun i => hs _), smul_add,
      Finset.smul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [Complex.real_smul, Units.val_mul, Int.cast_mul]
      push_cast
      ring
    · refine Fintype.sum_equiv (finCongr (congrArg (· + 1) h0)) _ _ fun k => ?_
      simp only [Complex.real_smul, finCongr_apply, Fin.val_cast]
      push_cast
      have harg : (yq X hm σ ∘ k.succAbove) =
          fun i => (σ (e ▸ (Fin.cast (congrArg (· + 1) h0) k).succAbove (Fin.cast h0 i))).1 := by
        funext i
        simp only [Function.comp_apply, yq]
        congr 2
        rw [ArtinGaloisProofs.ConeAlexanderWhitney.cast_rec e]
        exact Fin.ext (ArtinGaloisProofs.ConeAlexanderWhitney.succAbove_cast h0 k i).symm
      rw [harg]
      ring

end ArtinGaloisProofs.PointwiseHomotopyCap

theorem ArtinGalois.PoincarePairingNondegeneracy.pointwiseHomotopyOperatorDual_holds : ArtinGalois.PoincarePairingNondegeneracy.PointwiseHomotopyOperatorDual := by
  unfold ArtinGalois.PoincarePairingNondegeneracy.PointwiseHomotopyOperatorDual
  intro K _ _ N X hm hm' η' hη β hβ
  exact ArtinGaloisProofs.PointwiseHomotopyCap.main X (ArtinGalois.StokesWedgeAlexanderWhitney.alexanderWhitneyConvexOfStokes_holds ArtinGalois.StokesWedgeAlexanderWhitney.stokesStraightSimplex_holds ArtinGalois.StokesWedgeAlexanderWhitney.wedgeLeibnizRule_holds ArtinGalois.StokesWedgeAlexanderWhitney.radialHomotopy_holds)
    hm hm' η' hη β hβ
