import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.FiniteDimensionality
import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.FiniteFreeResolution
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ArithmeticFiniteness.FiniteTest
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ArithmeticFiniteness.CocycleDetection
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.CycleGeometry
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ListCochainFiniteType
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
open ArtinGalois.ArithmeticCohomologyFiniteness (Gam)
open ArtinSoluble.Z.K (cob)

theorem finTestV (hR : ArtinGalois.ArithmeticFiniteResolution.ArithRes) (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ)
    (X : Setup K N) (hS : X.Std) {δ : Type} [Fintype δ] [DecidableEq δ] (V : GL (Fin N) K →* Matrix δ δ ℂ) :
    ∃ T : Finset (List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N), ∀ θ, ArtinSoluble.L.Op.IsComplexCochain V X.U θ →
      cob θ = 0 → (∀ s, s.length ≠ X.q + 1 → θ s = 0) → (∀ p ∈ T, θ p.1 p.2 = 0) →
        ∃ β, ArtinSoluble.L.Op.IsComplexCochain V X.U β ∧ θ = cob β := by
  obtain ⟨A, hA⟩ := ArtinGaloisProofs.z4trunc.comp_fin X.U X.opn
  choose T hT using fun a => ArtinGaloisProofs.FiniteClassDetection.detect (V.comp (Gam X.U a).subtype) X.q (hR K N X hS a X.q)
  refine ⟨A.biUnion fun a => (T a).image fun t => (t.map (↑), a), fun θ h1 h2 h3 h4 => ?_⟩
  have loc : ∀ a, ∃ B : List (GL (Fin N) K) → δ → ℂ, a ∈ A → (B [] = 0 ∧
      (∀ γ : Gam X.U a, ∀ s, B (s.map ((γ : GL (Fin N) K) * ·)) ᵥ* V γ = B s) ∧
      ∀ s, θ s a = cob B s) := by
    intro a
    by_cases ha : a ∈ A
    · obtain ⟨β₀, h0, he, hc⟩ := hT a (fun t => θ (t.map (↑)) a)
        (by show θ ([].map _) a = 0; rw [List.map_nil, h1.nil]; rfl)
        (fun γ t => by
          show θ ((t.map (γ * ·)).map (↑)) a ᵥ* V γ = θ (t.map (↑)) a
          have : (t.map (γ * ·)).map ((↑) : Gam X.U a → GL (Fin N) K) = (t.map (↑)).map ((γ : GL (Fin N) K) * ·) := by
            simp [List.map_map, Function.comp_def]
          rw [this]; exact ArtinGaloisProofs.FiniteTestDetection.th_equiv V X.U h1 γ.2 _)
        (by
          funext t
          show cob (fun t => θ (t.map (↑)) a) t = 0
          have hm := ArtinSoluble.Z.K.cob_map (Subtype.val : Gam X.U a → GL (Fin N) K) (fun u => θ u a) t
          beta_reduce at hm
          rw [← hm, ← ArtinSoluble.Z.K.cob_apply, h2]; rfl)
        (fun t ht => by
          show θ (t.map (↑)) a = 0
          rw [h3 _ (by simpa using ht)]; rfl)
        (fun t ht => h4 (t.map (↑), a) (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image_of_mem _ ht⟩))
      obtain ⟨B, hB0, hBe, hBc⟩ := ArtinGaloisProofs.FiniteTestDetection.local_prim V X.U a θ h1 h2 β₀ h0 (fun γ t => he γ t) (fun t => congrFun hc t)
      exact ⟨B, fun _ => ⟨hB0, hBe, hBc⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose B hB using loc
  exact ArtinGaloisProofs.FiniteTestDetection.glob V X.U A hA θ h1 B hB

theorem finDimV (hR : ArtinGalois.ArithmeticFiniteResolution.ArithRes) (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ)
    (X : Setup K N) (hS : X.Std) {δ : Type} [Fintype δ] [DecidableEq δ] (V : GL (Fin N) K →* Matrix δ δ ℂ) :
    ∃ (m : ℕ) (b : Fin m → ArtinSoluble.L.Op.AdelicCochain K N ℂ δ), ∀ θ, ArtinSoluble.L.Op.IsComplexCochain V X.U θ →
      cob θ = 0 → (∀ s, s.length ≠ X.q + 1 → θ s = 0) →
        ∃ (c : Fin m → ℂ) (β : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ), ArtinSoluble.L.Op.IsComplexCochain V X.U β ∧ θ = ∑ i, c i • b i + cob β := by
  obtain ⟨T, hT⟩ := finTestV hR K N X hS V
  obtain ⟨m, b, hb, hc⟩ := ArtinGaloisProofs.FiniteTestDetection.lin_key (ArtinGaloisProofs.FiniteTestDetection.invariantCocyclesInDegree V X.U X.q) (ArtinGaloisProofs.FiniteTestDetection.evT T)
  refine ⟨m, b, fun θ h1 h2 h3 => ?_⟩
  obtain ⟨c, hmem, hev⟩ := hc θ ⟨h1, h2, h3⟩
  obtain ⟨h1', h2', h3'⟩ := hmem
  obtain ⟨β, hβ, hβe⟩ := hT _ h1' h2' h3' fun p hp => congrFun hev ⟨p, hp⟩
  refine ⟨c, β, hβ, ?_⟩
  rw [← hβe]; abel

end ArtinGaloisProofs.ListCochainFiniteType
