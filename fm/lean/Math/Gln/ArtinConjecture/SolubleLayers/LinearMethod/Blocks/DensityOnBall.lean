import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HolomorphicPolynomials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.UniquenessSets
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.Main
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
open Chars
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {C G ι : Type} [Fintype ι]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]

structure Disc (η : ι → Kˣ →ₜ* Cˣ) (φ : Kˣ →ₜ* G) (ϖ : C) : Prop where
  ne : ϖ ≠ 0
  lt : ‖ϖ‖ < 1
  full : Full fun _ : Unit => φ
  inj : Function.Injective η
  wt_eq : ∀ i j (σ : Emb p K), wt (η i) σ = wt (η j) σ
  gen : ∀ i, IsGen (monomials G C) (ball C .univ ‖ϖ‖) (twist (η i) φ)
  alg : ∀ i, ∃ χ ∈ ball C .univ ‖ϖ‖, ∃ m, ∀ u : Kˣ, ‖(u : K)‖ = 1 → twist (η i) φ χ u = algebraMap _ C (mono m u)

theorem Disc.density (hp : p ≠ 2) (F : Frame K) {η : ι → Kˣ →ₜ* Cˣ} {φ : Kˣ →ₜ* G} {ϖ : C} (D : Disc η φ ϖ) {P}
    (hP : IsPoly (monomials G C) (ball C .univ ‖ϖ‖) (fun a : ι × Emb p K => twist (η a.1) φ) P)
    {χ₀ : Chars G C} (h₀ : χ₀ ∈ ball C .univ ‖ϖ‖) (w : ∀ i (σ : Emb p K), ∃ k : ℤ, wt (twist (η i) φ χ₀) σ = k) {ε : ℝ} (hε : 0 < ε) (N : ℕ)
    (h : ∀ χ ∈ ball C .univ ‖ϖ‖, χ / χ₀ ∈ ball C .univ ε → (∀ i (σ : Emb p K), ∃ k > N, wt (twist (η i) φ χ) σ = k) →
      ∀ c : ι × Emb p K → C, P χ (fun a => c a • F.exp _ a.2) = 0) : ∀ χ ∈ ball C .univ ‖ϖ‖, ∀ v, P χ v = 0 := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  obtain ⟨v, hv, int⟩ : ∃ v : Emb p K → C, (∀ i σ, wt (η i) σ = v σ) ∧ ∀ σ, ∃ k : ℤ, v σ + Dens.lw φ σ χ₀ = k := by
    obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty ι
    · exact ⟨fun σ => -Dens.lw φ σ χ₀, isEmptyElim, fun σ => ⟨0, by simp⟩⟩
    · exact ⟨wt (η j), fun i => D.wt_eq i j, by simpa only [Dens.wt_twist] using w j⟩
  exact Dens.main (R := ⟨‖ϖ‖, Chars.Tate.isRad D.ne D.lt⟩) hp F D.inj hv D.gen D.alg D.full hP h₀ int hε N
    fun χ m b po => h χ m b fun i σ => by rw [Dens.wt_twist, hv]; exact po σ

end ArtinSoluble.L.Blk
