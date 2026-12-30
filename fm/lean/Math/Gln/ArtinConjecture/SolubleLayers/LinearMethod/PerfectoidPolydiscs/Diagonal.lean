import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal.RadialPushforward
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ} {V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))}

structure FarguesFontaineRing.IsDiag (ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ) (ϑ : Kˣ →ₜ* ℂ_[p]ˣ) (c : Bool → ℂ_[p]ˣ) (b : (LegIndex F N → Emb p K) → AlexanderSpanierDeRhamCochain p (Hol (MatrixDisc F N))) : Prop where
  closed : ∀ σ, deRhamComplex.Closed (InvertibleLocus F N ∩ Tri F N) (dimY F N) (b σ)
  push : ∀ σ u o, ∀ᶠ t in 𝓝[>] 0, ∃ U V, IsEigenclassSheet U V ε ϑ (AlexanderSpanierDeRhamCochain.beta Λ ε ϑ σ u o t) ∧
    𝔅.IsPush U (Tri F N) ϑ (AlexanderSpanierDeRhamCochain.beta Λ ε ϑ σ u o t) (𝔅.std V (torusFn ε))
      (vol true (blockProd u)⁻¹ • AlexanderSpanierDeRhamCochain.map (twoSidedMulPullback F (diag (blockProd u)⁻¹) 1) (b σ))
  swap : ∀ σ k i i', i ≠ i' → deRhamComplex.Exact (InvertibleLocus F N ∩ Tri F N) (dimY F N) (b (σ ∘ Equiv.swap (k, i) (k, i')) + b σ)
  crit : ∀ s, ∀ᶠ r in 𝓝[>] 0, deRhamComplex.Exact (InvertibleLocus F N ∩ Tri F N) (dimY F N)
    (AlexanderSpanierDeRhamCochain.prod (fun k => AlexanderSpanierDeRhamCochain.map (entry F k k) (AlexanderSpanierDeRhamCochain.circ F s (unitFn (ε k * ϑ)) r)) * AlexanderSpanierDeRhamCochain.upperEntriesTopClass F N - (c s : ℂ_[p]) • b fun j => F.emb (s, j.2))

theorem FarguesFontaineRing.exists_diag [NeZero N] {ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ} (hε : ∀ k, IsLocallyConstant (ε k)) :
    ∃ c, ∀ ϑ : Kˣ →ₜ* ℂ_[p]ˣ, IsLocallyConstant ϑ → ∃ b, 𝔅.IsDiag ε ϑ c b := by
  obtain ⟨c, hc⟩ := DiagonalClasses.exists_crit Λ N
  refine ⟨fun _ => c, fun ϑ hϑ => ?_⟩
  have hχ := fun k => DiagonalClasses.smooth_mul (hε k) hϑ
  choose B h using fun σ => DiagonalClasses.exists_isEmbeddingClass 𝔅 σ hχ
  exact ⟨fun σ => (B σ).out, fun σ => (B σ).is_out.1, fun σ => (h σ).push 𝔅 hε hϑ,
    fun σ k i i' ne => ((B _).is_out.add (B σ).is_out).exact_iff.2 ((h σ).swap ne (h _)),
    fun s => (hc _ s _ hχ (h _)).mono fun r a => (a.eq_iff ((B _).is_out.smul _)).2 rfl⟩
end ArtinSoluble.L.BerkovichSpaces
