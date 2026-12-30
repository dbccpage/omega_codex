import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.CriticalVector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.TriangularPart
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.VectorMap
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable (F : Model 𝔈 K) {N : ℕ} (𝒱 : Weight N) (s : Bool)

structure IsKappa (κ : (GL (Fin N) K → ℂ_[p]) → AlexanderSpanierDeRhamCochain p (Hol (MatrixDisc F N))) (c : ℂ_[p]) : Prop where
  closed : ∀ Φ, IsCc Φ → deRhamComplex.Closed (InvertibleLocus F N) (dimY F N) (κ Φ)
  vec : ∀ Φ, IsCc Φ → ∀ χ, AllPos 𝒱.low χ → F.tM s 𝒱 χ Φ =
    ((weightFactorial F 𝒱 s χ : ℂ_[p]) * ∏ σ, 𝔈.per s (side σ) ^ (-(N * (integerWeights χ σ + high 𝒱)))) • vec F 𝒱 (integerWeights χ) (κ fun g => Φ g / sm χ g.det)
  tri : ∀ Φ, IsCc Φ → ∀ Ψ : Fin N → Kˣ → ℂ_[p], (∀ k, IsCc (Ψ k)) →
    (∀ b : GL (Fin N) K, b.1.BlockTriangular id → Φ b = Set.indicator {b : GL (Fin N) K | ∀ i j, i < j → ‖b i j‖ ≤ 1} (fun b => ∏ k, ext0 (Ψ k) (b k k)) b) →
    ∀ᶠ r in 𝓝[>] 0, deRhamComplex.Exact (InvertibleLocus F N ∩ Tri F N) (dimY F N)
      (κ Φ - c • (AlexanderSpanierDeRhamCochain.prod (fun k => AlexanderSpanierDeRhamCochain.map (entry F k k) (AlexanderSpanierDeRhamCochain.circ F s (Ψ k) r)) * AlexanderSpanierDeRhamCochain.upperEntriesTopClass F N))

theorem exists_kappa : ∃ c₀ : ℂ_[p], ∀ s, ∃ κ, ∃ c ≠ 0, IsKappa F 𝒱 s κ (c * c₀) := by
  obtain ⟨δ, κ, hκ, hv⟩ := DeterminantResidueClass.exists_vec F 𝒱
  obtain ⟨c₀, tri⟩ := DeterminantResidueClass.exists_tri F hκ
  refine ⟨c₀, fun s => ?_⟩
  obtain ⟨c, c0, tri⟩ := tri s
  choose! g hg fine using fun (Φ : GL (Fin N) K → ℂ_[p]) (h : IsCc Φ) => DeterminantResidueClass.exists_fine F s h
  choose! t fine' tri' using fun Φ h => ((fine Φ h).and (tri Φ h _ (hg Φ h))).exists
  have p0 := 𝔈.per_ne_zero s
  let a := ∏ σ : Emb p K, 𝔈.per s (side σ) ^ (N * (Finset.univ.sup 𝒱.hw : ℕ) - (∑ i, 𝒱.hw i : ℕ) : ℤ)
  refine ⟨fun Φ => a • (AlexanderSpanierDeRhamCochain.step (g Φ) * AlexanderSpanierDeRhamCochain.map (DeterminantResidueClass.chart N F s (t Φ)) κ), a * c,
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => zpow_ne_zero _ (p0 _)) c0, fun Φ h => ((fine' Φ h).closed hκ).smul a, fun Φ h χ hχ => ?_,
    fun Φ h Ψ hΨ e => (tri' Φ h Ψ hΨ e).mono fun r l => by rw [mul_assoc a, mul_smul a, ← smul_sub]; exact l.smul a⟩
  replace h := LocalModelProperties.isCc_div h hχ.1
  obtain ⟨k, hk⟩ : ∃ k : Emb p K → ℕ, integerWeights χ = fun σ => k σ + 1 - 𝒱.low :=
    ⟨fun σ => (𝒱.low + integerWeights χ σ - 1).toNat, funext fun σ => by have := hχ.2 σ; beta_reduce; omega⟩
  have N0 := 𝒱.isLeast.1.choose.pos
  rw [vec_smul 𝒱 _ (fun σ => by have := hχ.2 σ; unfold high Weight.shift; omega) ((fine' _ h).closed hκ)]
  funext u v
  simp only [Pi.smul_apply, weightFactorial, Model.tM, hk, Nat.cast_prod]
  rw [smul_smul, mul_rotate, mul_smul, hv s _ _ _ h (fine' _ h), smul_smul, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun σ _ => ?_, one_smul]
  · exact congrArg _ (funext fun σ => by unfold Weight.shift; omega)
  rw [← zpow_natCast, ← zpow_add₀ (p0 _), ← zpow_add₀ (p0 _), ← zpow_zero (𝔈.per s (side σ))]
  refine congrArg _ ?_
  unfold high Weight.shift; push_cast; ring
end ArtinSoluble.L.BerkovichSpaces
