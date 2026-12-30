import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Schwartz
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.CompleteDiscreteValuationRing
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Defs
noncomputable section
open Filter Topology
open scoped Nat
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

theorem norm_emb (τ : Emb p K) (a : K) : ‖τ a‖ = ‖a‖ := LF.norm_emb τ a
theorem card_emb : Fintype.card (Emb p K) = Module.finrank ℚ_[p] K := LF.card_emb p K
theorem tendsto_pow_factorial {x : ℂ_[p]} (h : ‖x‖ = 1) : Tendsto (fun n : ℕ => x ^ n !) atTop (𝓝 1) := LF.tendsto_pow_factorial h

instance : IsRingOfIntegersOfClosed (CompletedUnramifiedIntegers p K) := LF.isInts_completeDVR
theorem inv_mem_Wf {x : ℂ_[p]} (h : x ∈ CompletedUnramifiedField p K) : x⁻¹ ∈ CompletedUnramifiedField p K := LF.inv_mem_Wf h
instance : IsDiscreteValuationRing (CompletedUnramifiedIntegers p K) := LF.isDiscreteValuationRing_Wi
instance {R : Subring ℂ_[p]} [IsRingOfIntegersOfClosed R] : IsAdicComplete (Ideal.span {(p : R)}) R := LF.isAdicComplete (LF.norm_p_lt p ℂ_[p])

instance : Nonempty (Unif p K) := LF.nonempty_unif p K
theorem exists_unif {π : K} (lt : ‖π‖ < 1) (max : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖) : ∃ U : Unif p K, U.π = π := LF.exists_unif lt max
theorem Unif.f_pos (U : Unif p K) : 0 < U.f := LF.f_pos U
theorem Unif.exists_zpow (U : Unif p K) {a : K} (h : a ≠ 0) : ∃ j : ℤ, ‖a‖ = ‖U.π‖ ^ j := LF.exists_zpow U.ne U.lt U.max h
theorem Unif.existsUnique_digit (U : Unif p K) {a : K} (h : ‖a‖ ≤ 1) : ∃! t : K, t ^ p ^ U.f = t ∧ ‖a - t‖ < 1 := LF.existsUnique_digit U h
theorem Unif.card_digits (U : Unif p K) : Nat.card {t : K // t ^ p ^ U.f = t} = p ^ U.f := LF.card_digits U
variable (p K) in
theorem exists_intBasis : ∃ b : Module.Basis (Emb p K) ℚ_[p] K, (∀ a : K, ‖a‖ ≤ 1 ↔ ∀ τ, ‖b.repr a τ‖ ≤ 1) ∧
    ‖(Matrix.of fun σ τ : Emb p K => σ (b τ)).det‖ = rootDisc p K := (LF.exists_basis p K).imp fun b h => ⟨h, LF.norm_det_conj b h⟩
theorem rootDisc_pos : 0 < rootDisc p K := LF.rootDisc_pos

variable {z : P.Roots p} {Ψ : K → ℂ_[p]} {k : Emb p K → ℤ}

theorem psi_add (a b : K) : psi z (a + b) = psi z a * psi z b := LF.psi_add z a b
theorem psi_eq_one {a : K} (h : ‖a‖ ≤ 1) : psi z a = 1 := LF.psi_eq_one z h
variable (z) in
theorem existsUnique_psi (ψ : AddChar K ℂ_[p]) (h : ∀ᶠ a in 𝓝 0, ψ a = 1) : ∃! y : K, ∀ a, ψ a = psi z (a * y) := LF.existsUnique_psi z ψ h
theorem isSchwartz_onUnits {χ : K →*₀ ℂ_[p]} (h : HasIntegerWeights χ k) : IsSchwartz (onUnits (smooth χ k)) := LF.isSchwartz_onUnits₂ fun _ => LF.smooth_eventually h
theorem IsSchwartz.exists_sum (h : IsSchwartz Ψ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ s : Finset K,
    (s : Set K).Pairwise (r < ‖· - ·‖) ∧ Ψ = ∑ b ∈ s, Ψ b • Set.indicator {a | ‖a - b‖ ≤ r} 1 := LF.exists_sum h
theorem haar_ball (U : Unif p K) (b : K) (j : ℤ) :
    haar p K (Set.indicator {a | ‖a - b‖ ≤ ‖U.π‖ ^ j} 1) = ((p : ℂ_[p]) ^ U.f) ^ (-j) := LF.haar_ball U b j
theorem IsSchwartz.haar_affine (h : IsSchwartz Ψ) (U : Unif p K) {c : K} {j : ℤ} (hc : ‖c‖ = ‖U.π‖ ^ j) (b : K) :
    haar p K (fun a => Ψ (c * a + b)) = ((p : ℂ_[p]) ^ U.f) ^ j * haar p K Ψ := LF.haar_affine U h hc b
theorem IsSchwartz.fourier (h : IsSchwartz Ψ) : IsSchwartz (fourier z Ψ) := LF.isSchwartz_fourier z h
theorem fourier_ball (U : Unif p K) (b : K) (j : ℤ) : fourier z (Set.indicator {a | ‖a - b‖ ≤ ‖U.π‖ ^ j} 1) =
    Set.indicator {y | ∀ a : K, ‖a‖ ≤ ‖U.π‖ ^ j → psi z (a * y) = 1} fun y => ((p : ℂ_[p]) ^ U.f) ^ (-j) * psi z (-(b * y)) := LF.fourier_ball U z b j
variable (z K) in
theorem exists_fourier_fourier : ∃ c : ℂ_[p], ‖c‖ = rootDisc p K ^ 2 ∧
    ∀ Ψ : K → ℂ_[p], IsSchwartz Ψ → ∀ a, fourier z (fourier z Ψ) a = c * Ψ (-a) := LF.exists_fourier_fourier K z
variable (z) in
theorem exists_invGamma_unr (U : Unif p K) : ∃ m : ℕ, rootDisc p K ^ 2 * (p ^ U.f) ^ m = 1 ∧
    ∀ η : K → ℂ_[p], (∀ a, ‖a‖ = 1 → η a = 1) → η U.π ≠ 0 → η U.π ≠ 1 →
      invGamma z U η = (1 - (p ^ U.f * η U.π)⁻¹) / (η U.π ^ m * (1 - η U.π)) := LF.exists_invGamma_unr U z

end ArtinSoluble.C.Rec
