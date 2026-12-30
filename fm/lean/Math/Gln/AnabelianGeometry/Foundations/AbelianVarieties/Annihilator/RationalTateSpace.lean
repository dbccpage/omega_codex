import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.HomSums
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.LargeNormVectors
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.MatrixLemmas

noncomputable section

open Classical

namespace PadicSections.G.RationalTateSpace

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians PadicSections.G.ClassMapAdditivity Matrix

def RationalTateSpace₂ {l : ℕ} [Fact l.Prime] {n G : Type} [AddCommGroup G] (ι₀ : (n → ℚ_[l]) →+ G) (S : AddSubgroup G) :
    Submodule ℚ_[l] (n → ℚ_[l]) where
  carrier := {v | ∀ c : ℚ_[l], ι₀ (c • v) ∈ S}
  zero_mem' := fun c => by rw [smul_zero, map_zero]; exact S.zero_mem
  add_mem' := fun ha hb c => by rw [smul_add, map_add]; exact S.add_mem (ha c) (hb c)
  smul_mem' := fun d v hv c => by rw [smul_smul]; exact hv (c * d)

def InvariantPieceExists : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ S : AddSubgroup (ThetaQuotientGroup T), IsZeroSetOfSections k T (S : Set (ThetaQuotientGroup T)) →
    ∃ F₁ ≤ k0 K k Ω, F₁.FG ∧ ∀ σ : Ω ≃ₐ[K] Ω, Fix F₁ σ → ∀ x ∈ S, act T σ x ∈ S

def RationalTateSpaceAuxiliary : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (Ψ : Matrix n n ℤ_[l]), l ≠ p → IsCompatibleRootsOfUnity₄ l ζ → IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ →
  ∀ S : AddSubgroup (ThetaQuotientGroup T), IsZeroSetOfSections k T (S : Set (ThetaQuotientGroup T)) → S ≠ ⊤ → RationalTateSpace₂ ι₀ S ≠ ⊤

def TorsionInTateSpace : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (n G : Type) [Fintype n] [AddCommGroup G] (ι₀ : (n → ℚ_[l]) →+ G)
    (S : AddSubgroup G), (∀ x, ι₀ x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) →
    ∃ c₀ : ℕ, ∀ v, ι₀ v ∈ S → ∃ w ∈ RationalTateSpace₂ ι₀ S, ∀ i, ‖(l : ℚ_[l]) ^ c₀ * v i - w i‖ ≤ 1

def IntegralMatrixCombination : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (Ψ : Matrix n n ℤ_[l]), l ≠ p → IsCompatibleRootsOfUnity₄ l ζ → IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ →
  ∀ (r : ℕ) (E : Fin r → IntermediateField k Ω) (z : Fin r → T.M), PointsGenerateAfterReduction k T E z →
  ∀ β : Matrix n n ℚ_[l], β ∈ Submodule.span ℚ_[l] (MatricesOfMapsWithAdjoint k ι₀ ι₀) → (∀ i j, ‖β i j‖ ≤ 1) →
    ∃ (q : ℕ) (a : Fin q → ThetaQuotientGroup T →+ ThetaQuotientGroup T) (cc : Fin q → ℤ_[l]) (A : Fin q → Matrix n n ℚ_[l]) (N : ℕ),
      (∀ i, a i ∈ Hom k T T ∧ Mx ι₀ ι₀ (a i) (A i)) ∧ LinearIndependent ℤ a ∧
      (l : ℚ_[l]) ^ N • β = ∑ i, (cc i : ℚ_[l]) • A i

theorem anG_skel (hA : InvariantPieceExists) (hB : RationalTateSpaceAuxiliary) (hC : TorsionInTateSpace) (hE : IntegralMatrixCombination) (hId0 : EndomorphismIdempotentProperty) (hHn : AdjointClosedUnderOperations) :
    PadicSections.G.AnnihilatorStatement.AnG := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hK l _ ζ n _ ι₀ Ψ hl hZt hTl r E z hGc S hSc hS
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  obtain ⟨F₁, hF₁k, hF₁fg, hstab⟩ := hA p K k Ω hp hU h T hT S hSc
  set W := RationalTateSpace₂ ι₀ S with hWdef
  have hWst : ∀ (σ : Ω ≃ₐ[K] Ω) (g : Matrix n n ℚ_[l]), Fix F₁ σ → GlS ι₀ σ g →
      W.map (Matrix.toLin' g) ≤ W := by
    rintro σ g hσ hg _ ⟨v, hv, rfl⟩ c
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_smul]
    have e := hg (c • v) (Quotient.out (ι₀ (c • v))) (Quotient.out_eq _).symm
    rw [e]
    exact hstab σ hσ _ (hv c)
  obtain ⟨e, layerCount_sp, he2, heR⟩ := hId0 p K k Ω hp hU h T hT hK l ζ n ι₀ Ψ hl hZt hTl r E z hGc F₁ hF₁k hF₁fg W hWst
  have hWne := hB p K k Ω hp hU h T hT l ζ n ι₀ Ψ hl hZt hTl S hSc hS
  obtain ⟨c₀, hc₀⟩ := hC l n (ThetaQuotientGroup T) ι₀ S hTl.1
  have hew : ∀ w ∈ W, e *ᵥ w = w := by
    intro w hw
    rw [← heR] at hw
    obtain ⟨u, rfl⟩ := hw
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, he2]
  have h1e : (1 - e) ≠ 0 := by
    intro h0
    apply hWne
    rw [← hWdef, ← heR, show e = 1 from (sub_eq_zero.mp h0).symm, Matrix.toLin'_one]
    exact LinearMap.range_id
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ i j, ‖(l : ℚ_[l]) ^ N₁ * (1 - e) i j‖ ≤ 1 := by
    have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
    obtain ⟨s₁, hs₁⟩ := pow_unbounded_of_one_lt (∑ i, ∑ j, ‖(1 - e) i j‖) hl1
    refine ⟨s₁, fun i j => PadicSections.G.PrimePowerNormBound.big l _ s₁ ?_⟩
    have h1 : ‖(1 - e) i j‖ ≤ ∑ j, ‖(1 - e) i j‖ :=
      Finset.single_le_sum (f := fun j => ‖(1 - e) i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j, ‖(1 - e) i j‖ ≤ ∑ i, ∑ j, ‖(1 - e) i j‖ :=
      Finset.single_le_sum (f := fun i => ∑ j, ‖(1 - e) i j‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
    linarith
  set β : Matrix n n ℚ_[l] := ((l : ℚ_[l]) ^ (N₁ + c₀)) • (1 - e) with hβ
  have hβint : ∀ i j, ‖β i j‖ ≤ 1 := by
    intro i j
    rw [hβ, Matrix.smul_apply, smul_eq_mul, pow_add, mul_comm ((l : ℚ_[l]) ^ N₁), mul_assoc, norm_mul]
    exact mul_le_one₀ (PadicSections.G.PrimePowerNormBound.padicNorm_prime_pow_le_one l c₀) (norm_nonneg _) (hN₁ i j)
  have hβne : β ≠ 0 := by
    rw [hβ]
    intro h0
    rcases smul_eq_zero.mp h0 with h | h
    · exact pow_ne_zero _ hl0 h
    · exact h1e h
  have hint : ∀ (M : Matrix n n ℚ_[l]) (u : n → ℚ_[l]), (∀ i j, ‖M i j‖ ≤ 1) → (∀ j, ‖u j‖ ≤ 1) →
      ∀ i, ‖(M *ᵥ u) i‖ ≤ 1 := by
    intro M u hM hu i
    have : (M *ᵥ u) i ∈ PadicInt.subring l := by
      simp only [Matrix.mulVec, dotProduct]
      exact Subring.sum_mem _ (fun j _ => Subring.mul_mem _ (hM i j) (hu j))
    exact this
  have hβkill : ∀ v, ι₀ v ∈ S → ∀ i, ‖(β *ᵥ v) i‖ ≤ 1 := by
    intro v hv
    obtain ⟨w, hw, hwv⟩ := hc₀ v hv
    set u' : n → ℚ_[l] := (l : ℚ_[l]) ^ c₀ • v - w with hu'def
    have hu' : ∀ i, ‖u' i‖ ≤ 1 := fun i => by
      simpa [hu'def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hwv i
    have hw0 : (1 - e) *ᵥ w = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hew w hw, sub_self]
    have hv' : (l : ℚ_[l]) ^ c₀ • v = u' + w := by rw [hu'def, sub_add_cancel]
    have key : β *ᵥ v = ((l : ℚ_[l]) ^ N₁ • (1 - e)) *ᵥ u' := by
      rw [hβ, pow_add, ← smul_smul, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        ← Matrix.mulVec_smul, hv', Matrix.mulVec_add, hw0, add_zero]
    rw [key]
    refine hint _ u' (fun i j => ?_) hu'
    rw [Matrix.smul_apply, smul_eq_mul]
    exact hN₁ i j
  have h1 : (1 : Matrix n n ℚ_[l]) ∈ MatricesOfMapsWithAdjoint k ι₀ ι₀ :=
    ⟨AddMonoidHom.id _, ⟨AddMonoidHom.id _, (hHn p K k Ω hp hU h h h T T T hT hT hT).2.2.2.2.1⟩,
      fun x => by simp⟩
  have hβsp : β ∈ Submodule.span ℚ_[l] (MatricesOfMapsWithAdjoint k ι₀ ι₀) :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span h1) layerCount_sp)
  obtain ⟨q, a, cc, A, N, haA, hli, hlN⟩ := hE p K k Ω hp hU h T hT l ζ n ι₀ Ψ hl hZt hTl r E z hGc β hβsp hβint
  refine ⟨q, a, cc, fun i => (haA i).1, hli, ?_, ?_⟩
  · intro h0
    apply hβne
    have : (l : ℚ_[l]) ^ N • β = 0 := by rw [hlN, h0]; simp
    rcases smul_eq_zero.mp this with h | h
    · exact absurd h (pow_ne_zero _ hl0)
    · exact h
  · intro v hv
    have e1 : ∑ i, a i (ι₀ ((cc i : ℚ_[l]) • v)) = ι₀ (((l : ℚ_[l]) ^ N • β) *ᵥ v) := by
      rw [hlN, PadicSections.G.TorsionMatrixExistence.mulVec_sum, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [(haA i).2, Matrix.mulVec_smul]
    rw [e1]
    apply (hTl.1 _).2
    intro i
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_one₀ (PadicSections.G.PrimePowerNormBound.padicNorm_prime_pow_le_one l N) (norm_nonneg _) (hβkill v hv i)

end PadicSections.G.RationalTateSpace
