import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Main

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

variable {K : Type} [Field K] (p l : ℕ)
variable [Fact p.Prime] [Fact l.Prime] [CharP K p]
variable (E : Polynomial ℤ) (a : ℕ)
variable {A : FrobeniusPsiRing} (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K))

def CrystalMatrixHypotheses {H : Subgroup (HE.GK K)} (F₁ : IntermediateField K (HE.Cl K)) (S₁ : Set (ValuationSubring F₁)) (d : A.Γ →+ A.Γ)
    (τ δ : H → RamifiedWittVector p E (kF (K := K) p)) (Φ Ψ N : A.M) : Prop :=
  Φ * Ψ = (A.Q : A.Γ) • (1 : A.M) ∧ (∃ u : A.Γˣ, Φ.det = (A.Q : A.Γ) * u) ∧ IsHorizontalFrobenius A d Φ N ∧ (∀ w, Gd F₁ S₁ w → ∃ P : A.Mˣ,
    HasEntriesInSubring₂ A (DigitsInValuationSubring p E ι w) (((P⁻¹ : A.Mˣ) : A.M).map A.φ * Ψ * (P : A.M)) ∧ HasEntriesInSubring₂ A (DigitsInValuationSubring p E ι w) (((P⁻¹ : A.Mˣ) : A.M) * ((P : A.M).map d + N * (P : A.M))) ∧
    HasTracesAndDeterminantsAt p E a ι F₁ (((P⁻¹ : A.Mˣ) : A.M) * Φ * (P : A.M).map A.φ) w τ δ) ∧
    {v : ValuationSubring F₁ | ∃ w, w.comap (algebraMap F₁ (HE.Cl K)) = v ∧ Gd F₁ S₁ w ∧ ¬ HasTracesAndDeterminantsAt p E a ι F₁ Φ w τ δ}.Finite

def OutM (F : IntermediateField K (HE.Cl K)) (S : Set (ValuationSubring F)) {s : ℕ} (tr dt : Fin s → F.fixingSubgroup → EllAdicAlgClosure l)
    (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (Fd : Subfield (EllAdicAlgClosure l)) (em : EllAdicAlgClosure l → RamifiedWittVector p E (kF (K := K) p)) : Prop :=
  Eis p E ∧ FiniteDimensional ℚ Fd ∧ 1 ≤ a ∧ IsEmbeddingOverResidueMap p l E a 𝒪 r₀ Fd em ∧
  (∀ i w (g : F.fixingSubgroup) (n : ℕ), Gd F S w → HE.Fr p g.1 w n → tr i g ∈ 𝒪 ∧ tr i g ∈ Fd ∧ dt i g ∈ Fd) ∧
  ∀ (F₁ : IntermediateField K (HE.Cl K)) (S₁ : Set (ValuationSubring F₁)) (y : HE.Cl K), FiniteDimensional K F₁ → F ≤ F₁ → S₁.Finite →
    IsPBasis₂ p F₁.toSubfield y → (∀ w, Gd F₁ S₁ w → Gd F S w ∧ IsIntegralPBasis p F₁.toSubfield y w) → ∃ a₀ : ℕ, 1 ≤ a₀ ∧ a ∣ a₀ ∧
    ∀ (a₁ : ℕ) (A : FrobeniusPsiRing) (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K)), a₀ ∣ a₁ → IsWittFrame p E (SubfieldWithFiniteConstants p (F₁ : Set (HE.Cl K)) a₁) y a₁ A ι →
      (∀ d, IsFrobeniusCompatibleDerivation A d → ∀ i, (∃ (w : ValuationSubring (HE.Cl K)) (g : F.fixingSubgroup) (n : ℕ), Gd F S w ∧ HE.Fr p g.1 w n ∧ 𝒪.valuation (tr i g) = 1) →
        ∃ Φ Ψ N : A.M, CrystalMatrixHypotheses p E a₁ ι F₁ S₁ d (fun g => em (tr i g)) (fun g => em (dt i g)) Φ Ψ N) ∧
      ((∀ i w (g : F.fixingSubgroup) (n : ℕ), g.1 ∈ F₁.fixingSubgroup → Gd F₁ S₁ w → HE.Fr p g.1 w n → 𝒪.valuation (tr i g - 1) < 1) →
        ∃ (Y : Finset (kF (K := K) p)) (C r : ℕ) (m : Fin r → A.Γ) (β : Fin s → Fin 2 → Fin 2 → Fin r → A.Γ), IsFiniteEtaleModel p E a₁ ι y Y C m ∧
          (∀ i u v t, IsOverconvergentRational p E a₁ ι y Y C (β i u v t)) ∧ ∀ w, Off p y Y w → Gd F₁ S₁ w ∧ ∀ i, HasTracesAndDeterminantsAt p E a₁ ι F₁
            (!![1, 0; 0, 0] + A.π • Matrix.of fun u v => ∑ t, β i u v t * m t) w (fun g => em (tr i g)) fun g => em (dt i g))

def AB2M : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], p ≠ l → ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [CharP K p] [Algebra ka K],
  IsFunField ka K → ∀ (F : IntermediateField K (HE.Cl K)) (S : Set (ValuationSubring F)), FiniteDimensional K F → S.Finite →
  ∀ (L : Type) [Field L] [Algebra ℚ_[l] L] [FiniteDimensional ℚ_[l] L] [TopologicalSpace L] [IsModuleTopology ℚ_[l] L] (j : L →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (s : ℕ) (W : Fin s → (F.fixingSubgroup →* Matrix.GeneralLinearGroup (Fin 2) L)), (∀ i, Sys p l j F S (W i)) →
  ∀ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p), IsLocalHom r₀ → ∀ T : Finset (EllAdicAlgClosure l), (∀ x ∈ T, IsAlgebraic ℚ x) →
  ∃ (E : Polynomial ℤ) (a : ℕ) (Fd : Subfield (EllAdicAlgClosure l)) (em : EllAdicAlgClosure l → RamifiedWittVector p E (kF (K := K) p)), (∀ x ∈ T, x ∈ Fd) ∧
    OutM p l E a F S (fun i g => j (W i g).val.trace) (fun i g => j (W i g).val.det) 𝒪 r₀ Fd em

def TripodMainOfHypotheses : Prop := AB2M → TripodMainTheorem


end AffineCurveCorrespondences
end G
end PadicSections
