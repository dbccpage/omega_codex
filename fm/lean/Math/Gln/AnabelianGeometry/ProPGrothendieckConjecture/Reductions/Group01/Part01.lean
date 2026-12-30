import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Statements.Part01

noncomputable section
open Matrix TensorProduct
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.N
open HilbertEigenformVarieties (Qb ComplexAutomorphismsOver Fix AutomorphismCondition₂)
def Pq {p : ℕ} [Fact p.Prime] [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))] {K : Subfield (PadicAlgCl p)} (r : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* S.M2 (PadicAlgCl p)) (a : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) → S.M2 (PadicAlgCl p)) : Prop :=
  ∃ (R : Type) (_ : NormedCommRing R) (_ : Algebra ℚ_[p] R) (P : Pd p R) (W : Matrix (Fin 2) (Fin 2) (PadicAlgCl p ⊗[ℚ_[p]] R)),
  (∀ t ≠ 0, (∀ g, P.ac g t = ch g.toRingEquiv • t) → P.φ t = p ^ 2 • t → W.det ∣ 1 ⊗ₜ t) ∧
  ∀ T : _ → _ → _ → Prop, (T = fun g σ b => W * (r σ).map (algebraMap _ _) = Matrix.map b (algebraMap (PadicAlgCl p) _) * W.map (Algebra.TensorProduct.map (.id ℚ_[p] _) (P.ac g))) →
    Nb (fun g σ => T g σ 1) ∧ ∀ g σ, (∀ y, ‖y‖ ≤ 1 → ‖σ y - y‖ < 1) → (∀ y, σ y = g y) → T g σ (a σ)
def SY4 : Prop := S.FE → S.CY → S.NI → S.TR → S.RW → S.IS → ∀ (p : ℕ) [Fact p.Prime] [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))] (K : Subfield (PadicAlgCl p)) [NumberField K] [NumberField.IsTotallyReal K] r a (κ : ℂ ≃+* PadicAlgCl p)
  (F : IntermediateField ℚ Qb) [NumberField F] [NumberField.IsTotallyReal F] (s : ComplexAutomorphismsOver F →* PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (e : Qb →+* ℂ_[p]), p ≠ 2 →
  (∀ g : PadicAlgCl p ≃+* PadicAlgCl p, ∀ y ∈ K, ‖g y‖ = ‖y‖) → Rq (K := K) r → Pq r a → Ht r → (∀ σ x, s σ (κ x) = κ (σ x)) → (∀ x, e x = algebraMap _ _ (κ x)) → (∀ x, x ∈ F ↔ κ x ∈ K) →
  ∃ N b f, N ≠ 0 ∧ HilbertEigenformVarieties.IsParallelWeightTwoEigenform N b f ∧ S.Cp b κ.symm (r.comp s) ∧ S.Nk (r.comp s) (fun _ => True) ∧ ∀ κ₂ : PadicAlgCl 2 ≃+* ℂ, ∃ ρ₂, S.Cp b κ₂ ρ₂ ∧ S.Nk ρ₂ (fun _ => True) ∧ (∃ T, ∀ σ, AutomorphismCondition₂ e σ → Fix T σ.toRingEquiv → ρ₂ σ = 1) ∧
    ∀ σ, (∀ y, ‖y‖ ≤ 1 → ‖s σ y - y‖ < 1) → κ (κ₂ (ρ₂ σ).trace) = (a (s σ)).trace
end ProPGrothendieck.GrothendieckReductions.N
