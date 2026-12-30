import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.Theorems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Gam Geo)
open AbsoluteGrothendieck.L0 (Qb IsLine1)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsPadicPower₂ Fre IsMarkedExtension₂ chi InL Can CanI IsEmbeddingOverBase Out Iso IsMarkedExtensionIso)
open AbsoluteGrothendieck.ThricePuncturedLine (G1E IsProLTripodExtension ThricePuncturedLineConclusion)
variable (l : ℕ) [Fact l.Prime]
def HasOnePlaceOver (k : Type) [Field k] : Prop := ∀ v v' : Ideal (𝓞 k), v.IsMaximal → v'.IsMaximal → (l : 𝓞 k) ∈ v → (l : 𝓞 k) ∈ v' → v = v'
def ThricePuncturedLineOverRat : Prop := l ≠ 2 → ThricePuncturedLineConclusion l
def ThricePuncturedLineOnePlaceOrCM : Prop := l ≠ 2 → ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [Pf E]
    (pr : E →* AbsGaloisGroup₂ k) (α β : Fin 0 → pr.ker) (x : Fin 3 → pr.ker) (ι : Kb k →+* Qb l),
    (HasOnePlaceOver l k ∨ IsCMField k ∧ HasOnePlaceOver l (maximalRealSubfield k)) → ProP l pr.ker → MarkSys l α β x → IsMarkedExtension₂ l (chi l k) pr x → G1E l pr ι →
    ∀ ε : ℕ+ → Kb k, Eps ε → ∃ h : ℤ_[l]ˣ, IsProLTripodExtension l pr x ε h
def Dk {k : Type} [Field k] (ι : Kb k →+* Qb l) (Γ : Subgroup (padicAbsGaloisGroup l)) : Subgroup (AbsGaloisGroup₂ k) :=
  ((Gam (MonoidHom.id (AbsGaloisGroup₂ k)) l ι) ⊓ Γ.comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _)
def Ori {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [Pf E] (pr : E →* AbsGaloisGroup₂ k) (x : Fin 3 → pr.ker) (ε : ℕ+ → Kb k)
    (ι : Kb k →+* Qb l) (Γ : Subgroup (padicAbsGaloisGroup l)) (h : ℤ_[l]ˣ) : Prop := ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [Pf E'] (pr' : E' →* AbsGaloisGroup₂ k)
    (x' : Fin 3 → pr'.ker), Continuous pr' → IsProLTripodExtension l pr' x' ε h → ∃ θ : pr'.ker ≃* pr.ker, Iso (Dk l ι Γ) pr pr' x x' θ
def ThricePuncturedLinePlaceExponents : Prop := l ≠ 2 → ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [Pf E]
    (pr : E →* AbsGaloisGroup₂ k) (α β : Fin 0 → pr.ker) (x : Fin 3 → pr.ker) (ε : ℕ+ → Kb k), ProP l pr.ker → MarkSys l α β x → IsMarkedExtension₂ l (chi l k) pr x → Eps ε →
    (∀ ι, G1E l pr ι → ∃ h, Ori l pr x ε ι ⊤ h) ∧ ∀ h, (∀ ι, Ori l pr x ε ι ⊤ h) → IsProLTripodExtension l pr x ε h
def ProfiniteExtensionMemberExists : Prop := l ≠ 2 → ∀ (k : Type) [Field k] [NumberField k], ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E)
    (pr : E →* AbsGaloisGroup₂ k) (α β : Fin 0 → pr.ker) (x : Fin 3 → pr.ker), ProP l pr.ker ∧ MarkSys l α β x ∧ IsMarkedExtension₂ l (chi l k) pr x ∧ ∀ ι, G1E l pr ι
def ThricePuncturedLineLocalQuotient (K : Type) [Field K] [Algebra K (Qb l)] {Γ : Subgroup (padicAbsGaloisGroup l)} {F : Type} [Group F] [TopologicalSpace F] (ρ : Γ →* MulAut F)
    (x : Fin 3 → F) (ζ : ℕ+ → Qb l) (h : ℤ_[l]ˣ) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : Algebra (RatFunc K) Ω)
    (_ : IsScalarTower K (RatFunc K) Ω) (_ : IsAlgClosure (RatFunc K) Ω) (j : Qb l →ₐ[K] Ω)
    (π : Geo K Ω →* F), Continuous π ∧ Function.Surjective π ∧
    (∀ γ : Geo K Ω, Out K (![0, 1] : Fin 2 → K) (γ : Ω ≃ₐ[RatFunc K] Ω) → π γ = 1) ∧
    (∀ σ : Γ, ∃ T : Ω ≃ₐ[RatFunc K] Ω,
      (∀ s : Qb l, T (j s) = j ((σ : padicAbsGaloisGroup l) s)) ∧ ∀ γ γ' : Geo K Ω,
        (γ' : Ω ≃ₐ[RatFunc K] Ω) = T * γ * T⁻¹ → π γ' = ρ σ (π γ)) ∧
    (∀ c : Fin 2, ∃ (ν : Geo K Ω) (f y : F), Can K (fun M : ℕ+ => j (ζ M))
      (algebraMap K Ω ((![0, 1] : Fin 2 → K) c)) (ν : Ω ≃ₐ[RatFunc K] Ω) ∧
      IsPadicPower₂ l (x c.castSucc) (h : ℤ_[l]) y ∧ π ν = f * y * f⁻¹) ∧
    ∃ (ν : Geo K Ω) (f y : F), CanI K (fun M : ℕ+ => j (ζ M)) (ν : Ω ≃ₐ[RatFunc K] Ω) ∧
      IsPadicPower₂ l (x 2) (h : ℤ_[l]) y ∧ π ν = f * y * f⁻¹
def NumberFieldArithmeticExtension : Prop := l ≠ 2 → ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [Pf E]
    (pr : E →* AbsGaloisGroup₂ k) (α β : Fin 0 → pr.ker) (x : Fin 3 → pr.ker) (ι : Kb k →+* Qb l) (Γ : Subgroup (padicAbsGaloisGroup l)), IsOpen (Γ : Set (padicAbsGaloisGroup l)) →
    ProP l pr.ker → MarkSys l α β x → Continuous pr → (∀ τ ∈ Γ, ∃ e, (e, τ) ∈ Gam pr l ι) →
    (∀ e : E, pr e ∈ Dk l ι Γ → ∀ c, ∃ g : pr.ker, IsPadicPower₂ l (x c) (chi l k (pr e) : ℤ_[l]) (g * MulAut.conjNormal e (x c) * g⁻¹)) → G1E l pr ι →
    ∃ ρ : Γ →* MulAut pr.ker, IsLine1 l ρ x ∧ ∀ σ : Γ, ∃ e : E, (e, (σ : padicAbsGaloisGroup l)) ∈ Gam pr l ι ∧ ρ σ = MulAut.conjNormal e
def LocalFieldSubgroupLemma : Prop := ∀ (K : Type) [Field K] [Algebra ℚ_[l] K] [Algebra K (Qb l)] [IsScalarTower ℚ_[l] K (Qb l)]
    (Γ : Subgroup (padicAbsGaloisGroup l)) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (ρ : Γ →* MulAut F) (x : Fin 3 → F) (ζ : ℕ+ → Qb l),
    (∀ τ : padicAbsGaloisGroup l, τ ∈ Γ ↔ ∀ c : K, τ (algebraMap K (Qb l) c) = algebraMap K (Qb l) c) →
    IsLine1 l ρ x → (∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) → (∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) → ∃ h : ℤ_[l]ˣ, ThricePuncturedLineLocalQuotient l K ρ x ζ h
def TripodExtensionLemma : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [Pf E] (pr : E →* AbsGaloisGroup₂ k) (x : Fin 3 → pr.ker)
    (ε : ℕ+ → Kb k) (ι : Kb k →+* Qb l) (K : Type) [Field K] [Algebra k K] [Algebra K (Qb l)] [Algebra.IsAlgebraic K (Qb l)] (Γ : Subgroup (padicAbsGaloisGroup l))
    (ρ : Γ →* MulAut pr.ker) (h : ℤ_[l]ˣ),
    Eps ε → Continuous pr → IsEmbeddingOverBase K ι → (Fre l fun c : Fin 2 => x c.castSucc) → ThricePuncturedLineLocalQuotient l K ρ x (fun M => ι (ε M)) h →
    (∀ σ, ∃ e : E, (e, σ.1) ∈ Gam pr l ι ∧ ρ σ = MulAut.conjNormal e) → Ori l pr x ε ι Γ h
def UnitExponentExtensionProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] (ε : ℕ+ → Kb k) (h : ℤ_[l]ˣ), Eps ε →
    (∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (pr : E →* AbsGaloisGroup₂ k) (x : Fin 3 → pr.ker), IsMarkedExtension₂ l (chi l k) pr x ∧ IsProLTripodExtension l pr x ε h) ∧
    ∀ (E E' : Type) [Group E] [TopologicalSpace E] [Pf E] [Group E'] [TopologicalSpace E'] [Pf E'] (pr : E →* AbsGaloisGroup₂ k) (pr' : E' →* AbsGaloisGroup₂ k)
      (x : Fin 3 → pr.ker) (x' : Fin 3 → pr'.ker) (Φ : E' ≃* E), Continuous pr → ProP l pr.ker → IsMarkedExtensionIso pr pr' x x' Φ → IsProLTripodExtension l pr' x' ε h → IsProLTripodExtension l pr x ε h
def PrimeOfPadicEmbedding : Prop := ∀ (k : Type) [Field k] [NumberField k],
    (∀ ι : Kb k →+* Qb l, ∃ w : Ideal (𝓞 (Kb k)), w.IsMaximal ∧ (l : 𝓞 (Kb k)) ∈ w ∧ w.inertia (AbsGaloisGroup₂ k) ≤ Dk l ι ⊤) ∧
    ∀ w : Ideal (𝓞 (Kb k)), w.IsMaximal → (l : 𝓞 (Kb k)) ∈ w → ∃ ι : Kb k →+* Qb l, w.inertia (AbsGaloisGroup₂ k) ≤ Dk l ι ⊤
def NumberFieldExtensionComparison : Prop := ∀ (k : Type) [Field k] [NumberField k] (E E' : Type) [Group E] [TopologicalSpace E] [Pf E] [Group E'] [TopologicalSpace E'] [Pf E']
    (pr : E →* AbsGaloisGroup₂ k) (pr' : E' →* AbsGaloisGroup₂ k) (n : ℕ) (x : Fin (n + 2) → pr.ker) (x' : Fin (n + 2) → pr'.ker) (S : Set (Ideal (𝓞 (Kb k)))),
    Fre l ![x 0, x 1] → IsMarkedExtension₂ l (chi l k) pr x → IsMarkedExtension₂ l (chi l k) pr' x' →
    (∀ w ∈ S, w.IsMaximal ∧ (l : 𝓞 (Kb k)) ∈ w ∧ ∃ θ, Iso (w.inertia (AbsGaloisGroup₂ k)) pr pr' x x' θ) →
    ((∀ w : Ideal (𝓞 (Kb k)), w.IsMaximal → (l : 𝓞 (Kb k)) ∈ w → w ∈ S) ∨ S.Nonempty ∧ (HasOnePlaceOver l k ∨ IsCMField k ∧ HasOnePlaceOver l (maximalRealSubfield k))) →
    ∃ Φ : E' ≃* E, IsMarkedExtensionIso pr pr' x x' Φ
end ProPGrothendieck.MeasureValuedCocycles
