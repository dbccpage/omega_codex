import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.CurveSurfaceGroup (Ine NuO)
def CurveIsPullbackOfMovingCusp : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (P E' : Type) [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (r : B →* E) (A : AddedCusp M r P E')
  (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (ρ : B →* Ω ≃ₐ[K] Ω), 2 < 2 * g + n → Continuous ρ → Function.Surjective ρ →
  χ = (cy p K Ω).comp ρ → Continuous r → (∀ x, M.π (r x) = x) → Lc A.N ρ → Lc M ρ ∧
    ∀ (P' E'' : Type) [Group P'] [TopologicalSpace P'] [Pf P'] [Group E''] [TopologicalSpace E''] [Pf E''] (U : AddedCusp M (MonoidHom.id E) P' E''), ∃ α, IsAddedCuspEquivariantIso A U r ⊤ α
section
variable {p : ℕ} [Fact p.Prime] {P F : Type} [Group P] [TopologicalSpace P] [Group F] [TopologicalSpace F] (φ : P →* F)
variable (p) in
def PowersAgreeOnCharacters (y y' : P) : Prop := ∀ (U : Subgroup F) (k : ℕ) (l : U.comap φ →* Multiplicative (ZMod (p ^ k))) (m : ℕ) (h : y ^ m ∈ U.comap φ) (h' : y' ^ m ∈ U.comap φ),
  IsOpen (U : Set F) → U.Normal → IsLocallyConstant l → l ⟨_, h⟩ = l ⟨_, h'⟩
end
def PullbackSectionLemma1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (P E' : Type) [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (r : B →* E) (A : AddedCusp M r P E')
  (C : FunctionFieldGaloisData) (i : C.G →* E'), 2 < 2 * g + n → (∀ x, M.π (r x) = x) → IsProPCurveGroup₂ A.N C i → IsProPCurveGroup₂ M C (A.f.toMonoidHom.comp i)
def SurfaceGroupPairLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F) (Λ : KernelMeasureFiltration A) (k : ℕ) (ψ : LocallyConstant (Fin 1 → F) (ZMod (p ^ k))),
  ∃ T : Set (Subgroup F), (∃ U ∈ T, IsOpen (U : Set F) ∧ U.Normal) ∧
    (0 < n → ∀ U : Subgroup F, IsOpen (U : Set F) → U.Normal → (∀ u ∈ U, ∀ t, ψ (u • t) = ψ t) → U ∈ T) ∧
    ∀ U ∈ T, ∃ l : U.comap A.φ.toMonoidHom →* Multiplicative (ZMod (p ^ k)), IsLocallyConstant l ∧
      ∀ f : U.comap A.φ.toMonoidHom, f.1 ∈ A.N → (l f).toAdd = Λ.pr 1 f k ψ
def TupleFunctionalLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] [Pf F] (j : ℕ) (m : TestFunctionFunctional p (Fin (j + 1) → F)) (m' : TestFunctionFunctional p (Fin (j + 2) → F)), M0 m →
  (∀ k (φ : LocallyConstant _ (ZMod (p ^ k))) ψ, (∀ t, ψ t = φ (Fin.snoc t 1) - φ (Fin.cons 1 t)) → m' k φ = m k ψ) →
  (KillsShuffles m' → KillsShuffles m) ∧ ((∀ k φ, m' k φ = 0) → ∀ k φ, m k φ = 0)
def K1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F)
  (β : MulAut P × MulAut F × ℤ_[p]ˣ) (q : P) (z : Multiplicative ℤ_[p] →ₜ* P), A.IsLastCuspAutomorphism β → ¬ IsOfFinOrder β.2.2 →
  q * β.1 (z (ofAdd 1)) * q⁻¹ = z (ofAdd (β.2.2 : ℤ_[p])) → A.φ (z (ofAdd 1)) = 1 → PowersAgreeOnCharacters p A.φ.toMonoidHom (z (ofAdd 1)) 1 → z (ofAdd 1) = 1
def K2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F) (i : Fin (n + 1)) (y : P)
  (β : MulAut P × MulAut F × ℤ_[p]ˣ) (q : P) (z : Multiplicative ℤ_[p] →ₜ* P), A.IsLastCuspAutomorphism β → ¬ IsOfFinOrder β.2.2 →
  q * β.1 (z (ofAdd 1)) * q⁻¹ = z (ofAdd (β.2.2 : ℤ_[p])) → A.φ (z (ofAdd 1)) = A.φ (y * A.T.c i (ofAdd 1) * y⁻¹) →
  PowersAgreeOnCharacters p A.φ.toMonoidHom (z (ofAdd 1)) (y * A.T.c i (ofAdd 1) * y⁻¹) → ∃ f ∈ A.N, z (ofAdd 1) = f * (y * A.T.c i (ofAdd 1) * y⁻¹) * f⁻¹
def IsSpecialisationToPoints (p : ℕ) [Fact p.Prime] (C C' : FunctionFieldGaloisData) (κ : C.k →+* C'.k) (b₁ b₂ : C'.G →* C.G) (b₀ : (C'.Ω ≃ₐ[C'.M] C'.Ω) →* (C.Ω ≃ₐ[C.M] C.Ω))
    (β : Place C.k C.M ↪ Place C'.k C'.M) (η : Place C'.k C'.M) (O : ValuationSubring C'.Ω) : Prop :=
  ∀ (x : Place C.k C.M) (X : ValuationSubring C.Ω), X.comap (algebraMap C.M C.Ω) = x.1 →
    ∃ s : (C.Ω ≃ₐ[C.M] C.Ω) →* (C'.Ω ≃ₐ[C'.M] C'.Ω), Continuous s ∧ (∀ δ, b₀ (s δ) = δ) ∧
      (∀ x₁ x₂ : C.G, (∀ z : C.M, x₁ (algebraMap _ _ z) = x₂ (algebraMap _ _ z)) → (∀ z, z ∈ X ↔ x₁ z ∈ X) → ∃ γ, b₁ γ = x₁ ∧ b₂ γ = x₂ ∧
        ∀ δ δ' : C.Ω ≃ₐ[C.M] C.Ω, δ'.restrictScalars C.L = x₂ * δ.restrictScalars C.L * x₂⁻¹ →
          (s δ').restrictScalars C'.L = γ * (s δ).restrictScalars C'.L * γ⁻¹) ∧
      (∀ V O₀ δ, Ine V O₀ δ → ∃ O' δ', Ine (β V) O' δ' ∧ b₀ δ' = δ) ∧
      ∀ (U : Subgroup (C.Ω ≃ₐ[C.M] C.Ω)) (k : ℕ) (l : U.comap b₀ →* Multiplicative (ZMod (p ^ k))), IsOpen U.carrier → U.Normal → IsLocallyConstant l →
        (∀ V O' (δ : U.comap b₀), V ∉ Set.range β → V ≠ η → Ine V O' δ.1 → l δ = 1) →
        (∀ V O' (δ δ' : U.comap b₀), V ≠ x → Ine (β V) O' δ.1 → δ'.1 = s (b₀ δ.1) → l δ' = l δ) ∧
        ((∀ O' δ, Ine (β x) O' δ → ∃ h, l ⟨δ, h⟩ = 1) → ∀ ε ν (δ δ' : U.comap b₀), AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε → NuO p ε x X ν → NuO p (κ ∘ ε) η O δ.1 → δ'.1 = s ν → l δ' = l δ)
def PullbackSectionLemma2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (B' P E' P' E'' : Type) [Group B'] [TopologicalSpace B'] [Pf B'] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E']
  [Group P'] [TopologicalSpace P'] [Pf P'] [Group E''] [TopologicalSpace E''] [Pf E''] (r : B' →* E) (A : AddedCusp M r P E') (U : AddedCusp M (MonoidHom.id E) P' E''), 2 < 2 * g + n → Continuous χ → Continuous r →
  (∀ q, ∃ y, r y = M.j q) → (∃ y, ¬ IsOfFinOrder (χ (M.π (r y)))) → (∀ x, r x = 1 → x ∈ A.Z) → ∃ α, IsAddedCuspEquivariantIso A U r ⊤ α
def ExtensionSectionLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (P E' : Type) [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (r : B →* E) (A : AddedCusp M r P E')
  (P' E'' : Type) [Group P'] [TopologicalSpace P'] [Pf P'] [Group E''] [TopologicalSpace E''] [Pf E''] (U : AddedCusp M (MonoidHom.id E) P' E'') (J : Subgroup B), 2 < 2 * g + n → Continuous χ →
  (∀ x, M.π (r x) = x) → (∃ x ∈ J, ¬ IsOfFinOrder (χ x)) → IsImageOfCurveGroupOver A.N J → ∃ α, IsAddedCuspEquivariantIso A U r J α
end ProPGrothendieck.CuspidalExtension
