import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.PullbackAlongSection

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily IsCanonicalGeneratorAt₂ Ine NuO)
def Gpd (p : ℕ) [Fact p.Prime] (C C' : FunctionFieldGaloisData) (κ : C.k →+* C'.k) (b₁ b₂ : C'.G →* C.G) (b₀ : (C'.Ω ≃ₐ[C'.M] C'.Ω) →* (C.Ω ≃ₐ[C.M] C.Ω))
  (β : Place C.k C.M ↪ Place C'.k C'.M) (η : Place C'.k C'.M) (O : ValuationSubring C'.Ω) : Prop := Continuous b₁ ∧ Continuous b₂ ∧ Continuous b₀ ∧ Function.Surjective b₀ ∧
  AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen C'.k C'.M = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen C.k C.M ∧ (∀ γ, b₁ γ = 1 ↔ ∃ δ : C'.Ω ≃ₐ[C'.M] C'.Ω, δ.restrictScalars C'.L = γ) ∧
  (∀ δ, b₂ (δ.restrictScalars C'.L) = (b₀ δ).restrictScalars C.L) ∧ (∀ γ (z : C.M), b₁ γ (algebraMap _ _ z) = b₂ γ (algebraMap _ _ z)) ∧
  (∀ γ, cy p C.L C.Ω (b₁ γ) = cy p C'.L C'.Ω γ) ∧ η ∉ Set.range β ∧ O.comap (algebraMap C'.M C'.Ω) = η.1 ∧
  (∀ x, ∃ γ, b₁ γ = x ∧ b₂ γ = x ∧ ∀ z, z ∈ O ↔ γ z ∈ O) ∧ (∀ V O' δ, V ∉ Set.range β → Ine V O' δ → b₀ δ = 1) ∧
  (∀ V O' δ, Ine (β V) O' δ → ∃ O'', Ine V O'' (b₀ δ)) ∧ (∀ ε V δ, IsCanonicalGeneratorAt₂ p (κ ∘ ε) (β V) δ → IsCanonicalGeneratorAt₂ p ε V (b₀ δ)) ∧
  ∀ (γ : C'.G) V V', (∀ z z' : C.M, b₂ γ (algebraMap _ _ z) = algebraMap _ _ z' → (z ∈ V.1 ↔ z' ∈ V'.1)) →
    ∀ z z' : C'.M, γ (algebraMap _ _ z) = algebraMap _ _ z' → (z ∈ (β V).1 ↔ z' ∈ (β V').1)
def GenericPointSpecialisations : Prop := ∀ (p : ℕ) [Fact p.Prime] (C : FunctionFieldGaloisData), ∃ (C' : FunctionFieldGaloisData) (κ : C.k →+* C'.k) (b₁ b₂ : C'.G →* C.G) (b₀ : (C'.Ω ≃ₐ[C'.M] C'.Ω) →* (C.Ω ≃ₐ[C.M] C.Ω))
  (β : Place C.k C.M ↪ Place C'.k C'.M) (η : Place C'.k C'.M) (O : ValuationSubring C'.Ω), Gpd p C C' κ b₁ b₂ b₀ β η O ∧ IsSpecialisationToPoints p C C' κ b₁ b₂ b₀ β η O
theorem genericPoint_GP_of_GQ (h : GenericPointSpecialisations) : ExistsConstantFieldExtension := fun p _ C => by
  obtain ⟨C', κ, b₁, b₂, b₀, β, η, O, h, -⟩ := h p C
  exact ⟨C', κ, b₁, b₂, b₀, β, η, O, h⟩
def IsProPCurveGroupWithData {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E]
  {χ : B →* ℤ_[p]ˣ} (M : ProPGrothendieck.CuspidalExtension.Mx χ g n F E) (C : FunctionFieldGaloisData) (i : C.G →* E) (S : Finset (Place C.k C.M)) (b : Fin n → Place C.k C.M) (ε : ℕ → C.k) (π : (C.Ω ≃ₐ[C.M] C.Ω) →* F) : Prop :=
  Continuous i ∧ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen C.k C.M = g ∧ (∀ γ, χ (M.π (i γ)) = cy p C.L C.Ω γ) ∧ AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε ∧ Grp p S π ∧
    IsCuspGeneratorFamily p ε S π b (fun c => M.S.c c (ofAdd 1)) ∧ ∀ γ, i (γ.restrictScalars C.L) = M.j (π γ)
def GenericPointCusp : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (C : FunctionFieldGaloisData) (i : C.G →* E) (S : Finset (Place C.k C.M)) (b : Fin n → Place C.k C.M) (ε : ℕ → C.k) (π : (C.Ω ≃ₐ[C.M] C.Ω) →* F)
  (C' : FunctionFieldGaloisData) (κ : C.k →+* C'.k) (b₁ b₂ : C'.G →* C.G) (b₀ : (C'.Ω ≃ₐ[C'.M] C'.Ω) →* (C.Ω ≃ₐ[C.M] C.Ω))
  (β : Place C.k C.M ↪ Place C'.k C'.M) (η : Place C'.k C'.M) (O : ValuationSubring C'.Ω), 2 < 2 * g + n → IsProPCurveGroupWithData M C i S b ε π → Gpd p C C' κ b₁ b₂ b₀ β η O →
  ∃ (P E' : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (A : AddedCusp M i P E') (i' : C'.G →* E')
    (S' : Finset (Place C'.k C'.M)) (ε₀ : ℕ → C.k) (π' : (C'.Ω ≃ₐ[C'.M] C'.Ω) →* P), Function.Surjective i' ∧ AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε₀ ∧ (0 < n → ε₀ = ε) ∧
    IsProPCurveGroupWithData A.N C' i' S' (Fin.snoc (α := fun _ => Place C'.k C'.M) (β ∘ b) η) (κ ∘ ε₀) π' ∧ (∀ γ, A.N.π (i' γ) = b₁ γ) ∧ (∀ γ, A.f (i' γ) = i (b₂ γ)) ∧
    (∀ δ, A.φ (π' δ) = π (b₀ δ)) ∧ ∃ ν, NuO p (κ ∘ ε₀) η O ν ∧ π' ν = A.N.S.c (Fin.last n) (ofAdd 1)
theorem genericPoint_GD_of_GP_GE (hP : ExistsConstantFieldExtension) (h : GenericPointCusp) : FunctionFieldExtensionLemma := by
  intro p _ g n B F E _ _ _ _ _ _ _ _ _ χ M C i hn ⟨d1, d2, d3, S, b, ε, π, d⟩
  obtain ⟨C', κ, b₁, b₂, b₀, β, η, O, k⟩ := hP p C
  obtain ⟨P, E', _, _, _, _, _, _, A, i', S', ε₀, π', h1, -, -, ⟨e1, e2, e3, e⟩, -⟩ := h p g n B F E χ M C i S b ε π C' κ b₁ b₂ b₀ β η O hn ⟨d1, d2, d3, d⟩ k
  exact ⟨P, E', _, _, ‹_›, _, _, ‹_›, A, C', i', ⟨e1, e2, e3, _, _, _, _, e⟩, (MonoidHom.range_eq_top.2 h1).trans (Subgroup.comap_top _).symm⟩
def FillingLastCuspLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (P E' : Type) [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (r : B →* E) (A : AddedCusp M r P E')
  (C : FunctionFieldGaloisData) (i : C.G →* E') (S : Finset (Place C.k C.M)) (b : Fin (n + 1) → Place C.k C.M) (ε : ℕ → C.k) (π : (C.Ω ≃ₐ[C.M] C.Ω) →* P), 2 < 2 * g + n → (∀ x, M.π (r x) = x) →
  IsProPCurveGroupWithData A.N C i S b ε π → ∃ S₀, IsProPCurveGroupWithData M C (A.f.toMonoidHom.comp i) S₀ (b ∘ Fin.castSucc) ε (A.φ.toMonoidHom.comp π)
theorem pullbackSectionLemma1_of (h : FillingLastCuspLemma) : PullbackSectionLemma1 := by
  intro p _ g n B F E _ _ _ _ _ _ _ _ _ χ M P E' _ _ _ _ _ _ r A C i hn hr ⟨d1, d2, d3, S, b, ε, π, d⟩
  obtain ⟨S₀, e1, e2, e3, e⟩ := h p g n B F E χ M P E' r A C i S b ε π hn hr ⟨d1, d2, d3, d⟩
  exact ⟨e1, e2, e3, _, _, _, _, e⟩
def CurveKernelActsTrivially : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (C : FunctionFieldGaloisData) (i : C.G →* E) (P E' : Type) [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (A : AddedCusp M i P E'),
  2 < 2 * g + n → Continuous χ → (∃ γ, ¬ IsOfFinOrder (χ (M.π (i γ)))) → IsProPCurveGroup₂ M C i → ∀ x, i x = 1 → x ∈ A.Z
end ProPGrothendieck.CuspidalExtension
