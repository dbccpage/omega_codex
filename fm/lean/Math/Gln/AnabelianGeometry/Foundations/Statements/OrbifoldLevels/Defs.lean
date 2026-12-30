import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.WordCoefficients

namespace PadicSections
namespace G
namespace PuncturedLineSections

noncomputable section

structure OrbifoldLevel (H : Type) [Group H] where
  U : Subgroup H
  m : ℕ
  x : Fin m → U
  o : Fin m → ℕ
  f : H
section
variable (l : ℕ) {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
def OrbifoldLevel.G (D : OrbifoldLevel H) (i : Fin D.m) : Set H := {y | ∃ u ∈ D.U, y = u * (D.x i : H) * u⁻¹}
def OrbifoldLevel.K (D : OrbifoldLevel H) : Subgroup H := (Subgroup.closure {y | ∃ i, D.o i ≠ 0 ∧ y ∈ D.G i}).topologicalClosure
def OrbifoldLevel.Fr (D : OrbifoldLevel H) : Prop := IsClosed (D.U : Set H) ∧ Dense ((Subgroup.closure (Set.range D.x) : Subgroup D.U) : Set D.U) ∧ (∀ i, D.x i ^ D.o i = 1) ∧
  ∀ (P : Type) [Group P] [Finite P], IsPGroup l P → ∀ g : Fin D.m → P, (∀ i, g i ^ D.o i = 1) → ∃ φ : D.U →* P, IsOpen (φ.ker : Set D.U) ∧ ∀ i, φ (D.x i) = g i
def SDf (k : H) (φ : H → ZMod l) : H → ZMod l := fun g => φ (k * g) - φ g
def SCj (K : Subgroup H) (f : H) : ℕ → (H → ZMod l) → Prop
  | 0, φ => ∀ k ∈ K, φ (k * f) = 0
  | j + 1, φ => ∀ k ∈ K, SCj K f j (SDf l k φ)
def SLc (D : OrbifoldLevel H) (j : ℕ) (φ : H → ZMod l) : Prop := IsLocallyConstant φ ∧ SCj l D.K D.f j φ
def IsOrbifoldLevelRefinement (D : OrbifoldLevel H) (i : Fin D.m) (D' : OrbifoldLevel H) : Prop := D'.U ≤ D.U ∧ D'.f * D.f⁻¹ ∈ D.K ∧ ∀ r, D'.o r ≠ 0 →
  ∃ (k : Fin D.m) (a : ℕ), D.o k ≠ 0 ∧ (k = i → l ∣ a) ∧ ∃ y ∈ D.G k, (D'.x r : H) = y ^ a
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] (β : Γ →* MulAut H) (c : Γ → H)
def SKp (D : OrbifoldLevel H) (Γ' : Subgroup Γ) : Prop := IsOpen (Γ' : Set Γ) ∧ ∀ γ ∈ Γ', (∀ u ∈ D.U, β γ u ∈ D.U) ∧ (∀ i, D.o i ≠ 0 → β γ (D.x i) ∈ D.G i) ∧ β γ D.f * c γ * D.f⁻¹ ∈ D.K
def SNo (D : OrbifoldLevel H) : Prop := ∀ i, D.o i ≠ 0 → ∀ y ∈ D.G i, ∀ Γ' : Subgroup Γ, IsOpen (Γ' : Set Γ) → ∃ γ ∈ Γ', ∀ k ∈ D.K, β γ y ≠ k * y * k⁻¹
def IsInvariantLevelFunctional (D : OrbifoldLevel H) (j : ℕ) (Γ' : Subgroup Γ) (μ : (H → ZMod l) → ZMod l) : Prop := ∀ φ, SLc l D j φ → (∀ ψ, SLc l D j ψ → μ (φ + ψ) = μ φ + μ ψ) ∧
  ((∀ k ∈ D.K, φ (k * D.f) = φ D.f) → μ φ = φ D.f) ∧ ∀ γ ∈ Γ', μ (fun g => φ (β γ g * c γ)) = μ φ
end
def ForallGroupActionSetting (P : ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (Γ : Type) [Group Γ] [TopologicalSpace Γ] (_ : Γ →* MulAut H) (_ : Γ → H), Prop) : Prop :=
  ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] (β : Γ →* MulAut H) (c : Γ → H),
    (Continuous fun z : Γ × H => β z.1 z.2) → Continuous c → (∀ γ δ, c (γ * δ) = β γ (c δ) * c γ) →
    (∀ (γ : Γ) (N : Subgroup H), N.Normal → IsOpen (N : Set H) → ∃ k : ℕ, ∀ h : H, β (γ ^ l ^ k) h * h⁻¹ ∈ N) → P l H Γ β c
def SPu : Prop := ForallGroupActionSetting fun l _ H _ _ _ Γ _ _ β c => ∀ S : Set (OrbifoldLevel H), (∀ D ∈ S, D.Fr l ∧ SNo β D ∧ (∃ Γ', SKp β c D Γ') ∧ ∀ i, D.o i ≠ 0 → ∃ D' ∈ S, IsOrbifoldLevelRefinement l D i D') →
  ∀ D ∈ S, ∀ Γ', SKp β c D Γ' → ∃ k ∈ D.K, ∀ γ ∈ Γ', β γ (k * D.f) * c γ = k * D.f
def SCa : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (K : Subgroup H) (f : H) (φ : H → ZMod l), (IsLocallyConstant φ → ∃ j, SCj l K f j φ) ∧ ∀ j : ℕ,
  (SCj l K f j φ → SCj l K f (j + 1) φ ∧ (∀ (a : ZMod l) ψ, SCj l K f j ψ → SCj l K f j (a • φ + ψ)) ∧ (∀ k ∈ K, SCj l K f j fun g => φ (k * g)) ∧
    ∀ (K' : Subgroup H) (f' : H), K' ≤ K → f' * f⁻¹ ∈ K → SCj l K' f' j φ) ∧
  (IsLocallyConstant φ → ∀ T : Set H, T ⊆ K → IsClosed (K : Set H) → (∀ y ∈ T, SCj l K f j (SDf l y φ)) → ∀ y ∈ (Subgroup.closure T).topologicalClosure, SCj l K f j (SDf l y φ)) ∧
  (SCj l K f (j + 2) φ → ∀ y ∈ K, ∀ k ∈ K, SCj l K f j (SDf l (y * k) φ - SDf l y φ - SDf l k φ))
def SSp : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ D : OrbifoldLevel H, D.Fr l → ∀ (j : ℕ) (φ η : H → ZMod l) (i : Fin D.m), SLc l D (j + 2) φ → IsLocallyConstant η →
  (∀ k ∈ D.K, ∀ y : H, η (k * y * k⁻¹) = η y) → ∃ φ', SLc l D (j + 2) φ' ∧ ∀ r, D.o r ≠ 0 → ∀ y ∈ D.G r, SCj l D.K D.f j (SDf l y φ' - (if r = i then η y else 0) • SDf l y φ)
def SZa : Prop := ∀ (l : ℕ) [Fact l.Prime] (X Γ : Type) [TopologicalSpace X] [CompactSpace X] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [MulAction Γ X]
    [ContinuousSMul Γ X] (A : Subalgebra (ZMod l) (X → ZMod l)) (μ : A →+ ZMod l), μ ≠ 0 → (∀ η : A, IsLocallyConstant η.1 ∧ ∀ γ : Γ, (∃ k : ℕ, ∀ y, η.1 (γ ^ l ^ k • y) = η.1 y) ∧
      ∃ η' : A, (∀ y, η'.1 y = η.1 (γ • y)) ∧ μ η' = μ η) → ∃ (y : X) (Γ' : Subgroup Γ), IsOpen (Γ' : Set Γ) ∧ ∀ γ ∈ Γ', ∀ η : A, η.1 (γ • y) = η.1 y
def SUq : Prop := ForallGroupActionSetting fun l _ H _ _ _ Γ _ _ β c => ∀ (D : OrbifoldLevel H) Γ', D.Fr l → SNo β D → SKp β c D Γ' → ∀ (j : ℕ) μ μ', IsInvariantLevelFunctional l β c D j Γ' μ → IsInvariantLevelFunctional l β c D j Γ' μ' →
  ∀ φ, SLc l D j φ → μ φ = μ' φ
def SSt : Prop := ForallGroupActionSetting fun l _ H _ _ _ Γ _ _ β c => ∀ (D : OrbifoldLevel H) Γ', D.Fr l → SNo β D → SKp β c D Γ' → ∀ j : ℕ, (∃ μ, IsInvariantLevelFunctional l β c D (j + 1) Γ' μ) →
  (∀ i, D.o i ≠ 0 → ∃ (D' : OrbifoldLevel H) (Γ'' : Subgroup Γ) (μ' : _), IsOrbifoldLevelRefinement l D i D' ∧ SKp β c D' Γ'' ∧ IsInvariantLevelFunctional l β c D' (j + 1) Γ'' μ') → ∃ μ, IsInvariantLevelFunctional l β c D (j + 2) Γ' μ
def OrbifoldLevelFirstReduction : Prop := SCa → SSp
def OrbifoldLevelUniquenessReduction : Prop := SCa → SSp → SZa → SUq
def SStOf : Prop := SCa → SSp → SUq → SSt
def OrbifoldLevelSecondReduction : Prop := SCa → SZa → SUq → SSt → SPu

end

end PuncturedLineSections
end G
end PadicSections
