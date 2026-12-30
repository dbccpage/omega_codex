import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Statement

open Filter Topology Matrix MeasureTheory Function NumberField IsDedekindDomain
open GaussianFoundations.Lie (IsLie)
open GaussianFoundations.Motives (GalQ)
open ModelCorollaries.Statement (Rep)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace GeneralLinearForms.Unique

structure Cpt : Type 1 where
  G : Type
  [grp : Group G] [top : TopologicalSpace G] [tg : IsTopologicalGroup G] [cpt : CompactSpace G] [t2 : T2Space G] [sc : SecondCountableTopology G]
instance : CoeSort Cpt Type := ⟨Cpt.G⟩
attribute [instance] Cpt.grp Cpt.top Cpt.tg Cpt.cpt Cpt.t2 Cpt.sc

section
variable {ι G G' Γ : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] [Group Γ] [TopologicalSpace Γ]
def ind (H : Subgroup G) (f : G → ℂ) (g : G) : ℂ := ∑ᶠ c : G ⧸ H, if c.out⁻¹ * g * c.out ∈ H then f (c.out⁻¹ * g * c.out) else 0
def Cheb (F : ι → G → Prop) : Prop := (∀ᶠ v in cofinite, ∃ u, F v u) ∧ ∀ O : Set G, IsOpen O → O.Nonempty → ∃ᶠ v in cofinite, ∃ u ∈ O, F v u
def Gives (F : ι → G → Prop) (F' : ι → G' → Prop) : Prop := Cheb F ∧ ∀ f, IsUnitaryRepCharacter f → ∃ f', IsUnitaryRepCharacter f' ∧ SameFrobeniusEigenvalues F F' f f'
def Alike (F : ι → G → Prop) (F' : ι → G' → Prop) : Prop := Gives F F' ∧ Gives F' F
def Pair (R : G → G' → Prop) (M : Subgroup G) (M' : Subgroup G') : Prop :=
  M.Normal ∧ M'.Normal ∧ IsClosed (M : Set G) ∧ IsClosed (M' : Set G') ∧ ∀ g g', R g g' → (g ∈ M ↔ g' ∈ M')
def IsOpenNormal (V : Subgroup Γ) : Prop := V.Normal ∧ IsOpen (V : Set Γ)
variable (Γ) in
def Wreath : Prop := ∀ (V B : Subgroup Γ) (m : ℕ), IsOpenNormal V → IsOpenNormal B → B ≤ V → m.Prime → ∃ c : Γ → Γ ⧸ V → ZMod m,
  IsLocallyConstant c ∧ (∀ σ τ x, c (σ * τ) x = c σ x + c τ (σ⁻¹ • x)) ∧ ∀ w, ∃ b ∈ B, c b = w
def CommutatorMemImpZpowersSup (V A : Subgroup Γ) (k : ℕ) (τ : Γ) : Prop := ∀ y, y * τ ^ k * y⁻¹ * (τ ^ k)⁻¹ ∈ A → y ∈ Subgroup.zpowers τ ⊔ V
variable (Γ) in
def ProcyclicCentralizerElements : Set Γ := {τ | ∀ (k : ℕ) y, 0 < k → Commute y (τ ^ k) → y ∈ closure (Subgroup.zpowers τ : Set Γ)}
variable (Γ) in
structure Generic : Prop where
  td : TotallyDisconnectedSpace Γ
  existsOpenNormalSupplement : ∀ (V B : Subgroup Γ) σ (k : ℕ), IsOpenNormal V → IsOpenNormal B → B ≤ V → 0 < k → ∃ A τ, IsOpenNormal A ∧ A ⊔ B = V ∧ σ⁻¹ * τ ∈ V ∧ CommutatorMemImpZpowersSup V A k τ
  dense : Dense (ProcyclicCentralizerElements Γ)
  char : ∀ V U : Subgroup Γ, IsOpenNormal V → V ≤ U → ∃ ψ : Γ → ℂ, IsCharacterOn₂ U ψ ∧ ψ 1 = 1 ∧ ∃ v ∈ V, ψ v = -1 ∧ ∀ y ∉ U, ψ (y⁻¹ * v * y) = 1
variable (γ : G →ₜ* Γ) (γ' : G' →ₜ* Γ) (R : G → G' → Prop)
def Based : Prop := Generic Γ ∧ Over γ ∧ Over γ' ∧ Match R ∧ ∀ g g', R g g' → IsConj (γ g) (γ' g')
def S0 (g : G) (g' : G') : Prop := R g g' ∧ γ g = γ' g' ∧ γ g ∈ ProcyclicCentralizerElements Γ
def S1 (g : G) (g' : G') : Prop := (g, g') ∈ closure {p : G × G' | S0 γ γ' R p.1 p.2}
def Normalises {G : Type} [Group G] (w : G) (Φ : Subgroup G) : Prop := ∀ p, w * p * w⁻¹ ∈ Φ ↔ p ∈ Φ
def Sharp (t : G) : Prop := ∀ (d : ℕ) (ρ : Rep G d) (B : unitaryGroup (Fin d) ℂ), IrrOn Set.univ ρ → Commute B (ρ t) → ∃ n : ℕ, (B * ρ t ^ n).1.trace ≠ 0
end

def St_char : Prop := ∀ G : Cpt, (∀ f : G → ℂ, IsUnitaryRepCharacter f ↔ f ∈ AddSubmonoid.closure {f | ∃ (d : ℕ) (ρ : Rep G d), IrrOn Set.univ ρ ∧ tr ρ = f}) ∧
  (∀ (d : ℕ) (ρ : Rep G d), IrrOn Set.univ ρ ↔ 0 < d ∧ ∀ f f', IsUnitaryRepCharacter f → IsUnitaryRepCharacter f' → tr ρ = f + f' → f = 0 ∨ f' = 0) ∧
  (∀ g h : G, (∀ f, IsUnitaryRepCharacter f → f g = f h) → IsConj g h) ∧ ∀ (d : ℕ) (ρ ρ' : Rep G d), tr ρ = tr ρ' → ∃ B, ∀ g, ρ' g = B * ρ g * B⁻¹
def St_ops : Prop := ∀ (G : Cpt) (H : Subgroup G) (f : G → ℂ), (∀ f', IsUnitaryRepCharacter f → IsUnitaryRepCharacter f' → IsUnitaryRepCharacter (f * f') ∧ IsUnitaryRepCharacter (star f)) ∧ (IsOpen (H : Set G) → IsCharacterOn₂ H f → IsUnitaryRepCharacter (ind H f)) ∧
  (H.Normal → IsClosed (H : Set G) → IsUnitaryRepCharacter f → ∀ [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ], IsUnitaryRepCharacter fun g => ∫ m : H, f (m * g) ∂μ)
def St_fin : Prop := ∀ (G : Cpt) [IsLie G], ∃ s : Finset (G → ℂ), (∀ f ∈ s, IsUnitaryRepCharacter f) ∧ ∀ g h, (∀ f ∈ s, f g = f h) → IsConj g h
def St_match : Prop := ∀ (ι : Type) (G G' : Cpt) (F : ι → G → Prop) (F' : ι → G' → Prop), Alike F F' → Match (Rel F F') ∧ Keeps F F' (Rel F F')
def St_pair : Prop := ∀ (G G' : Cpt) (R : G → G' → Prop), Match R → Pair R ⊥ ⊥ ∧ (∀ g g', (∀ f f', IsUnitaryRepCharacter f → IsUnitaryRepCharacter f' → AgreeOnRelated R f f' → f g = f' g') → R g g') ∧
  (∀ (d : ℕ) (ρ : Rep G d), ∃ ρ' : Rep G' d, AgreeOnRelated R (tr ρ) (tr ρ') ∧ Pair R (componentMapKernel ρ) (componentMapKernel ρ')) ∧
  ∀ M M' g g' h h', Pair R M M' → R g g' → R h h' → g⁻¹ * h ∈ M → ∃ y, (y * g' * y⁻¹)⁻¹ * h' ∈ M'
def St_classes : Prop := ∀ (G G' : Cpt) (R : G → G' → Prop), Match R → Classes R
def St_value : Prop := ∀ (E : Type) [Field E] [NumberField E], ∃ a : E, a ≠ 0 ∧ ∀ (m : ℕ) (n : Gal(E/ℚ) → ℕ) (x : E), ∏ δ, δ a ^ n δ = x ^ m → ∀ δ, m ∣ n δ
def St_kummer : Prop := Wreath GalQ
def St_generic : Prop := ∀ (Γ : Cpt) [TotallyDisconnectedSpace Γ], Wreath Γ → Generic Γ
def St_const : Prop := ∀ (G G' Γ : Cpt) (γ : G →ₜ* Γ) (γ' : G' →ₜ* Γ) R, Based γ γ' R → (∀ g, ∃ g', R g g' ∧ γ g = γ' g') ∧ ∀ M M', Pair R M M' → γ '' M = γ' '' M' ∧
  (IsOpen (γ '' M) → ∀ g g' h h', S0 γ γ' R g g' → S0 γ γ' R h h' → g⁻¹ * h ∈ M → ∃ y ∈ componentMapKernel γ', (y * g' * y⁻¹)⁻¹ * h' ∈ M')
def St_small : Prop := ∀ (G Γ : Cpt) [TotallyDisconnectedSpace Γ] (γ : G →ₜ* Γ), Surjective γ → (∀ (d : ℕ) (π : Rep G d), IsOpen (γ '' componentMapKernel π)) ∧
  ∀ (H : Subgroup G) (e : ℕ) (ρ : Rep H e), IsOpen (H : Set G) → ∃ (d : ℕ) (π : Rep G d), componentMapKernel π ≤ (componentMapKernel ρ).map H.subtype
def St_twin : Prop := ∀ (G G' Γ : Cpt) (γ : G →ₜ* Γ) (γ' : G' →ₜ* Γ) R, Based γ γ' R → ∀ U : Subgroup Γ, IsOpen (U : Set Γ) → ∀ f, IsCharacterOn₂ (pre γ U) f →
  ∃ f', IsCharacterOn₂ (pre γ' U) f' ∧ ∀ g g', S0 γ γ' R g g' → γ g ∈ U → f g = f' g'
def St_strong : Prop := ∀ (G G' Γ : Cpt) (γ : G →ₜ* Γ) (γ' : G' →ₜ* Γ) R, Based γ γ' R → Strong γ γ' (S1 γ γ' R) ∧ ∀ g g', S1 γ γ' R g g' → R g g'

def ForStrong (P : ∀ (G G' Γ : Cpt), (G →ₜ* Γ) → (G' →ₜ* Γ) → (G → G' → Prop) → Prop) : Prop :=
  ∀ (G G' Γ : Cpt) [TotallyDisconnectedSpace Γ] γ γ' S, Strong γ γ' S → P G G' Γ γ γ' S
def St_full : Prop := ForStrong fun G G' Γ γ γ' S => (∀ g g', S g g' → (g = 1 ↔ g' = 1)) ∧ (∀ g g' h', S g g' → S g h' → ∃ y ∈ componentMapKernel γ', h' = y * g' * y⁻¹) ∧
  ∀ g g', γ g = γ' g' → (∀ (U : Subgroup Γ) f f', IsOpen (U : Set Γ) → γ g ∈ U → IsCharacterOn₂ (pre γ U) f → IsCharacterOn₂ (pre γ' U) f' →
    (∀ h h', S h h' → γ h ∈ U → f h = f' h') → f g = f' g') → S g g'
def St_coset : Prop := ForStrong fun G G' Γ γ γ' S => Finite Γ → ∀ Φ w (t : componentMapKernel γ) t', Graph γ γ' S Φ → Normalises w Φ → (t.1, t') ∈ Φ → Sharp t → Commute w.1 t.1 →
  (∀ n : ℕ, S (w.1 * t.1 ^ n) (w.2 * t' ^ n)) → ∀ p ∈ Φ, S (w * p).1 (w * p).2
def St_cyclic : Prop := ForStrong fun G G' Γ γ γ' S => IsLie G → IsLie G' → Finite Γ → IsCyclic Γ → ∀ Φ, Graph γ γ' S Φ → ∃ C, Φ ≤ C ∧ Inside C S ∧ ∀ g, ∃ g', (g, g') ∈ C
def St_lie : Prop := ForStrong fun G G' Γ γ γ' S => IsLie G → IsLie G' → Finite Γ → ∃ Φ, Aligned γ γ' S Φ
def St_quot : Prop := ForStrong fun G G' Γ γ γ' S => ∀ O ∈ 𝓝 (1 : G × G'), ∃ (H H' Δ : Cpt) (q : G →ₜ* H) (q' : G' →ₜ* H') (δ : H →ₜ* Δ) (δ' : H' →ₜ* Δ),
  IsLie H ∧ IsLie H' ∧ Finite Δ ∧ Surjective q ∧ Surjective q' ∧ (componentMapKernel q : Set G) ×ˢ (componentMapKernel q' : Set G') ⊆ O ∧ q '' componentMapKernel γ = componentMapKernel δ ∧ q' '' componentMapKernel γ' = componentMapKernel δ' ∧ Strong δ δ' (Relation.Map S q q')
def St_limit : Prop := ForStrong fun _ _ _ γ γ' S => ∃ Φ, Aligned γ γ' S Φ
def St_adjoint : Prop := ForStrong fun G G' _ γ γ' S => ∃ e : G ⧸ IdentityComponentCentre γ ≃ₜ* G' ⧸ IdentityComponentCentre γ', ∀ g, ∃ g', S g g' ∧ e (QuotientGroup.mk g) = QuotientGroup.mk g'
def St_rigid : Prop := ∀ (G Γ : Cpt) (γ : G →ₜ* Γ), Generic Γ → Over γ → (∀ z ∈ componentMapKernel γ, (∀ x ∈ componentMapKernel γ, z * x * z⁻¹ * x⁻¹ ∈ IdentityComponentCentre γ) → z ∈ IdentityComponentCentre γ) ∧
  ∀ a : G ≃ₜ* G, (∀ g, γ (a g) = γ g ∧ IsConj g (a g)) → (∀ g, ∃ y ∈ componentMapKernel γ, a g = y * g * y⁻¹) ∧ ∃ y ∈ componentMapKernel γ, ∀ g, (g ∈ componentMapKernel γ → a g = y * g * y⁻¹) ∧ a g * (y * g * y⁻¹)⁻¹ ∈ IdentityComponentCentre γ
def St_same : Prop := ∀ (ι : Type) (G G' Γ : Cpt) (F : ι → G → Prop) (F' : ι → G' → Prop) (γ : G →ₜ* Γ) (γ' : G' →ₜ* Γ), Generic Γ → Over γ → Over γ' → Alike F F' →
  (∀ f : Γ → ℂ, IsUnitaryRepCharacter f → SameFrobeniusEigenvalues F F' (f ∘ γ) (f ∘ γ')) → Same F F' γ γ'

def ModelComparisonOverNumberField : Prop := ∀ (M M' : Model) (E : Type) [Field E] [NumberField E], ModelCorollaries.Statement.Claims E →
  ∀ (Λ : LanglandsGroupTheory.Labels M.N E) (Λ' : LanglandsGroupTheory.Labels M'.N E), Gives (M.IsFrobeniusPhase Λ) (M'.IsFrobeniusPhase Λ')
def ModelComparisonOverRationals : Prop := ∀ M M' : Model, (∃ γ, M.IsGal γ) ∧ (ModelCorollaries.Statement.Claims ℚ → Gives M.Fr M'.Fr) ∧
  ∀ γ γ', M.IsGal γ → M'.IsGal γ' → ∀ f : GalQ → ℂ, IsUnitaryRepCharacter f → SameFrobeniusEigenvalues M.Fr M'.Fr (f ∘ γ) (f ∘ γ')

end GeneralLinearForms.Unique
