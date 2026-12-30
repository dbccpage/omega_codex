import Gln.AnabelianGeometry.PadicSection.RationalPoint.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point
open SectionsAndComplements.FunctionField₂ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.CuspidalExtension (Mx AddedCusp)
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

def cyclotomic (Γ : Subgroup (padicAbsGaloisGroup p)) : Γ →* ℤ_[p]ˣ := padicCyclotomicChar.comp Γ.subtype

def IsHodgeTateOver {Γ : Subgroup (padicAbsGaloisGroup p)} {g : ℕ} {Δ E P E₂ : Type} [Group Δ]
    [TopologicalSpace Δ] [Group E] [TopologicalSpace E] [Group P] [TopologicalSpace P] [Group E₂]
    [TopologicalSpace E₂] {M : Mx (cyclotomic Γ) g 0 Δ E} (U : AddedCusp M (MonoidHom.id E) P E₂)
    (T : Subgroup E) : Prop :=
  ∀ V : Subgroup P, IsOpen (V : Set P) → ∀ φ : V → ℂ_[p], AbsoluteGrothendieck.FreeProPHodgeTateWeights.isContinuousHomToCp p V φ →
    φ ∈ Submodule.span ℂ_[p] {ψ : V → ℂ_[p] | AbsoluteGrothendieck.FreeProPHodgeTateWeights.isContinuousHomToCp p V ψ ∧
      ∃ (k : ℤ) (O : Subgroup E₂), (k = 0 ∨ k = 1) ∧ IsOpen (O : Set E₂) ∧
        ∀ e ∈ O, U.N.π e ∈ T → ∀ (u : V) (y : P), U.N.j y = e * U.N.j u * e⁻¹ → ∃ hy : y ∈ V,
          ψ ⟨y, hy⟩ = AbsoluteGrothendieck.L0.chi p (M.π (U.N.π e)) ^ k * (M.π (U.N.π e) : padicAbsGaloisGroup p) • ψ u}

structure FundamentalGroup {X : Curve p} (B : Constants X) where
  (Δ E : Type)
  [groupΔ : Group Δ] [topologyΔ : TopologicalSpace Δ] [profiniteΔ : Pf Δ]
  [groupE : Group E] [topologyE : TopologicalSpace E] [profiniteE : Pf E]
  g : ℕ
  two_le : 2 ≤ g
  M : Mx (cyclotomic B.Γ) g 0 Δ E
  proj : X.Galois →* E
  continuous : Continuous proj
  surjective : Function.Surjective proj
  ker : proj.ker = proKernel X ∅
  π_proj : ∀ σ, M.π (proj σ) = B.res σ

namespace FundamentalGroup
attribute [instance] groupΔ topologyΔ profiniteΔ groupE topologyE profiniteE
end FundamentalGroup

structure ConfigurationGroup {X : Curve p} {B : Constants X} (G : FundamentalGroup B) where
  (P E₂ : Type)
  [groupP : Group P] [topologyP : TopologicalSpace P] [profiniteP : Pf P]
  [groupE₂ : Group E₂] [topologyE₂ : TopologicalSpace E₂] [profiniteE₂ : Pf E₂]
  U : AddedCusp G.M (MonoidHom.id G.E) P E₂
  isHodgeTateOver : ∀ w, IsPlace X.k w → IsHodgeTateOver U ((decomposition X w).map G.proj)
  fibre : ∀ w, IsPlace X.k w → (∀ γ, ∃ τ : X.Galois, τ • w = w ∧ B.res τ = γ) →
    ∃ Θ : X.Galois →* E₂, Continuous Θ ∧
      Θ.range = ((decomposition X w).map G.proj).comap U.N.π.toMonoidHom ∧
      Θ.ker = proKernel X (X.fibre ⊥ w) ∧ (∀ σ, U.f (Θ σ) = G.proj σ) ∧
      ∃ σ : X.Galois, Inertial w σ ∧ Θ σ ≠ 1

namespace ConfigurationGroup
attribute [instance] groupP topologyP profiniteP groupE₂ topologyE₂ profiniteE₂
end ConfigurationGroup

def ConfigurationStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (B : Constants X), p ≠ 2 → ∃ G : FundamentalGroup B,
    AbsoluteGrothendieck.ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p G.M.π.toMonoidHom Fin.elim0 ∧ Nonempty (ConfigurationGroup G)

def TameLimitStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Γ : Subgroup (padicAbsGaloisGroup p)) (g : ℕ) (Δ E P E₂ : Type) [Group Δ]
    [TopologicalSpace Δ] [Pf Δ] [Group E] [TopologicalSpace E] [Pf E] [Group P] [TopologicalSpace P]
    [Pf P] [Group E₂] [TopologicalSpace E₂] [Pf E₂] (M : Mx (cyclotomic Γ) g 0 Δ E)
    (U : AddedCusp M (MonoidHom.id E) P E₂) (s : Γ →* E), p ≠ 2 → 2 ≤ g → IsOpen (Γ : Set (padicAbsGaloisGroup p)) →
    Continuous s → (∀ σ, M.π (s σ) = σ) →
    (∀ N : Subgroup E, N.Normal → IsOpen (N : Set E) → ∃ (H : Subgroup Γ) (t : H →* E),
      IsOpen (H : Set Γ) ∧ ¬ p ∣ H.index ∧ Continuous t ∧ (∀ σ, M.π (t σ) = σ) ∧
      (∀ σ : H, (s σ)⁻¹ * t σ ∈ N) ∧ IsHodgeTateOver U t.range) →
    IsHodgeTateOver U s.range

def NoNodeStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Γ : Subgroup (padicAbsGaloisGroup p)) (g : ℕ) (Δ E E' : Type) [Group Δ]
    [TopologicalSpace Δ] [Pf Δ] [Group E] [TopologicalSpace E] [Pf E] [Group E']
    [TopologicalSpace E'] [Pf E'] (M : Mx (cyclotomic Γ) g 0 Δ E) (π : E' →* Γ)
    (α β : Fin g → π.ker) (x : Fin 1 → π.ker) (f : E' →* E), p ≠ 2 → 2 ≤ g →
    AbsoluteGrothendieck.MarkedGraphOfGroups.Hyp p π α β x → Continuous f → Function.Surjective f → (∀ e, M.π (f e) = π e) →
    f (x 0) = 1 → AbsoluteGrothendieck.ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p M.π.toMonoidHom Fin.elim0 → AbsoluteGrothendieck.ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x

def CuspImageStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (B : Constants X) (G : FundamentalGroup B) (E' : Type)
    [Group E'] [TopologicalSpace E'] [Pf E'] (π : E' →* B.Γ) (α β : Fin G.g → π.ker)
    (x : Fin 1 → π.ker) (f : E' →* G.E), p ≠ 2 → AbsoluteGrothendieck.MarkedGraphOfGroups.Hyp p π α β x →
    AbsoluteGrothendieck.CrossedProductExtension.IsCurveE p π.ker.subtype π x G.g → Continuous f → Function.Surjective f →
    (∀ e, G.M.π (f e) = π e) → f (x 0) = 1 →
    ∃ w, IsPlace X.k w ∧ ∀ e : E', (∃ y ∈ AbsoluteGrothendieck.ProcyclicUniformWeights.Cyc (x 0), e * x 0 * e⁻¹ = y) →
      f e ∈ (decomposition X w).map G.proj

def InjectivityStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (B : Constants X) (G : FundamentalGroup B)
    (_ : ConfigurationGroup G) (w w' : ValuationSubring X.Ω), p ≠ 2 → IsPlace X.k w →
    IsPlace X.k w' → (∀ γ, ∃ τ : X.Galois, τ • w = w ∧ B.res τ = γ) →
    (decomposition X w).map G.proj = (decomposition X w').map G.proj → w' ∈ X.fibre ⊥ w

end MainClauses.AnabelianReciprocity.PadicSection.Point
