import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.ShapeStatement

open NumberField Filter Topology RamanujanSelberg Matrix MeasureTheory Function

set_option linter.unusedVariables false
noncomputable section
namespace GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness
open Shape

section
variable {ι G G' Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [Group Γ] [TopologicalSpace Γ] {d : ℕ}

def tr (ρ : UnitaryRep G d) (g : G) : ℂ := (ρ g).1.trace
def IsUnitaryCharacter₃ (f : G → ℂ) : Prop := ∃ (d : ℕ) (ρ : UnitaryRep G d), tr ρ = f
def IsCharacterOn₄ (H : Subgroup G) (f : G → ℂ) : Prop := IsUnitaryCharacter₃ fun h : H => f h
def IrrOn (s : Set G) (ρ : UnitaryRep G d) : Prop := 0 < d ∧ ∀ M : Matrix (Fin d) (Fin d) ℂ, (∀ g ∈ s, Commute M (ρ g).1) → ∃ c : ℂ, M = c • 1
def Twin (R : G → G' → Prop) (f : G → ℂ) (f' : G' → ℂ) : Prop := ∀ g g', R g g' → f g = f' g'

structure Half (R : G → G' → Prop) : Prop where
  total : ∀ g, ∃ g', R g g'
  conj : ∀ g g' h, R g g' → R (h * g * h⁻¹) g'
  pow : ∀ g g' (k : ℕ), R g g' → R (g ^ k) (g' ^ k)
  twin : ∀ f, IsUnitaryCharacter₃ f → ∃ f', IsUnitaryCharacter₃ f' ∧ Twin R f f'
def Match (R : G → G' → Prop) : Prop := Half R ∧ Half (flip R)

structure Classes (R : G → G' → Prop) : Prop where
  closed : IsClosed {p : G × G' | R p.1 p.2}
  classes : ∀ g g' h h', R g g' → R h h' → (IsConj g h ↔ IsConj g' h')
  irr : ∀ (d e : ℕ) (ρ : UnitaryRep G d) (ρ' : UnitaryRep G' e), Twin R (tr ρ) (tr ρ') → d = e ∧ (IrrOn Set.univ ρ ↔ IrrOn Set.univ ρ')
  haar : ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G'] (μ : Measure G) (μ' : Measure G') [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] f f', Continuous f → Continuous f' → Twin R f f' → ∫ g, f g ∂μ = ∫ g, f' g ∂μ'
  abelian : ∃ e : TopologicalAbelianization G ≃ₜ* TopologicalAbelianization G', ∀ g g', R g g' → e (QuotientGroup.mk g) = QuotientGroup.mk g'

variable (G) in
def NoSmallSubgroups : Prop := ∃ V ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ V → H = ⊥

variable (F : ι → G → Prop) (F' : ι → G' → Prop)
def FTwin (f : G → ℂ) (f' : G' → ℂ) : Prop := ∀ᶠ v in cofinite, ∀ u u', F v u → F' v u' → ∀ k : ℕ, f (u ^ k) = f' (u' ^ k)
def Rel (g : G) (g' : G') : Prop := ∀ f f', IsUnitaryCharacter₃ f → IsUnitaryCharacter₃ f' → FTwin F F' f f' → ∀ k : ℕ, f (g ^ k) = f' (g' ^ k)
def Keeps (R : G → G' → Prop) : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H], NoSmallSubgroups H → ∀ π : G' →ₜ* H,
  ∀ᶠ v in cofinite, ∀ u u' g', F v u → F' v u' → R u g' → ∃ y, π g' = π (y * u' * y⁻¹)
def SameClasses : Prop := Match (Rel F F') ∧ Classes (Rel F F') ∧ Keeps F F' (Rel F F')
def down (N : Subgroup G) (v : ι) (a : G ⧸ N) : Prop := ∃ u, F v u ∧ QuotientGroup.mk u = a

variable (γ : G →ₜ* Γ) (γ' : G' →ₜ* Γ)
abbrev kr : Subgroup G := γ.toMonoidHom.ker
abbrev pre (U : Subgroup Γ) : Subgroup G := U.comap γ.toMonoidHom
def Over : Prop := Surjective γ ∧ IsConnected (kr γ : Set G)
abbrev Cen : Subgroup G := kr γ ⊓ Subgroup.centralizer (kr γ)

structure Side (S : G → G' → Prop) : Prop where
  closed : IsClosed {p : G × G' | S p.1 p.2}
  same : ∀ g g', S g g' → γ g = γ' g'
  total : ∀ g, ∃ g', S g g'
  conj : ∀ g g' h h', S g g' → γ h = γ' h' → S (h * g * h⁻¹) (h' * g' * h'⁻¹)
  pow : ∀ g g' (k : ℕ), S g g' → S (g ^ k) (g' ^ k)
  twin : ∀ U : Subgroup Γ, IsOpen (U : Set Γ) → ∀ f, IsCharacterOn₄ (pre γ U) f → ∃ f', IsCharacterOn₄ (pre γ' U) f' ∧ ∀ g g', S g g' → γ g ∈ U → f g = f' g'
def Strong (S : G → G' → Prop) : Prop := Over γ ∧ Over γ' ∧ Side γ γ' S ∧ Side γ' γ (flip S)
def Inside (C : Subgroup (G × G')) (S : G → G' → Prop) : Prop := ∀ p ∈ C, S p.1 p.2
def Graph (S : G → G' → Prop) (Φ : Subgroup (G × G')) : Prop :=
  Inside Φ S ∧ ∃ φ : kr γ ≃ₜ* kr γ', ∀ p, p ∈ Φ ↔ ∃ x : kr γ, p = (x.1, (φ x).1)
def Aligned (S : G → G' → Prop) (Φ : Subgroup (G × G')) : Prop := Graph γ γ' S Φ ∧ ∀ g, ∃ C, Φ ≤ C ∧ Inside C S ∧ ∃ g', (g, g') ∈ C
def Adapted (N : Subgroup G) (N' : Subgroup G') [N.Normal] [N'.Normal] (e : G ⧸ N ≃ₜ* G' ⧸ N') : Prop :=
  (∀ g g', e (QuotientGroup.mk g) = QuotientGroup.mk g' → γ g = γ' g') ∧ Keeps (down F N) (down F' N') (e · = ·)

structure Same : Prop where
  classes : SameClasses F F'
  aligned : ∃ S Φ, (∀ g g', S g g' → Rel F F' g g') ∧ Strong γ γ' S ∧ Aligned γ γ' S Φ
  images : ∀ (d : ℕ) (ρ : UnitaryRep G d) (ρ' : UnitaryRep G' d), FTwin F F' (tr ρ) (tr ρ') → ∀ σ : Γ,
    ∃ B, (fun g => B * ρ g * B⁻¹) '' (pre γ (.zpowers σ) : Set G) = ρ' '' (pre γ' (.zpowers σ) : Set G')
  adjoint : ∃ e, Adapted F F' γ γ' (Cen γ) (Cen γ') e ∧ ∀ e', Adapted F F' γ γ' (Cen γ) (Cen γ') e' →
    ∃ y ∈ kr γ, ∀ g, e' (QuotientGroup.mk g) = e (QuotientGroup.mk (y * g * y⁻¹))

section
variable (G)
abbrev IdentityComponentCenter : Subgroup G := .connectedComponentOfOne G ⊓ .centralizer (Subgroup.connectedComponentOfOne G : Set G)
abbrev Der : Subgroup G := ⁅Subgroup.connectedComponentOfOne G, Subgroup.connectedComponentOfOne G⁆.topologicalClosure
def Mx : Set (Subgroup G) := {m | Maximal (fun N : Subgroup G => IsClosed (N : Set G) ∧ N < Der G ∧ ⁅Der G, N⁆ ≤ N) m}
def Flat : Subgroup G := IdentityComponentCenter G ⊓ Der G ⊓ ⨅ m ∈ Mx G, ⁅Der G, m⁆.topologicalClosure
def TateLifts : Prop := ∀ (H : Subgroup G) (d : ℕ) (f : H →ₜ* ComplexUnitaryGroup₂ d ⧸ Subgroup.center _), IsOpen (H : Set G) → ∃ ρ : UnitaryRep H d, ∀ h, QuotientGroup.mk (ρ h) = f h
end

def Isogenous : Prop :=
  (Flat G = ⊥ ↔ Flat G' = ⊥) ∧ ∃ (_ : (Flat G).Normal) (_ : (Flat G').Normal) (e : G ⧸ Flat G ≃ₜ* G' ⧸ Flat G'), Adapted F F' γ γ' _ _ e ∧
    ∀ e', Adapted F F' γ γ' (Flat G) (Flat G') e' → ∃ y ∈ kr γ, ∀ g, e' (QuotientGroup.mk g) = e (QuotientGroup.mk (y * g * y⁻¹))

def Primitive (ρ : UnitaryRep G d) : Prop := ∀ s : Finset (Submodule ℂ (Fin d → ℂ)), sSupIndep (s : Set (Submodule ℂ (Fin d → ℂ))) → s.sup id = ⊤ →
  (∀ g, ∀ V ∈ s, V.map (toLin' (ρ g).1) ∈ s) → ⊤ ∈ s
def LowRank (n : ℕ) : Prop := ∀ l : ℕ, l.Prime → l ^ 2 ∣ n → n < 2 * l ^ 3
def SameImage (ρ : UnitaryRep G d) (ρ' : UnitaryRep G' d) : Prop := ∃ B, (Set.range fun g => (γ g, B * ρ g * B⁻¹)) = (Set.range fun g' => (γ' g', ρ' g')) ∧
  ∀ᶠ v in cofinite, ∀ u u', F v u → F' v u' → ∃ y, B * ρ u * B⁻¹ = ρ' (y * u' * y⁻¹)
def Canonical : Prop := ∀ (d : ℕ) (ρ : UnitaryRep G d), (IrrOn Set.univ ρ → Squarefree d → Flat G ≤ kr ρ) ∧
  (Flat G ≤ kr ρ ∨ IrrOn Set.univ ρ ∧ (Primitive ρ ∨ LowRank d) → ∀ ρ' : UnitaryRep G' d, FTwin F F' (tr ρ) (tr ρ') → SameImage F F' γ γ' ρ ρ')
end

section
variable {L : Langlands} (s : Splitting L) {K : Type} [Field K] [NumberField K] (ε : K →+* Qbar)
def into : s.G →ₜ* L.Z := (s.f.symm : Multiplicative ℝ × s.G →ₜ* L.Z).comp (ContinuousMonoidHom.inr _ _)
def gal : s.G →ₜ* (Qbar ≃ₐ[ℚ] Qbar) := L.gal.comp (into s)
def Fr (v : Pl K) (x : s.G) : Prop := ∃ u, Frob L ε v u ∧ (s.f u).2 = x
abbrev IsFrobeniusOverRat : Pl ℚ → s.G → Prop := Fr s (algebraMap ℚ Qbar)
end

variable (K : Type) [Field K] [NumberField K]
structure IsModel (L : Langlands) : Prop where
  shape : Shape.Shape L
  bijection (ε : K →+* Qbar) : L.Bijection ε
  finite (ε : K →+* Qbar) (p : ℕ) [Fact p.Prime] (v P) : L.IsPlace ε p v → L.AtPrime ε p v P
  infinite (P : Isobaric K) : L.AtInfinity P

structure Free : Prop where
  same (L L' : Langlands) (s : Splitting L) (s' : Splitting L') : IsModel ℚ L → IsModel ℚ L' → Same (IsFrobeniusOverRat s) (IsFrobeniusOverRat s') (gal s) (gal s')
  isogenous (L L' : Langlands) (s : Splitting L) (s' : Splitting L') : IsModel ℚ L → IsModel ℚ L' → Isogenous (IsFrobeniusOverRat s) (IsFrobeniusOverRat s') (gal s) (gal s')
  lifts (L : Langlands) (s : Splitting L) : TateLifts L.Z → Flat s.G = ⊥
  isomorphic (L L' : Langlands) (s : Splitting L) (s' : Splitting L') : IsModel ℚ L → IsModel ℚ L' → Flat s.G = ⊥ → ∃ e : L.Z ≃ₜ* L'.Z,
    (∀ z, (s'.f (e z)).1 = (s.f z).1 ∧ L'.gal (e z) = L.gal z ∧ ∀ P, L'.χ (algebraMap ℚ Qbar) P (e z) = L.χ (algebraMap ℚ Qbar) P z) ∧
    Keeps (Frob L (algebraMap ℚ Qbar)) (Frob L' (algebraMap ℚ Qbar)) (e · = ·)
  images (L L' : Langlands) (s : Splitting L) (s' : Splitting L') : IsModel ℚ L → IsModel ℚ L' → Canonical (IsFrobeniusOverRat s) (IsFrobeniusOverRat s') (gal s) (gal s')
  lowRank (n : ℕ) : n ≤ 15 ∨ Squarefree n → LowRank n
  separating (F : Type) [Field F] [NumberField F] : ∃ (π : CuspidalRep F) (z : (F →+* ℂ) → ℂ), π.n = 1 ∧ Injective z ∧ ∀ τ, π.exponents τ = {z τ}

structure OnGood (𝒢 : FieldClass) (K : Type) [Field K] [NumberField K] : Prop where
  classes (L L' : Langlands) (s : Splitting L) (s' : Splitting L') (ε ε' : K →+* Qbar) : IsModel K L → IsModel K L' →
    SameClasses (fun v (x : pre (into s) (L.sub ε)) => Fr s ε v x) fun v (x : pre (into s') (L'.sub ε')) => Fr s' ε' v x

end GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness
