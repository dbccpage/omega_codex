import Gln.AnabelianGeometry.SectionConjecture.Statement.ConstantReduction

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField Classical Cardinal
open Filter Module NumberField IsDedekindDomain

abbrev Gal (k : Type) [Field k] := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k

section words
variable (k F : Type) [Field k] [Field F] [Algebra k F] (S : Set (ValuationSubring F)) (L : Type) [Field L] [Algebra F L]
def IsUnr : Prop := Nonempty (L ≃ₐ[F] unr k F S)
def geo [Algebra k L] : Subgroup (L ≃ₐ[F] L) := fixingSubgroup _ {x : L | IsAlgebraic k x}
def cuspInertiaGroups [Algebra k L] : Set (Subgroup (L ≃ₐ[F] L)) := (· ⊓ geo k F L) '' cusps S
def NonAb : Prop := ∀ ℓ : ℕ, ℓ.Prime → ∃ (P : Type) (_ : Group P) (_ : Finite P) (t : geo k F (unr k F S) →* P),
  IsPGroup ℓ P ∧ IsLocallyConstant t ∧ ∃ x y, t (x * y) ≠ t (y * x)
end words

class Pf (G : Type) [Group G] [TopologicalSpace G] : Prop extends IsTopologicalGroup G, CompactSpace G, T2Space G, TotallyDisconnectedSpace G

section type
variable {G : Type} [Group G] {g r : ℕ} (a b : Fin g → G) (c : Fin r → G)
def rel : G := (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod * (List.ofFn c).prod
variable [TopologicalSpace G]
def IsType : Prop := rel a b c = 1 ∧ ∀ (P : Type) [Group P] [Finite P] (a' b' : Fin g → P) (c' : Fin r → P), rel a' b' c' = 1 →
  ∃! t : G →* P, IsLocallyConstant t ∧ t ∘ a = a' ∧ t ∘ b = b' ∧ t ∘ c = c'
def cyc [IsTopologicalGroup G] : Set (Subgroup G) := {I | ∃ j u, I = (Subgroup.zpowers (u * c j * u⁻¹)).topologicalClosure}
end type

def RiemannExistenceStatement : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] (g r : ℕ) (s : Fin r → Place k F),
  #k ≤ 𝔠 → IsCurve k F → genus k F = g → Function.Injective s → ∃ (a b : Fin g → FundamentalGroupOutside k F (Set.range fun j => (s j).1)) (c : Fin r → _),
    IsType a b c ∧ ∀ j, (Subgroup.zpowers (c j)).topologicalClosure ∈ cusps {(s j).1}

structure U : Prop where
  galois (k F L : Type) [Field k] [CharZero k] [Field F] [Field L] [Algebra k F] [Algebra F L] (S) : IsUnr k F S L → IsGalois F L
  tower (k F k₁ F₁ L : Type) [Field k] [CharZero k] [Field F] [Field k₁] [Field F₁] [Field L] [Algebra k F] [Algebra k k₁] [Algebra k₁ F₁]
    [Algebra F F₁] [Algebra k F₁] [IsScalarTower k F F₁] [IsScalarTower k k₁ F₁] [Algebra.IsAlgebraic k k₁] [Algebra F L] [Algebra F₁ L]
    [IsScalarTower F F₁ L] (S) : IsUnr k F S L → IsUnr k₁ F₁ {v | v.comap (algebraMap F F₁) ∈ S} L
  off (k F L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field L] [Algebra k F] [Algebra F L] [IsGalois F L] (S) :
    IsCurve k F → (UnramifiedOff k L S ↔ Nonempty (L →ₐ[F] unr k F S))
  map (k F L k' F' L' : Type) [Field k] [CharZero k] [Field F] [Field L] [Field k'] [CharZero k'] [Field F'] [Field L'] [Algebra k F] [Algebra F L]
    [Algebra k' F'] [Algebra F' L'] (S S') (i : F →+* F') : IsUnr k F S L → IsUnr k' F' S' L' →
    (∀ w, IsPlace k' w → w ∉ S' → w.comap i = ⊤ ∨ IsPlace k (w.comap i) ∧ w.comap i ∉ S) →
    ∃ u : L →+* L', u.comp (algebraMap F L) = (algebraMap F' L').comp i

def TrivialOn {E : Type} [Group E] [TopologicalSpace E] (ℓ : ℕ) (Δ U : Subgroup E) (γ : E) : Prop :=
  ∀ (j : ℕ) (χ : ↥(U ⊓ Δ) →* Multiplicative (ZMod (ℓ ^ j))), IsLocallyConstant χ → ∀ x y : ↥(U ⊓ Δ), y.1 = γ * x.1 * γ⁻¹ → χ y = χ x
def InnerOff {E : Type} [Group E] [TopologicalSpace E] (p : ℕ) (Δ : Subgroup E) (γ : E) : Prop :=
  ∃ δ : Δ, ∀ N : Subgroup Δ, N.Normal → IsOpen (N : Set Δ) → ¬ p ∣ N.index → ∀ x y : Δ, y.1 = γ * x.1 * γ⁻¹ → y⁻¹ * (δ * x * δ⁻¹) ∈ N

structure Q : Prop where
  hopf (G H : Type) [Group G] [TopologicalSpace G] [Pf G] [Group H] [TopologicalSpace H] [Pf H] (g r : ℕ) (a b : Fin g → G) (c : Fin r → G)
    (a' b' : Fin g → H) (c' : Fin r → H) (f : G →* H) : IsType a b c → IsType a' b' c' → Continuous f → Function.Surjective f → Function.Injective f
  nonAb (G : Type) [Group G] [TopologicalSpace G] (g r ℓ : ℕ) (a b : Fin g → G) (c : Fin r → G) : IsType a b c → 2 ≤ g → ℓ.Prime →
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (t : G →* P), IsPGroup ℓ P ∧ IsLocallyConstant t ∧ ∃ x y, t (x * y) ≠ t (y * x)
  unram (E : Type) [Group E] [TopologicalSpace E] [Pf E] (Δ : Subgroup E) [Δ.Normal] (g r ℓ : ℕ) (a b : Fin g → Δ) (c : Fin r → Δ) (U : Subgroup E) :
    IsClosed (Δ : Set E) → IsType a b c → ℓ.Prime → IsOpen (U : Set E) → ∃ (U₀ : Subgroup E) (n : ℕ), IsOpen (U₀ : Set E) ∧ Δ ≤ U₀ ∧
      ∀ p > n, p.Prime → ∀ γ ∈ U ⊓ U₀, InnerOff p Δ γ → TrivialOn ℓ Δ U γ

def B : Prop := ∀ (k F L k' F' L' : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field L] [Field k'] [IsAlgClosed k'] [Field F'] [Field L']
  [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k k'] [Algebra k' F'] [Algebra F' L'] [Algebra k' L'] [IsScalarTower k' F' L']
  (S : Set (ValuationSubring F)) (i : F →+* F') (u : L →+* L'), #k' ≤ 𝔠 → IsCurve k F → S.Finite → (∀ v ∈ S, IsPlace k v) → IsConstExt k F k' F' i →
  IsUnr k F S L → IsUnr k' F' {w | IsPlace k' w ∧ w.comap i ∈ S} L' → u.comp (algebraMap F L) = (algebraMap F' L').comp i →
    IsConstExt k L k' L' u ∧ ∃ e : (L' ≃ₐ[F'] L') ≃* (L ≃ₐ[F] L), Continuous e ∧ (∀ σ x, u (e σ x) = σ (u x)) ∧
      Subgroup.map e.toMonoidHom '' cusps {w | IsPlace k' w ∧ w.comap i ∈ S} = cusps S

structure M : Prop where
  nonAb (k F : Type) [Field k] [CharZero k] [Field F] [Algebra k F] : #k ≤ 𝔠 → IsCurve k F → 2 ≤ genus k F → NonAb k F ∅
  centre (k F L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field L] [Algebra k F] [Algebra F L] (η : Place k F) :
    #k ≤ 𝔠 → IsCurve k F → 1 ≤ genus k F → IsUnr k F {η.1} L → Subgroup.center (L ≃ₐ[F] L) = ⊥
  cusp (k F : Type) [Field k] [CharZero k] [Field F] [Algebra k F] (S : Set (ValuationSubring F)) (c c' : ValuationSubring (unr k F S)) :
    #k ≤ 𝔠 → IsCurve k F → S.Finite → (∀ v ∈ S, IsPlace k v) → (∃ x y : geo k F (unr k F S), x * y ≠ y * x) →
    c.comap (algebraMap F _) ∈ S → c'.comap (algebraMap F _) ∈ S → stab F c ⊓ geo k F _ = stab F c' ⊓ geo k F _ → c = c'

def GrothendieckSpecialisation : Prop := ∀ (k F Ω F₁ L Λ F₂ T : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Field F₁] [Algebra Ω F₁] [Field L] [Algebra F₁ L] [Algebra Ω L] [IsScalarTower Ω F₁ L]
  [Field Λ] [IsAlgClosed Λ] [Algebra k Λ] [Field F₂] [Algebra Λ F₂] [Field T] [Algebra F₂ T] [Algebra Λ T] [IsScalarTower Λ F₂ T]
  (i₁ : F →+* F₁) (i₂ : F →+* F₂) (z : Red Ω Λ) (η : Place Ω F₁) (x : Place Λ F₂),
  #Ω ≤ 𝔠 → #Λ ≤ 𝔠 → IsCurve k F → IsConstExt k F Ω F₁ i₁ → IsConstExt k F Λ F₂ i₂ → Arch z.W →
  (∀ a : k, z.Sends (algebraMap k Ω a) (algebraMap k Λ a)) →
  (∀ a b b', i₁ a - algebraMap Ω F₁ b ∈ η.1.nonunits → z.Sends b b' → i₂ a - algebraMap Λ F₂ b' ∈ x.1.nonunits) →
  IsUnr Ω F₁ {η.1} L → IsUnr Λ F₂ {x.1} T →
  ∃ (Z : Red L T) (e : (L ≃ₐ[F₁] L) ≃* (T ≃ₐ[F₂] T)), Z.Over z (algebraMap Ω L) (algebraMap Λ T) ∧
    (∀ a, Z.Sends (algebraMap F₁ L (i₁ a)) (algebraMap F₂ T (i₂ a))) ∧ Continuous e ∧ (∀ σ y y', Z.Sends y y' → Z.Sends (σ y) (e σ y')) ∧
    Subgroup.map e.toMonoidHom '' cusps {η.1} = cusps {x.1} ∧
    ∀ (a₀ : F ≃+* F) (g₀ : Ω ≃+* Ω) (g : L ≃+* L) (h₀ : Λ ≃+* Λ) (h : T ≃+* T),
      (∀ b, g (algebraMap Ω L b) = algebraMap Ω L (g₀ b)) → (∀ b, h (algebraMap Λ T b) = algebraMap Λ T (h₀ b)) →
      (∀ a, g (algebraMap F₁ L (i₁ a)) = algebraMap F₁ L (i₁ (a₀ a))) → (∀ a, h (algebraMap F₂ T (i₂ a)) = algebraMap F₂ T (i₂ (a₀ a))) →
      (∀ b b', z.Sends b b' ↔ z.Sends (g₀ b) (h₀ b')) →
      (∀ a a', h (algebraMap F₂ T a) = algebraMap F₂ T a' → (a ∈ x.1 ↔ a' ∈ x.1)) →
      ∃ δ : L ≃ₐ[F₁] L, (∀ y y', Z.Sends y y' → Z.Sends (δ (g y)) (h y')) ∧
        ∀ σ σ' : L ≃ₐ[F₁] L, (∀ y, σ' (δ (g y)) = δ (g (σ y))) → ∀ y', e σ' (h y') = h (e σ y')

def InertiaActsInnerly : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F], IsCurve K F →
  ∃ A : Finset (AlgebraicClosure K), 0 ∉ A ∧ ∀ (k F' : Type) [Field k] [Algebra K k] [Field F'] [Algebra k F'] (i : F →+* F')
    (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure k) (O : ValuationSubring (AlgebraicClosure k)) (p : ℕ) (x : Place k F')
    (ι : AlgebraicClosure k →ₐ[k] unr k F' {x.1}) (γ : FundamentalGroupOutside k F' {x.1}) (σ : Gal k), IsConstExt K F k F' i → p.Prime → (p : AlgebraicClosure k) ∈ O.nonunits →
    Arch O → (∀ a ∈ A, j a ∈ O ∧ (j a)⁻¹ ∈ O ∧ σ (j a) = j a) → (∀ a ∈ x.1, ∃ b : k, a - algebraMap k F' b ∈ x.1.nonunits) →
    Inertial O σ → (∀ a, γ (ι a) = ι (σ a)) → InnerOff p (geo k F' _) γ

structure IsRes {K k : Type} [Field K] [Field k] [Algebra K k] (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure k) (res : Gal k →ₜ* Gal K) : Prop where
  comm (σ a) : j (res σ a) = σ (j a)
  inj : Function.Injective res

structure D : Prop where
  padic (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : #(v.adicCompletion K) ≤ 𝔠 ∧
    ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra ℚ_[p] (v.adicCompletion K)), FiniteDimensional ℚ_[p] (v.adicCompletion K)
  res (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)) : ∃ res, IsRes j res
  inertia (K : Type) [Field K] [NumberField K] (O : ValuationSubring (AlgebraicClosure K)) : O ≠ ⊤ →
    ∃ (v : HeightOneSpectrum (𝓞 K)) (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)) (O' : ValuationSubring _),
      Arch O' ∧ O'.comap j.toRingHom = O ∧ ∀ σ : Gal K, Inertial O σ → ∃ τ : Gal (v.adicCompletion K), Inertial O' τ ∧ ∀ a, j (σ a) = τ (j a)
  finite (K : Type) [Field K] [NumberField K] (H : Subgroup (Gal K)) (A : Finset (AlgebraicClosure K)) : IsOpen (H : Set (Gal K)) → 0 ∉ A →
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ O : ValuationSubring (AlgebraicClosure K), (p : AlgebraicClosure K) ∈ O.nonunits →
      (∀ a ∈ A, a ∈ O ∧ a⁻¹ ∈ O) ∧ ∀ σ : Gal K, Inertial O σ → σ ∈ H

structure Ext (K : Type) [Field K] where
  E : Type
  [grp : Group E]
  [top : TopologicalSpace E]
  [pf : Pf E]
  pr : E →ₜ* Gal K
  onto : Function.Surjective pr
  cusps : Set (Subgroup E)
  conj (γ : E) : ∀ I ∈ cusps, I.map (MulAut.conj γ).toMonoidHom ∈ cusps
attribute [instance] Ext.grp Ext.top Ext.pf

namespace Ext
variable {K : Type} [Field K] (X : Ext K)
def HasType (g r : ℕ) : Prop := ∃ (a b : Fin g → X.pr.toMonoidHom.ker) (c : Fin r → X.pr.toMonoidHom.ker),
  IsType a b c ∧ X.cusps = Subgroup.map (Subgroup.subtype _) '' cyc c
def Realises {k : Type} [Field k] (res : Gal k →ₜ* Gal K) (F : Type) [Field F] [Algebra k F] (S : Set (ValuationSubring F)) : Prop :=
  IsCurve k F ∧ S.Finite ∧ (∀ v ∈ S, IsPlace k v) ∧ ∃ (ι : AlgebraicClosure k →ₐ[k] unr k F S) (α : FundamentalGroupOutside k F S →ₜ* X.E), Function.Injective α ∧
    (∀ γ, γ ∈ Set.range α ↔ X.pr γ ∈ Set.range res) ∧ (∀ γ σ, (∀ a, γ (ι a) = ι (σ a)) → X.pr (α γ) = res σ) ∧
    X.cusps = Subgroup.map α.toMonoidHom '' cuspInertiaGroups k F S _
def FinRam : Prop := ∀ (ℓ : ℕ) (U : Subgroup X.E), ℓ.Prime → IsOpen (U : Set X.E) → ∀ᶠ p : ℕ in atTop, p.Prime →
  ∀ O : ValuationSubring (AlgebraicClosure K), (p : AlgebraicClosure K) ∈ O.nonunits → ∀ γ ∈ U, Inertial O (X.pr γ) →
    TrivialOn ℓ X.pr.toMonoidHom.ker U γ
end Ext

def LocalToGlobalReciprocityLaw : Prop := ∀ (K : Type) [Field K] [NumberField K] (X : Ext K) (g : ℕ), 2 ≤ g → X.HasType g 1 →
  (∀ (v : HeightOneSpectrum (𝓞 K)) (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)) (res), IsRes j res →
    ∃ (F : Type) (_ : Field F) (_ : Algebra (v.adicCompletion K) F) (S : _), X.Realises res F S) → X.FinRam →
  ∃ (Y : Type) (_ : Field Y) (_ : Algebra K Y) (S : _), X.Realises (.id _) Y S

def MochizukiHomTheorem : Prop := ∀ (K F Y : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Field Y] [Algebra K Y] (S : Set (ValuationSubring Y))
  (ι : AlgebraicClosure K →ₐ[K] unr K F ∅) (ι' : AlgebraicClosure K →ₐ[K] unr K Y S) (α : FundamentalGroupOutside K Y S →ₜ* FundamentalGroupOutside K F ∅),
  IsCurve K F → NonAb K F ∅ → IsCurve K Y → S.Finite → (∀ v ∈ S, IsPlace K v) → Function.Surjective α →
  (∀ γ a b, γ (ι' a) = ι' b → α γ (ι a) = ι b) → ∃ φ : unr K F ∅ →ₐ[K] unr K Y S, ∀ γ x, φ (α γ x) = γ (φ x)

def P : Prop := ∀ (p : ℕ) [Fact p.Prime] (k F : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Field F] [Algebra k F],
  IsCurve k F → NonAb k F ∅ → Fixes k F

section sections
variable {K F : Type} [Field K] [Field F] [Algebra K F] (ι : AlgebraicClosure K →ₐ[K] unr K F ∅) (s : Gal K →ₜ* FundamentalGroupOutside K F ∅)
def IsPoint {k : Type} [Field k] [Algebra K k] (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure k) (res : Gal k →ₜ* Gal K)
    (z : Red (unr K F ∅) (AlgebraicClosure k)) : Prop :=
  (∀ a, z.Sends (ι a) (j a)) ∧ ∀ σ y y', z.Sends y y' → z.Sends (s (res σ) y) (σ y')
structure ExtOf (X : Ext K) (β : X.E →ₜ* FundamentalGroupOutside K F ∅) : Prop where
  type : ∃ g, 2 ≤ g ∧ X.HasType g 1
  onto : Function.Surjective β
  pr (γ a) : β γ (ι a) = ι (X.pr γ a)
  sec : ∃ I ∈ X.cusps, ∀ σ, ∃ γ, β γ = s σ ∧ I.map (MulAut.conj γ).toMonoidHom = I
  loc (k F' : Type) [Field k] [Algebra K k] [Field F'] [Algebra k F'] (i : F →+* F') (j) (res : Gal k →ₜ* Gal K) (z) :
    #k ≤ 𝔠 → IsRes j res → IsConstExt K F k F' i → IsPoint ι s j res z →
      ∃ x : Place k F', (∀ a ∈ x.1, ∃ b : k, a - algebraMap k F' b ∈ x.1.nonunits) ∧ X.Realises res F' {x.1}
end sections

def All (T : ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F], (AlgebraicClosure K →ₐ[K] unr K F ∅) → (Gal K →ₜ* FundamentalGroupOutside K F ∅) → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (ι : AlgebraicClosure K →ₐ[K] unr K F ∅) (s : Gal K →ₜ* FundamentalGroupOutside K F ∅),
    IsCurve K F → 2 ≤ genus K F → (∀ σ a, s σ (ι a) = ι (σ a)) → T K F ι s

def E : Prop := All fun _ _ _ _ _ _ ι s => ∃ X β, ExtOf ι s X β
def SectionHasLocalPoints : Prop := All fun K _ _ _ _ _ ι s => ∀ (v : HeightOneSpectrum (𝓞 K)) (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)) (res),
  IsRes j res → (∃ z, IsPoint ι s j res z) ∧ ∀ w w', IsPlace K w → IsPlace K w' → (∀ σ x, s σ x ∈ w ↔ x ∈ w) → (∀ σ x, s σ x ∈ w' ↔ x ∈ w') → w = w'
def ExtensionFinitelyRamified : Prop := All fun _ _ _ _ _ _ ι s => ∀ X β, ExtOf ι s X β → X.FinRam
def End : Prop := LocalToGlobalReciprocityLaw → MochizukiHomTheorem → E → SectionHasLocalPoints → ExtensionFinitelyRamified → M → Q → D → ConstExt → U → FieldForm

end SectionsAndComplements.FunctionField₂
