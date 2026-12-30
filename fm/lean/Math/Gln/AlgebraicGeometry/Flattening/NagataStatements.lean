import Gln.AlgebraicGeometry.Flattening.BlowupStatements
import Gln.AlgebraicGeometry.Flattening.NagataCompactification

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory

structure Cpt {S X : Scheme.{u}} (f : X ⟶ S) (V : X.Opens) where
  P : Scheme.{u}
  j : V.toScheme ⟶ P
  g : P ⟶ S
  [op : IsOpenImmersion j]
  [pr : IsProper g]
  [dom : IsSchemeTheoreticallyDominant j]
  w : j ≫ g = V.ι ≫ f

attribute [instance] Cpt.op Cpt.pr Cpt.dom

variable {S X : Scheme.{u}} {f : X ⟶ S} {U₁ U₂ : X.Opens} (c₁ : Cpt f U₁) (c₂ : Cpt f U₂)

noncomputable def gr : (U₁ ⊓ U₂).toScheme ⟶ pullback c₁.g c₂.g :=
  pullback.lift (X.homOfLE inf_le_left ≫ c₁.j) (X.homOfLE inf_le_right ≫ c₂.j)
    (by simp [c₁.w, c₂.w])

noncomputable def p₁ : (gr c₁ c₂).image ⟶ c₁.P := (gr c₁ c₂).imageι ≫ pullback.fst _ _

noncomputable def p₂ : (gr c₁ c₂).image ⟶ c₂.P := (gr c₁ c₂).imageι ≫ pullback.snd _ _

variable (O₁ : c₁.P.Opens) (O₂ : c₂.P.Opens)

structure Apart : Prop where
  k₁ : IsCompact (O₁ : Set c₁.P)
  k₂ : IsCompact (O₂ : Set c₂.P)
  e₁ : c₁.j ⁻¹ᵁ O₁ = U₁.ι ⁻¹ᵁ U₂
  e₂ : c₂.j ⁻¹ᵁ O₂ = U₂.ι ⁻¹ᵁ U₁
  cov : ∀ z, p₁ c₁ c₂ z ∈ O₁ ∨ p₂ c₁ c₂ z ∈ O₂

noncomputable def core : (gr c₁ c₂).image.Opens := p₁ c₁ c₂ ⁻¹ᵁ O₁ ⊓ p₂ c₁ c₂ ⁻¹ᵁ O₂

def Op₁ : Prop := IsOpenImmersion ((core c₁ c₂ O₁ O₂).ι ≫ p₁ c₁ c₂)

def Op₂ : Prop := IsOpenImmersion ((core c₁ c₂ O₁ O₂).ι ≫ p₂ c₁ c₂)

def RowAff : Prop := ∀ (S X : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (f : X ⟶ S)
  [IsSeparated f] [LocallyOfFiniteType f] (V : S.affineOpens) (W : X.affineOpens),
  W.1 ≤ f ⁻¹ᵁ V.1 → Nonempty (Cpt f W.1)

def RowModify : Prop := ∀ (S X : Scheme.{u}) (f : X ⟶ S) (V : X.Opens) (c : Cpt f V)
  (K : c.P.IdealSheafData), FinType K → (K.support : Set c.P) = (Set.range c.j)ᶜ →
  ∃ (d : Cpt f V) (b : d.P ⟶ c.P), IsBlowup K b ∧ d.j ≫ b = c.j ∧ b ≫ c.g = d.g ∧
    b ⁻¹ᵁ c.j.opensRange = d.j.opensRange

def RowExt2 : Prop := ∀ (P W : Scheme.{u}) [CompactSpace P] [QuasiSeparatedSpace P]
  [CompactSpace W] (w : W ⟶ P) [IsOpenImmersion w] (V : P.Opens) (J : W.IdealSheafData),
  IsCompact (V : Set P) → FinType J → (J.support : Set W) = ((w ⁻¹ᵁ V : W.Opens) : Set W)ᶜ →
  ∃ K : P.IdealSheafData, FinType K ∧ (K.support : Set P) = (V : Set P)ᶜ ∧ K.comap w = J

def RowStrict : Prop := ∀ (Y Y' W : Scheme.{u}) (J : Y.IdealSheafData) (b : Y' ⟶ Y) (h : W ⟶ Y),
  IsBlowup J b → (IsOpenImmersion h → IsBlowup (J.comap h) (pullback.fst h b)) ∧
  ∀ U : Y.Opens, (J.support : Set Y) = (U : Set Y)ᶜ →
    IsBlowup (J.comap h) ((overPart h b U).ι.imageι ≫ pullback.fst h b)

def RowGraph : Prop := ∀ (S X : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (f : X ⟶ S)
  [IsSeparated f] [LocallyOfFiniteType f] (U₁ U₂ : X.Opens), IsCompact (U₁ : Set X) →
  IsCompact (U₂ : Set X) → ∀ (c₁ : Cpt f U₁) (c₂ : Cpt f U₂),
  IsOpenImmersion (gr c₁ c₂).toImage ∧ QuasiCompact (gr c₁ c₂) ∧
  ∀ z, (p₁ c₁ c₂ z ∈ Set.range (X.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ c₁.j) ∨
    p₂ c₁ c₂ z ∈ Set.range (X.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ c₂.j) ∨
    (p₁ c₁ c₂ z ∈ Set.range c₁.j ∧ p₂ c₁ c₂ z ∈ Set.range c₂.j)) →
    z ∈ Set.range (gr c₁ c₂).toImage

def RowPersist : Prop := ∀ (S X : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (f : X ⟶ S)
  [IsSeparated f] [LocallyOfFiniteType f] (U₁ U₂ : X.Opens), IsCompact (U₁ : Set X) →
  IsCompact (U₂ : Set X) → ∀ (c₁ : Cpt f U₁) (c₂ : Cpt f U₂)
  (d₁ : Cpt f U₁) (d₂ : Cpt f U₂) (b₁ : d₁.P ⟶ c₁.P) (b₂ : d₂.P ⟶ c₂.P), d₁.j ≫ b₁ = c₁.j →
  d₂.j ≫ b₂ = c₂.j → b₁ ≫ c₁.g = d₁.g → b₂ ≫ c₂.g = d₂.g →
  (∃ γ : (gr d₁ d₂).image ⟶ (gr c₁ c₂).image, γ ≫ p₁ c₁ c₂ = p₁ d₁ d₂ ≫ b₁ ∧
    γ ≫ p₂ c₁ c₂ = p₂ d₁ d₂ ≫ b₂ ∧ (gr d₁ d₂).toImage ≫ γ = (gr c₁ c₂).toImage) ∧
  ∀ O₁ O₂, Apart c₁ c₂ O₁ O₂ → Apart d₁ d₂ (b₁ ⁻¹ᵁ O₁) (b₂ ⁻¹ᵁ O₂)

def RowSep : Prop := ∀ (S X : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (f : X ⟶ S)
  [IsSeparated f] [LocallyOfFiniteType f] (U₁ U₂ : X.Opens), IsCompact (U₁ : Set X) →
  IsCompact (U₂ : Set X) → ∀ (_ : Cpt f U₁) (_ : Cpt f U₂),
  ∃ (d₁ : Cpt f U₁) (d₂ : Cpt f U₂) (Q₁ : d₁.P.Opens) (Q₂ : d₂.P.Opens), Apart d₁ d₂ Q₁ Q₂

def RowOpen1 : Prop := ∀ (S X : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (f : X ⟶ S)
  [IsSeparated f] [LocallyOfFiniteType f] (U₁ U₂ : X.Opens), IsCompact (U₁ : Set X) →
  IsCompact (U₂ : Set X) → ∀ (c₁ : Cpt f U₁) (c₂ : Cpt f U₂) O₁ O₂, Apart c₁ c₂ O₁ O₂ →
  ∃ (d₁ : Cpt f U₁) (d₂ : Cpt f U₂) (Q₁ : d₁.P.Opens) (Q₂ : d₂.P.Opens), Apart d₁ d₂ Q₁ Q₂ ∧
    Op₁ d₁ d₂ Q₁ Q₂

def RowOpen2 : Prop := ∀ (S X : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (f : X ⟶ S)
  [IsSeparated f] [LocallyOfFiniteType f] (U₁ U₂ : X.Opens), IsCompact (U₁ : Set X) →
  IsCompact (U₂ : Set X) → ∀ (c₁ : Cpt f U₁) (c₂ : Cpt f U₂) O₁ O₂, Apart c₁ c₂ O₁ O₂ →
  Op₁ c₁ c₂ O₁ O₂ →
  ∃ (d₁ : Cpt f U₁) (d₂ : Cpt f U₂) (Q₁ : d₁.P.Opens) (Q₂ : d₂.P.Opens), Apart d₁ d₂ Q₁ Q₂ ∧
    Op₁ d₁ d₂ Q₁ Q₂ ∧ Op₂ d₁ d₂ Q₁ Q₂

def RowJoin : Prop := ∀ (S X : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (f : X ⟶ S)
  [IsSeparated f] [LocallyOfFiniteType f] (U₁ U₂ : X.Opens), IsCompact (U₁ : Set X) →
  IsCompact (U₂ : Set X) → ∀ (c₁ : Cpt f U₁) (c₂ : Cpt f U₂) O₁ O₂, Apart c₁ c₂ O₁ O₂ →
  Op₁ c₁ c₂ O₁ O₂ → Op₂ c₁ c₂ O₁ O₂ → ∃ (P : Scheme.{u}) (j : (U₁ ⊔ U₂).toScheme ⟶ P) (g : P ⟶ S),
    IsOpenImmersion j ∧ IsProper g ∧ j ≫ g = (U₁ ⊔ U₂).ι ≫ f

end FlatteningTheory
