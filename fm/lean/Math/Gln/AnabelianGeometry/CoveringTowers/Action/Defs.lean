import Gln.AnabelianGeometry.CoveringTowers.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

section Push

variable (p : ℕ) [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def Carries (e : E) (U U₀ : Subgroup E) : Prop := ∀ x ∈ U, e * x * e⁻¹ ∈ U₀

open Classical in
def move (U U₀ : Subgroup E) (e : E) : Layer U →ₜ* Layer U₀ :=
  if h : Carries e U U₀ then Layer.conjugate e h else 1

def push (U U₀ : Subgroup E) (e : E) : Iwasawa p (Layer U) →ₐ[ℤ_[p]] Iwasawa p (Layer U₀) :=
  Iwasawa.map p (move U U₀ e)

variable {p} in
def IsPower {T : Type} [CommGroup T] [TopologicalSpace T] (m : ℤ_[p]) (x y : T) : Prop :=
  ∀ φ : T →ₜ* Multiplicative ℤ_[p], (φ y).toAdd = m * (φ x).toAdd

end Push

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {X : Level p g k G}

variable (X) in
abbrev lastTerm : Subgroup X.group := derived X.kernel (k - 1)

variable (X) in
structure Gerbe where
  complex (U : Cover X) : Crowell p (Layer U.subgroup)
  IsMap (U U₀ : Cover X) (e : X.group) (φ : (complex U).module → (complex U₀).module) : Prop
  carries : ∀ {U U₀ e φ}, IsMap U U₀ e φ → Carries e U.subgroup U₀.subgroup
  transition : ∀ {U U₀ e φ}, IsMap U U₀ e φ →
    ∃ f : (complex U).Transition (complex U₀) (move U.subgroup U₀.subgroup e), ⇑f.hom = φ
  exists_isMap : ∀ {U U₀ : Cover X} {e}, Carries e U.subgroup U₀.subgroup → ∃ φ, IsMap U U₀ e φ
  isMap_id : ∀ {U : Cover X} {x}, x ∈ U.subgroup → IsMap U U x id
  comp : ∀ {U U₁ U₂ e e' φ φ'}, IsMap U₁ U₂ e' φ' → IsMap U U₁ e φ → IsMap U U₂ (e' * e) (φ' ∘ φ)
  smul : ∀ {U U₀ e φ} (a : Iwasawa p (Layer U₀.subgroup)), Iwasawa.augmentation p _ a = 1 →
    IsMap U U₀ e φ → IsMap U U₀ e fun v => a • φ v
  exists_smul : ∀ {U U₀ e φ φ'}, IsMap U U₀ e φ → IsMap U U₀ e φ' →
    ∃ a : Iwasawa p (Layer U₀.subgroup), Iwasawa.augmentation p _ a = 1 ∧ ∀ v, φ' v = a • φ v
  isClosed : ∀ U, IsClosed {x : X.group × ((complex U).module → (complex U).module) | IsMap U U x.1 x.2}

structure Gerbe.Splitting (𝒢 : Gerbe X) where
  map (U U₀ : Cover X) (e : X.group) : (𝒢.complex U).module → (𝒢.complex U₀).module
  isMap : ∀ {U U₀ : Cover X} {e}, Carries e U.subgroup U₀.subgroup → 𝒢.IsMap U U₀ e (map U U₀ e)
  map_map : ∀ {U U₁ U₂ : Cover X} {e e'}, Carries e' U₁.subgroup U₂.subgroup →
    Carries e U.subgroup U₁.subgroup → ∀ v, map U₁ U₂ e' (map U U₁ e v) = map U U₂ (e' * e) v

end MainClauses.AnabelianReciprocity.Tower.Action
