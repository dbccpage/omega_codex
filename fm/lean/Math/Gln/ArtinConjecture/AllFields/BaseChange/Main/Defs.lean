import Gln.ArtinConjecture.AllFields.Monodromy.InitialPoint
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.Defs
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} (S : F.Lev) {Ω ι : Type} [Field Ω]

def Van {A : Type} [Zero A] (η : F.G → A) (w : Place p) : Prop := ∀ g : F.G, ↑g ∈ w.D → η g = 0
def bar (η : F.G → ℤ_[p]) (g : F.G) : ZMod p := PadicInt.toZMod (η g)
def cup (w : Place p) (η η' : F.G → ZMod p) : ZMod p := Dual.pair w AddMonoidHom.mul η η'

variable (F) in
def IsFresh (𝒬 : Set (Place p)) : Prop :=
  ∃ (𝒜 : Set (𝔾 p)) (X : Set (Place p)), IsOpen 𝒜 ∧ (F.G ∩ epsKer p : Set (𝔾 p)) ⊆ closure (𝒜 ∩ epsKer p) ∧ (Place.char '' X).Finite ∧
    ∀ w : Place p, w.IsDeep F.G → w.D ≤ F.G → ∀ φ ∈ 𝒜, w.IsFrob F.G φ → ∀ g ∈ F.G, g • w ∉ X → g • w ∈ 𝒬
variable (F) in
def fresh : Filter (Place p) := .generate {𝒬 | IsFresh F 𝒬}

def HoldsAtLargerLevel (P : ∀ T : F.Lev, S ≤ T → Prop) : Prop := ∀ 𝒬 ∈ fresh F, ∃ (T : F.Lev) (h : S ≤ T), (∀ w ∈ T, w ∉ S → w ∈ 𝒬) ∧ P T h

variable {S} in
def down {T : F.Lev} (h : S ≤ T) : T.Λ →+* S.Λ := (push ℤ_[p] (Lev.lower h)).toRingHom
def norm (h : F' ≤ F) : (S.above h).Λ →+* S.Λ := (push ℤ_[p] (Cl.map (K := F.G) (L := F'.G) h le_rfl)).toRingHom

structure IsPlain (𝔭 : Ideal S.Λ) : Prop where
  prime : 𝔭.IsPrime
  p_mem : (p : S.Λ) ∈ 𝔭
  moves : ∃ g : F.G, F.ε g = 1 ∧ of ℤ_[p] (S.toCl g) - 1 ∉ 𝔭
def Spares (T : F.Lev) (𝔭 : Ideal S.Λ) : Prop := ∀ w ∈ T, w ∉ S → ¬ S.Collides 𝔭 w

def corank (𝔭 : Ideal S.Λ) [𝔭.IsPrime] : ℕ :=
  Module.finrank 𝔭.ResidueField (((MatRep.ofChar (C.universalChar ℤ_[p] F.G S.set)).base 𝔭.ResidueField).SelmerClasses S.Λ S.set (S.set \ E.P))
structure IsSimple (𝔭 : Ideal S.Λ) : Prop extends S.IsZero 𝔭 where
  corank_le : corank S 𝔭 ≤ 1

abbrev comm₂ : Subgroup F.G := ⁅clKer F.G S.set, clKer F.G S.set⁆

structure IsNew (q : Marked p) : Prop where
  deep : q.IsDeep F.G
  one : q.w.D ≤ F.G
  tame : q.w.tame q.τ = 1
  notMem : q.w ∉ S

structure IsPair (h : F.G) (q q' : Marked p) (η : F.G → ℤ_[p]) : Prop where
  mem : h ∈ comm₂ S
  fst : IsNew S q
  snd : IsNew (S.add q.w) q'
  frob : (q.φ * h)⁻¹ * q'.φ ∈ ramKer F.G S.set
  hom : η ∈ ((S.add q.w).add q'.w).homs ℤ_[p]
  van : ∀ w ∈ S, Van η w
  tau : ∀ g : F.G, ↑g = q.τ → η g = 1
  tau' : ∀ g : F.G, ↑g = q'.τ → η g = -1

structure IsJet (f : ι → F.G → ℤ_[p]) : Prop where
  cont : ∀ i, Continuous (f i)
  level : ∀ i g g', S.toCl g = S.toCl g' → f i g = f i g'
  indep : LinearIndependent (ZMod p) fun i => bar (f i)
  stable : ∀ i y, (fun g => bar (f i) (y * g)) ∈ Submodule.span (ZMod p) (Set.range fun i => bar (f i))

def jet (x : S.Λ →+* Ω) (f : ι → F.G → ℤ_[p]) (η : F.G → ℤ_[p]) : ι → Ω := fun i => x (S.zetaMul (f i * η))

structure IsForm (x : S.Λ →+* Ω) (f : ι → F.G → ℤ_[p]) (ω : F.G → ι → Ω) : Prop where
  add : ∀ h ∈ comm₂ S, ∀ h' ∈ comm₂ S, ω (h * h') = ω h + ω h'
  span : Submodule.span Ω (ω '' comm₂ S) = ⊤
  scale : ∃ β : Ω, (∀ k > 0, β ^ p ^ k ≠ β) ∧ ∀ h ∈ comm₂ S, ∃ h' ∈ comm₂ S, ω h' = β • ω h
  level : ∀ (T : F.Lev) (hT : S ≤ T), Spares S T (RingHom.ker x) → ∃ M : (ι → Ω) ≃ₗ[Ω] ι → Ω,
    (∀ η ∈ S.homs ℤ_[p], jet T (x.comp (down hT)) f η = M (jet S x f η)) ∧
    ∀ h q q' η, IsPair S h q q' η → q.w ∈ T → q'.w ∈ T → jet T (x.comp (down hT)) f η = M (ω h)

def SmoothOn (𝔭 : Ideal S.Λ) (𝓔 : Set (F.G → ℤ_[p])) : Prop :=
  ∀ a b c : S.Λ, (∀ η ∈ 𝓔, ∃ n : ℤ, a * S.zetaMul η + b * S.zetaMul (F.dε * η) + c * n ∈ 𝔭) → a ∈ 𝔭 ∧ b ∈ 𝔭

def arcIdeal (φ : F.G → ℤ_[p]) : Ideal S.Λ := Ideal.span {(p : S.Λ)} ⊔ augIdeal ℤ_[p] (S.toCl '' {g | φ g = 0})

structure HasBoundedZetaOrder (φ : F.G → ℤ_[p]) : Prop where
  hom : φ ∈ S.homs ℤ_[p]
  onto : bar φ ≠ 0
  notMem : S.zeta ∉ arcIdeal S φ
  le : S.J ℤ_[p] ≤ arcIdeal S φ ⊔ augIdeal ℤ_[p] Set.univ ^ 2 * Ideal.span {S.zeta}

def OnLine (a l : F.G → ZMod p) (w : Place p) : Prop := (w ∈ E.P → cup w a l = 0) ∧ (w ∉ E.P → ∃ c : ZMod p, Van (a - c • l) w)

structure Lines (ψ φ₀ : F.G → ℤ_[p]) : Prop where
  hom : ψ ∈ S.homs ℤ_[p]
  hom₀ : φ₀ ∈ S.homs ℤ_[p]
  moves : ∃ g, F.ε g = 1 ∧ bar ψ g ≠ 0
  split : ∀ w ∈ S, Van (bar ψ) w → Van ψ w ∧ ¬ Van (bar φ₀) w
  line : ∀ a ∈ S.homs (ZMod p), (∀ w ∈ S, Van (bar ψ) w → OnLine a (bar φ₀) w) → (∀ w ∈ S, ¬ Van (bar ψ) w → OnLine a (bar ψ) w) →
    ∃ c : ZMod p, a = c • bar ψ

structure IsLayer (ψ : F.G → ℤ_[p]) (n : ℕ) (ψ' : F'.G → ℤ_[p]) : Prop where
  le : F' ≤ F
  mem_iff : ∀ g : F.G, ↑g ∈ F'.G ↔ (p : ℤ_[p]) ^ n ∣ ψ g
  eq : ∀ g, (p : ℤ_[p]) ^ n * ψ' g = ψ (Fld.res le g)

structure IsTwin (ψ ξ : F.G → ℤ_[p]) : Prop where
  hom : ψ ∈ S.homs ℤ_[p]
  hom' : ξ ∈ S.homs ℤ_[p]
  split : ∀ w ∈ S, Van ψ w → Van ξ w
  shallow : ∀ w ∈ S, Van ψ w ∨ w ∈ pPlaces p ∨ w.IsDeep F.G
  onto : ∀ w ∈ S, ¬ Van ψ w → ∀ a b, ∃ g : F.G, ↑g ∈ w.D ∧ ψ g = a ∧ ξ g = b
  witness : ∀ w ∈ pPlaces p, ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0 ∧ ψ g = 0 ∧ ξ g = 0
  v₀ : ∃ w ∈ S, w.IsDeep F.G ∧ ¬ Van ψ w

structure IsTowers (ψ ξ : F.G → ℤ_[p]) : Prop extends IsTwin S ψ ξ where
  lines : ∃ φ₀, Lines S ψ φ₀
  generate : ∀ (P : Type) [Group P] (f : F.G →* P), IsPGroup p P → IsOpen (f.ker : Set F.G) → (∀ g ∈ inertiaOff F.G S.set, f g = 1) →
    (∀ w ∈ S, w.IsDeep F.G → Van ψ w → ∀ g : F.G, ↑g ∈ w.D → f g = 1) → ∀ g, F.ε g = 1 → ψ g = 0 → ξ g = 0 → f g = 1

structure IsTowerLink (ψ ξ : F.G → ℤ_[p]) (𝔭 : Ideal S.Λ) : Prop extends S.IsLink 𝔭 where
  transverse : S.zetaMul ψ ∉ 𝔭
  det : S.zetaMul ψ * S.zetaMul (F.dε * ξ) - S.zetaMul ξ * S.zetaMul (F.dε * ψ) ∉ 𝔭
  pairs : SmoothOn S 𝔭 {η | ∃ (S₀ : F.Lev) (h : _) (q q' : _), S₀ ≤ S ∧ IsTowers S₀ ψ ξ ∧ (∀ w ∈ S, w ∉ S₀ → Van ψ w) ∧
    q.w ∈ S ∧ q'.w ∈ S ∧ IsPair S₀ h q q' η}

structure IsTowerLayer (ψ ξ : F.G → ℤ_[p]) : Prop extends IsTwin S ψ ξ where
  large : S.Large
  span : ∀ η ∈ S.homs (ZMod p), (∀ w ∈ S, ∃ a b : ZMod p, Van (η - a • bar ψ - b • bar ξ) w) → ∃ a b : ZMod p, η = a • bar ψ + b • bar ξ
  indep : ∀ a ∈ S.U, (∀ v, IsOfFinOrder (S.proj v a) ∨ v.1.place.IsDeep F.G ∧ ¬ Van ψ v.1.place) → IsOfFinOrder a

structure IsTowerLayerLink (ψ : F.G → ℤ_[p]) (𝔭 : Ideal S.Λ) : Prop extends S.IsLink 𝔭 where
  transverse : S.zetaMul ψ ∉ 𝔭
  rank : SmoothOn S 𝔭 {η ∈ S.homs ℤ_[p] | ∀ w ∈ S, Van ψ w ∨ Van η w}

end ArtinAllFields.BaseChange₃
