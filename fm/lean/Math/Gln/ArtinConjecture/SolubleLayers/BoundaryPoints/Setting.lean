import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.TameDefs
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Criterion
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Defs
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix IsLocalRing PadicHodge
variable {p : ℕ} [Fact p.Prime]

structure IsStep (F F' : LimitField p) : Prop where
  galois : IsGaloisExt F.toSubgroup F'
  degree : F'.toSubgroup.relIndex F = p
  fixed : IsFixedField F'.toSubgroup

structure IsLoc (w : Place p) (loc : Γ p →ₜ* 𝔾 p) : Prop where
  emb : ∃ j : Qb →+* Qp p, ∀ s x, s (j x) = j (toAbsoluteGalois p (loc s) x)
  injective : Function.Injective loc
  range : Set.range loc = w.D

variable (p) in
structure Fields extends R.Setting p where
  Ω : Subgroup (𝔾 p)
  Ω_fixed : IsFixedField Ω
  Ω_galois : IsGaloisExt F.toSubgroup Ω
  Ω_le : ∀ F', Relation.ReflTransGen IsStep F F' → Ω ≤ F'.toSubgroup
  g₀ : 𝔾 p
  g₀_notMem : g₀ ∉ E.E
  g₀_mem : g₀ ∈ Ω
  eps_g₀ : eps p g₀ = -1
  g₀_good : toSetting.IsNontrivialInGamma (g₀ * g₀)
  𝔨 : LimitField p
  𝔨_le : 𝔨 ≤ E.E
  le_𝔨 : F ⊓ E.E ≤ 𝔨
  w : Place p
  w_mem : w ∈ E.P
  loc : Γ p →ₜ* 𝔾 p
  isLoc : IsLoc w loc
  f : ℕ
  three_le : 3 ≤ f
  loc_mem : ∀ s, loc s ∈ 𝔨 ↔ P.Over f s 0
  lubinTate : ∀ s, loc s ∈ K → ∀ x : Qp p, x ^ (p ^ f - 1) = -p → s x = x

namespace Fields
variable (D : Fields p)

@[ext] structure TotallyRealLayer where
  F : LimitField p
  reach : Relation.ReflTransGen IsStep D.F F

def low : D.TotallyRealLayer := ⟨D.F, .refl⟩

namespace TotallyRealLayer
variable {D} (L : D.TotallyRealLayer)

def K : LimitField p := D.K ⊓ L.F

abbrev G : Type := L.K.toSubgroup

theorem le : L.K.toSubgroup ≤ D.K.toSubgroup := inf_le_left

def H (g : 𝔾 p) : Subgroup (PadicHodge.Γ p) := L.K.toSubgroup.comap ((MulAut.conj g).toMonoidHom.comp D.loc.toMonoidHom)

def loc (g : 𝔾 p) (s : PadicHodge.Γ p) : L.G := inK _ (g * D.loc s * g⁻¹)

structure IsReal (η : L.G →* (Qp p)ˣ) : Prop where
  isOpen : IsOpen (η.ker : Set L.G)
  order : ∃ n : ℕ, ∀ g, η g ^ p ^ n = 1
  triv : ∀ g : L.G, ↑g ∈ D.Ω → η g = 1

structure Abelian (L' : D.TotallyRealLayer) : Prop where
  le_F : L'.F ≤ L.F
  comm : ∀ a ∈ L.K, ∀ b ∈ L.K, a * b * a⁻¹ * b⁻¹ ∈ L'.K

theorem K_mono {L L' : D.TotallyRealLayer} (h : L'.F ≤ L.F) : L'.K.toSubgroup ≤ L.K.toSubgroup := fun _ k => ⟨k.1, h k.2⟩

def chars (L' : D.TotallyRealLayer) : Set (L.G →* (Qp p)ˣ) := {η | ∀ g : L.G, ↑g ∈ L'.K → η g = 1}

end TotallyRealLayer
end Fields

structure Rings (D : Fields p) extends R.Family D.toSetting where
  [algO : Algebra O 𝕋]
  [algQ : Algebra O (Qp p)]
  O_injective : Function.Injective (algebraMap O (Qp p))
  O_range : ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧
    Set.range (algebraMap O (Qp p)) = {a | a ∈ E ∧ ‖a‖ ≤ 1}
  axis_O : ∀ a, axis (algebraMap O 𝕋 a) = algebraMap O _ a
  isLocalHom_axis : IsLocalHom axis
  n : ℕ
  wt : MvPowerSeries (Fin n) O →ₐ[O] 𝕋
  wt_finite : wt.Finite
  wt_injective : Function.Injective wt
attribute [instance] Rings.algO Rings.algQ

def Rings.denoms {D : Fields p} (Y : Rings D) : Submonoid Y.𝕋 := .closure {a | Y.origin a ≠ 0 ∧ a ∉ Y.𝔓}

abbrev Rings.Loc {D : Fields p} (Y : Rings D) : Type := Localization Y.denoms

structure Fam (D : Fields p) extends Rings D where
  ρ : MatRep D.GK (ZMod p) toRings.Loc
  isRep : ρ.IsRep 𝕋 D.pR
  pol : Matrix (ZMod p) (ZMod p) toRings.Loc
  isUnit_pol : IsUnit pol
  pol_eq : ∀ g g' : D.GK, (g' : 𝔾 p) = D.g₀ * g * D.g₀⁻¹ → (ρ g)ᵀ * pol * ρ g' = pol
  conj : ∀ γ ∈ D.kF, ∃ P, IsUnit P ∧ ∀ g g' : D.GK, (g' : 𝔾 p) = γ * g * γ⁻¹ → ρ g' * P = P * ρ g
  span : Submodule.span toRings.Loc (ρ '' {g | ↑g ∈ D.Ω}) = ⊤
  line : ∃ ℓ, IsLineMat 1 (ρ (inK _ (D.g₀ * D.g₀))) ℓ 0 0

namespace Fam
variable {D : Fields p} (Y : Fam D) {R : Type} [CommRing R]

abbrev Pt : Type := Y.𝕋 →ₐ[Y.O] Qp p

def x₀ : Y.Pt := { (algebraMap Y.O (Qp p)).comp Y.origin with commutes' := fun a => by simp [ArtinSoluble.R.Family.origin, Y.axis_O] }

def Extends (f : Y.𝕋 →+* R) : Prop := ∀ m : Y.denoms, IsUnit (f m)

open Classical in
def rep (L : D.TotallyRealLayer) (f : Y.𝕋 →+* R) : MatRep L.G (ZMod p) R :=
  if h : Y.Extends f then (Y.ρ.res L.le).map (IsLocalization.lift h) else 1

open Classical in
def polAt (f : Y.𝕋 →+* R) : Matrix (ZMod p) (ZMod p) R := if h : Y.Extends f then Y.pol.map (IsLocalization.lift h) else 1

structure Jet where
  A : Type
  [commRing : CommRing A]
  [isLocalRing : IsLocalRing A]
  [algebra : Algebra (Qp p) A]
  [finite : Module.Finite (Qp p) A]
  r : A →ₐ[Qp p] Qp p
  x : Y.𝕋 →+* A
  x_O : ∀ a : Y.O, x (algebraMap _ _ a) = algebraMap (Qp p) A (algebraMap _ _ a)
  r_x : ∀ a, r (x a) = Y.x₀ a
attribute [instance] Jet.commRing Jet.isLocalRing Jet.algebra Jet.finite

def N : Subgroup (𝔾 p) := (toAbsoluteGalois p).toMonoidHom.ker ⊓ (MonoidHom.ker Y.ρ).map D.K.toSubgroup.subtype

def Regular (y : 𝔾 p) : Prop := ∃ γ ∈ D.K, ∃ h ∈ Y.N, y = γ * (h * D.g₀) * γ⁻¹

structure IsTestPrime (q : Marked p) : Prop where
  std : IsStd D.K q
  frob : ∃ y, Y.Regular y ∧ q.w.IsFrobQ y ∧ q.φ = y * y

def root (q : Marked p) : 𝔾 p := Classical.epsilon fun y => Y.Regular y ∧ q.w.IsFrobQ y ∧ q.φ = y * y

def nu {L : D.TotallyRealLayer} (U : MatRep L.G (ZMod p) R) (P : Matrix (ZMod p) (ZMod p) R) (q : Marked p) :
    Matrix (ZMod p) (ZMod p) R :=
  (1 - U (inK _ q.φ)).adjugateᵀ * P * U (inK _ (D.g₀ * (Y.root q)⁻¹))

end Fam
end ArtinSoluble.D
