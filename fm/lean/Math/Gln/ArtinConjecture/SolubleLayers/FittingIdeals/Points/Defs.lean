import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.Axis
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.Ring
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.LocalCompletionNormal
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
noncomputable section
namespace ArtinSoluble.R
variable {p : ℕ} [Fact p.Prime]

namespace SliceRing
variable {d : ℕ} (X : SliceRing p d) (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

instance pComplete_for_points : PComplete p X.Λ := .of_mem _ X.p_mem_maximalIdeal

@[simps] def reduction [X.Principal] : Reduction (Iwasawa X.Λ G) (Iwasawa X.Λbar G) where
  u := algebraMap X.Λ _ X.u
  π := Iwasawa.mapCoeff G (Ideal.Quotient.mk X.𝔓)
  surj := Iwasawa.mapCoeff_surjective Ideal.Quotient.mk_surjective
  ker a := by
    rw [← RingHom.mem_ker, Iwasawa.ker_mapCoeff _ (IsNoetherian.noetherian _), Ideal.mk_ker, X.span_u,
      Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  reg := (Iwasawa.algebraMap_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero X.u_ne_zero)).1

variable {G} in
abbrev O [X.Principal] (y : PrimeSpectrum (Iwasawa X.Λbar G)) : Type := (X.reduction G).O y

variable {G} [X.Principal] {H : Type} [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] (φ : G →ₜ* H)
  (y : PrimeSpectrum (Iwasawa X.Λbar H))

abbrev inflate : PrimeSpectrum (Iwasawa X.Λbar G) := ⟨y.asIdeal.comap (Iwasawa.push X.Λbar φ), inferInstance⟩

def pushO : X.O (X.inflate φ y) →+* X.O y :=
  (X.reduction G).map _ (X.reduction H) y (Iwasawa.push X.Λ φ).toRingHom (by simp)
    fun a h => by simpa [Iwasawa.push_mapCoeff] using h

@[simp] theorem pushO_algebraMap (a : Iwasawa X.Λ G) :
    X.pushO φ y (algebraMap _ _ a) = algebraMap _ _ (Iwasawa.push X.Λ φ a) := Reduction.map_algebraMap ..
end SliceRing

namespace Setting
variable (D : Setting p) (X : SliceRing p D.d) {G : Type} [CommGroup G] [TopologicalSpace G]

variable (G) in
def θtw : D.W →* (Iwasawa X.Λbar G)ˣ := (Units.map ((algebraMap X.Λbar _).comp X.axis₀).toMonoidHom).comp D.θ₀

def Vtw (π : D.GK →ₜ* G) : MatRep D.GK (ZMod p) (Iwasawa X.Λbar G) :=
  (D.V (D.θtw X G)).twist ((Iwasawa.univChar X.Λbar G).comp π.toMonoidHom)

abbrev VΓ : MatRep D.GK (ZMod p) (Iwasawa X.Λbar D.Γ) := D.Vtw X D.toΓ

abbrev Pt : Type := PrimeSpectrum (Iwasawa X.Λbar D.Γ)

def bracket : D.W × D.Γ →* Iwasawa X.Λbar D.Γ :=
  ((Units.coeHom _).comp (D.θtw X D.Γ)).coprod (Iwasawa.of X.Λbar)

def wt (j : ZMod p) (g : 𝔾 p) : D.W × D.Γ := (D.ξ j g, D.classGroupToMinusQuotient _ (cl D.K (pPlaces p) g))

variable {X} (y : D.Pt X)

def ptKer : Subgroup (D.W × D.Γ) := ((Ideal.Quotient.mk y.asIdeal).toMonoidHom.comp (D.bracket X)).ker

def NoInv (w : Place p) : Prop := ∀ j, ∃ g ∈ w.D, g ∈ D.K1 ∧ D.wt j g ∉ D.ptKer y

structure MemOpenSet : Prop where
  axis : ∃ x : D.W, (x, 1) ∉ D.ptKer y
  prod : ∃ g ∈ D.K1, ∏ j, D.wt j g ∉ D.ptKer y
  noInv : ∀ w ∈ pPlaces p, D.NoInv y w

def Simple (q : D.Probe) : Prop := ∀ j, j ≠ 0 → (D.ξ j q.φ, 1) ∉ D.ptKer y

structure Harmless (w : Place p) : Prop where
  good : D.Good w
  noInv : D.NoInv y w

def IsHarmlessFrobenius (g : 𝔾 p) : Prop := D.IsNontrivialInGamma g ∧ ∀ j, D.wt j (g ^ (2 * p)) ∉ D.ptKer y

def Near {κ : Type} [CommRing κ] (ρ : MatRep D.GK (ZMod p) κ) : Prop :=
  ∃ (θ : D.W →* κˣ) (η : D.GK →* κˣ), ρ = (D.V θ).twist η ∧ (∀ x g, θ x * η g = 1 → (x, D.toΓ g) ∈ D.ptKer y) ∧
    ∃ S, IsPrimeSet D.K S ∧ ∀ g : D.GK, (g : 𝔾 p) ∈ D.Kω → toCl _ S g = 1 → η g = 1

def HasDir (x : D.W) (q : D.Probe) : Prop := ∀ j, j ≠ 0 → ∃ n : ℤ, n ≠ 0 ∧ D.ξ j q.φ = x ^ n

variable (X)

structure Generic (x : D.W) (𝓕 : Filter D.Probe) : Prop where
  neBot : 𝓕.NeBot
  dir : ∀ᶠ q in 𝓕, D.HasDir x q
  split : ∀ L : D.Layer, ∀ᶠ q in 𝓕, q.w.Split D.K L.U
  notMem : ∀ {S}, IsPrimeSet D.K S → ∀ᶠ q in 𝓕, q.w ∉ S
  cl : ∀ {S}, IsPrimeSet D.K S → ∀ᶠ q in 𝓕, toCl _ S q.φK = 1
  detect : ∀ {A κ : Type} [CommRing A] [IsNoetherianRing A] [Field κ] [Algebra A κ] {y : D.Pt X}
    {ρ : MatRep D.GK (ZMod p) κ}, D.MemOpenSet y → D.Near y ρ → ∀ {M : Subgroup (𝔾 p)} (hM : M ≤ D.K.toSubgroup),
    D.Kω.toSubgroup ≤ M → ∀ {S}, IsPrimeSet M S → ∀ {h}, h ∈ (ρ.res hM).cocycles A S →
    h ∉ LinearMap.range (cobd (ρ.res hM).lin) → ∀ᶠ q in 𝓕, ∀ hφ : q.φ ∈ M, h ⟨q.φ, hφ⟩ 0 ≠ 0

structure Cover (n : ℕ) where
  f : Fin n → Iwasawa X.Λbar D.Γ
  dir : Fin n → D.W
  f_ne_zero : ∀ i, f i ≠ 0
  f_mem : ∀ i, f i ∈ IsLocalRing.maximalIdeal _
  inU : ∀ i (y : D.Pt X), f i ∉ y.asIdeal → D.MemOpenSet y
  dir_notMem : ∀ i (y : D.Pt X), f i ∉ y.asIdeal → (dir i, 1) ∉ D.ptKer y
  height : ∀ y : D.Pt X, (∀ i, f i ∈ y.asIdeal) → n ≤ y.asIdeal.height
end Setting
end ArtinSoluble.R
