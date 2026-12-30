import Gln.ArtinConjecture.AllFields.EveryField.Operators.SiteDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ZetaDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.EndDefs
noncomputable section
open scoped Classical
open Matrix NumberField
namespace ArtinAllFields.EF.Op.KernelFaceDefs
open Ch ArtinAllFields.Cx
open Kron (Site IsTest IsDist)
variable {K : Type} {p a b N : ℕ} [Fact p.Prime] {A B : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] [CommRing B] (X : Side p K) (S : Set (Pl K))
  (χ : Kˣ →* A)

variable (a b K) in
abbrev LeviMatrix₄ : Type := Mat K a a × Mat K b b
variable (a b K A) in
abbrev LeviKernel₂ : Type := List (Kx a a K × Kx b b K) → Set (LeviMatrix₄ K a b) → A
variable (a b K) in
abbrev Rad : Type := Matrix (Fin a) (Fin b) (Af K)

variable (a b K) in
def std : CoordSubspace K (a + b) := LinearMap.ker (LinearMap.funLeft K K (Fin.natAdd a))

def pr₁ : CoordSubspace K (a + b) →o CoordSubspace K a := ⟨fun F => (F ⊓ std K a b).map (LinearMap.funLeft K K (Fin.castAdd b)), fun _ _ h => Submodule.map_mono (inf_le_inf_right _ h)⟩
def pr₂ : CoordSubspace K (a + b) →o CoordSubspace K b := ⟨Submodule.map (LinearMap.funLeft K K (Fin.natAdd a)), fun _ _ => Submodule.map_mono⟩

def parts (g : GL (Fin (a + b)) B) : Matrix (Fin a) (Fin b) B × GL (Fin a) B × GL (Fin b) B := Classical.epsilon fun x => g = Op.rad x.1 * Op.levi x.2

def frame (g : GeneralLinearOver K (a + b)) : GeneralLinearOver K a × GeneralLinearOver K b := (parts (toPar (std K a b) g)).2

def faceLeviKernelPair (v : Kx (a + b) (a + b) K) : Kx a a K × Kx b b K :=
  (v.map (fun g => ((frame g.1).1, (frame g.2).1)) (pr₁.prodMap pr₁), v.map (fun g => ((frame g.1).2, (frame g.2).2)) (pr₂.prodMap pr₂))

variable (a b) in
def parSite : Site (Kx (a + b) (a + b) K) (Mat K (a + b) (a + b)) A :=
  { zetaSite (a + b) X S χ with
    allowed := (Shares · (std K a b, std K a b))
    sym := (fun γ => (Vx.map (γ * ·) ((CoordSubspace.move γ.1).prodMap (CoordSubspace.move γ.2)), X.mvMat γ, X.orientationGenerator A (X.emb γ.1) (X.emb γ.2) * χ (γ.1.det / γ.2.det))) ''
      (par (std K a b) : Set (GeneralLinearOver K (a + b))) ×ˢ (par (std K a b) : Set (GeneralLinearOver K (a + b))) }

def blockMat (y : LeviMatrix₄ K a b) (z : Rad K a b) : Mat K (a + b) (a + b) := tri y (idem X.Pᶜ • z) + (tri 0 (idem X.P • z))ᵀ

def prodKer (c₁ : Ker a a K A) (c₂ : Ker b b K A) : LeviKernel₂ K a b A :=
  cup (dimX K b) (fun s => integ (c₁ (s.map Prod.fst))) fun s U y => c₂ (s.map Prod.snd) {y' | (y, y') ∈ U}

def dilate (z : (Af K)ˣ) (y : Mat K N N) : Mat K N N := (mix X.P (z⁻¹, z)).val • y

def cenKer (κ : Set ((Af K)ˣ × (Af K)ˣ) → A) (cL : LeviKernel₂ K a b A) : LeviKernel₂ K a b A := fun s U =>
  integ κ fun z => (eps p X.P A (z.1 ^ (a * a) * z.2 ^ (b * b))⁻¹ : A) * cL s (Prod.map (dilate X z.1) (dilate X z.2) ⁻¹' U)

variable (p) in
def IsCen (κ : Set ((Af K)ˣ × (Af K)ˣ) → A) : Prop := ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T2Space Z) (ι : Z → (Af K)ˣ × (Af K)ˣ)
  (m : Set Z → A), Continuous ι ∧ (∀ z, part (wild p K)ᶜ (ι z).1 = 1 ∧ part (wild p K)ᶜ (ι z).2 = 1) ∧ IsDist .univ m ∧ κ = fun U => m (ι ⁻¹' U)

def mass (r : A) (U : Set ((Af K)ˣ × (Af K)ˣ)) : A := if 1 ∈ U then r else 0

variable (T : List (GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b)) → LeviMatrix₄ K a b → Set (Rad K a b) → A)

def alongRad (s : List (GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b))) (U : Set (Mat K (a + b) (a + b))) (y : LeviMatrix₄ K a b) : A := T s y (blockMat X y ⁻¹' U)

def dir (d : Dir K a b) : Matrix (Fin a) (Fin b) K := single d.1 d.2.1 (integralBasis K d.2.2)

structure IsRadTrace : Prop where
  deg : ∀ s, s.length ≠ 2 * (Cx.deg K * a * b) + 1 → T s = 0
  dist : ∀ s y, IsDist .univ (T s y)
  smooth : ∀ s V, IsTest .univ V → IsLocallyConstant (T s · V)
  closed : ∀ s y V, IsTest .univ V → cob (T · y V) s = 0
  tame : ∀ s y V z, IsTest .univ V → idem (wild p K) • z = 0 → T s y ((z + ·) '' V) = T s (idem (wild p K) • y) V
  eqv : ∀ γ ∈ par (std K a b), ∀ δ ∈ par (std K a b), ∀ s y U, IsTest .univ U →
    let g := (parts γ).2
    let h := (parts δ).2
    X.orientationGenerator A (X.emb γ) (X.emb δ) * alongRad X T (s.map ((γ, δ) * ·)) (X.mvMat (γ, δ) '' U) (X.mvMat (g.1, h.1) y.1, X.mvMat (g.2, h.2) y.2) =
      X.orientationGenerator A (X.emb g.1) (X.emb h.1) * X.orientationGenerator A (X.emb g.2) (X.emb h.2) * alongRad X T s U y
  period : cube (T · 1 {z | ∀ i j, z i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K}) (fun I : Set (Dir K a b) => (Op.rad (∑ d with d ∈ I, dir d), 1)) = 1

def inflKer (cL : LeviKernel₂ K a b A) : Ker (a + b) (a + b) K A :=
  cup (2 * (deg K * a * b)) (fun s => integ (cL (s.map faceLeviKernelPair))) fun s => alongRad X T (s.map Vx.g)

structure _root_.ArtinAllFields.EF.Op.IsFace (κ : Set ((Af K)ˣ × (Af K)ˣ) → A) (c : Ker (a + b) (a + b) K A) (c₁ : Ker a a K A) (c₂ : Ker b b K A) : Prop where
  cen : IsCen p κ
  exact : ∃ T, IsRadTrace X T ∧ (parSite a b X S χ).IsExact (c - inflKer X T (cenKer X κ (prodKer c₁ c₂)))

end ArtinAllFields.EF.Op.KernelFaceDefs
