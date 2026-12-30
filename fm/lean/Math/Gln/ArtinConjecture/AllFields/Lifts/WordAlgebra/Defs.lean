import Gln.ArtinConjecture.AllFields.Lifts.WordAlgebra.AlgebraDefs
import Gln.ArtinConjecture.AllFields.Lifts.TamePrimeDefs
import Gln.ArtinConjecture.AllFields.Lifts.WordSequenceDefs
noncomputable section
namespace ArtinAllFields.GaloisLifts.WordAlgebraLifts
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing CyclicPatchedModules Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T V : F.Lev} {N n : ℕ} {O Γ Γ₀ A A' B R R' R₀ α β : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Γ₀] [TopologicalSpace Γ₀] [IsFiniteZpModule p Γ₀] [CommRing A] [CommRing A'] [CommRing B]
  [CommRing R] [CommRing R'] [CommRing R₀] (Pa : Patched E O)

def onH [IsCNL R] (x : A →+* R) (Y : OperatorCalculus.Cx A) : End Y →+* ∀ i, Module.End R ((coh x i).obj Y) := RingHom.pi fun i =>
  { toFun f := ((coh x i).map f).hom
    map_one' := congrArg ModuleCat.Hom.hom ((coh x i).map_id Y)
    map_mul' f g := congrArg ModuleCat.Hom.hom ((coh x i).map_comp g f)
    map_zero' := congrArg ModuleCat.Hom.hom ((coh x i).map_zero Y Y)
    map_add' _ _ := congrArg ModuleCat.Hom.hom (coh x i).map_add }

def Mod.of [IsCNL R] (x : A →+* R) {Y : OperatorCalculus.Cx A} (Z : α → End Y) (T : β → End Y) : Mod R α β :=
  ⟨fun i => (coh x i).obj Y, fun a => onH x Y (Z a), fun b => onH x Y (T b)⟩

variable (S) in
abbrev HeckeCoefficientIndex₂ : Type := {w : Place p // w ∉ S} × ℕ

section
variable (δ : S.Tor N →ₜ* Γ)

abbrev hk (𝒮 : Set (S.Fam N)) (t : HeckeCoefficientIndex₂ S) : End ((Pa.ch δ).Y 𝒮) := (Pa.ch δ).hecke 𝒮 (F.prime t.1.1) t.2

def wd (𝒮 : Set (S.Fam N)) : FreeMonoid (Letter T O Γ) →* End ((Pa.ch δ).Y 𝒮) := FreeMonoid.lift fun l => End.of ((Pa.ch δ).Z 𝒮 T l.1)

theorem wd_eq (𝒮) (w : FreeMonoid (Letter T O Γ)) : wd Pa δ 𝒮 w = (Pa.ch δ).word 𝒮 (w.toList.map (·.1)) := by
  rw [wd, FreeMonoid.lift_apply, Chains.word, List.map_map]; rfl

variable (T) in
def HeckeCohomologyModule [IsCNL B] (x : Pt O Γ B) : Mod B (Letter T O Γ) (HeckeCoefficientIndex₂ S) := .of x (levelZetaOperators Pa δ T) (hk Pa δ .univ)

def Off (𝒮 : Set (S.Fam N)) (x : Pt O Γ R) : Prop := ∀ I, S.IsFamily I → I ∉ 𝒮 → ∃ b ∈ S.famIdeal O I, IsUnit (x (push O δ b))

variable (p) in
structure IsCharacterCompletedLocalRing [IsCNL R] (x : Pt O Γ R) : Prop where
  etale : PEtale p x
  ff : FFinite p R
  mem : (p : R) ∈ maximalIdeal R

variable (T) in
structure StandingHypotheses₃ [IsCNL B] (x : Pt O Γ B) : Prop where
  imports : Pa.Imports
  tame : Tame Pa
  ample : S.Ample
  le : S ≤ T
  par : IsPar δ
  st : IsCharacterCompletedLocalRing p x
  chart : InChart δ (x.map (residue B))
end

def FlatOver (x : Pt O Γ R) (Δ : Subgroup Γ) (I : Ideal R) : Prop :=
  ∃ f : MonoidAlgebra ℤ Δ →+* R ⧸ I, f.Flat ∧ ∀ t : Δ, f (.single t 1) = Ideal.Quotient.mk I (x (of O t.1))

section
variable {κ : Type} [Field κ]

variable (p κ Γ) in
def centre : Stalk p κ Γ →+* κ := WittVector.constantCoeff.comp (aug (WittVector p κ) Γ).toRingHom

structure IsTay (x : Pt O Γ B) (s : B →+* κ) (g : B →+* Stalk p κ Γ) : Prop where
  res : ∀ a, centre p Γ κ (g a) = s a
  chr : ∀ t, g (x (of O t)) = WittVector.teichmuller p (s (x (of O t))) • of (WittVector p κ) t
end

variable (S) (δ : T.Tor N →ₜ* Γ) (x : Pt O Γ R)

def newDiamondIdeal : Ideal R := .span {r | ∃ w ∈ T, w ∉ S ∧ ∃ g ∈ w.I, ∃ i, r = x (dl O δ w g i) - 1}

def roots (θ : HeckeCoefficientIndex₂ S → R) : Ideal R := .span {r | ∃ t : HeckeCoefficientIndex₂ S, t.1.1 ∈ T ∧ ∃ φ, t.1.1.IsFrob F.G φ ∧
  r = θ t - x ((∏ j, (1 - Polynomial.C (dl O δ t.1.1 φ j) * Polynomial.X)).coeff t.2)}

def Apart : Prop := ∀ w ∈ T, w ∉ S → ∀ φ, w.IsFrob F.G φ → Pairwise fun i j => IsUnit (x (dl O δ w φ i - dl O δ w φ j))

variable {S}

structure Adds (δ₀ : S.Tor N →ₜ* Γ₀) (φ : Γ₀ →ₜ* Γ) : Prop where
  le : S ≤ T
  ample : S.Ample
  par : IsPar δ₀
  comm : δ.comp (S.toTor T N le_rfl) = φ.comp δ₀
  split : ∃ ρ : Γ →ₜ* Γ₀, (∀ t, ρ (φ t) = t) ∧ ∀ w ∈ T, w ∉ S → ∀ g i, ρ (δ (T.emb i (T.loc w g))) = 1

open Classical in
def IsLift (le : S ≤ T) (l : S.LevelClassGroup → Iwasawa O Γ) (l' : T.LevelClassGroup → Iwasawa O Γ) : Prop :=
  ∃ (fr : F.Prime → F.G) (k : S.LevelClassGroup → Iwasawa O Γ), (∀ v ∈ T.primes \ S.primes, v.place.IsFrob F.G (fr v)) ∧ IsLetter k ∧ l' = k ∘ lower le ∧
    l = conv (∏ v ∈ T.primes \ S.primes, ∏ i, (1 - dl O δ v.place (fr v) i • of (Iwasawa O Γ) (S.toCl (fr v)))) k

structure Raised (M₀ : Mod R α (HeckeCoefficientIndex₂ S)) (M : Mod R α (HeckeCoefficientIndex₂ T)) (j : ℤ) (ε₀ : M₀.E) (ε : M.E) (I₀ I : Ideal R) (θ : HeckeCoefficientIndex₂ S → R) : Prop where
  line : M.Line j ε I
  cyc : I ≠ ⊤ → IsCyc T (x.pull δ) I
  eq : I ⊔ newDiamondIdeal S δ x = I₀ ⊔ newDiamondIdeal S δ x ⊔ roots S δ x θ
  zeta : ∀ f (r r' : R), Val ε₀ (M₀.act f) r → Val ε (M.act f) r' → r - r' ∈ I ⊔ newDiamondIdeal S δ x
  hecke : ∀ w h h' k (r : R), Val ε (M.T (⟨w, h⟩, k)) r → θ (⟨w, h'⟩, k) - r ∈ I ⊔ newDiamondIdeal S δ x

end ArtinAllFields.GaloisLifts.WordAlgebraLifts
