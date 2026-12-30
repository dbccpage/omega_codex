import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.SheetDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.RegularityDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Statement
import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPointDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.ConeDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.Symmetries
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R : Type} [CommRing O] [CommRing R] {n : ℕ}

variable (n) (b : Frame F) (S : F.Lev)

structure Ready : Prop extends Seeded n b S where
  std : b.ψ = 0
  large : S.Large

variable (O) in
structure Base : Type 1 where
  A : Type
  [ring : CommRing A]
  [cnl : IsCNL A]
  [alg : Algebra O A]
  ι : Y n b S →+* A
  flat : ι.Flat
  max : (Ring.jacobson _).map ι = maximalIdeal A
  res : Function.Surjective ((residue A).comp (algebraMap O A))
attribute [instance] Base.ring Base.cnl Base.alg

variable {n b S}

namespace Base
variable (𝒜 : Base O n b S)
def P : GPt F n 𝒜.A := (upt n b S).map 𝒜.ι
def AugmentationIdealModP : Ideal 𝒜.A := (Gal.I0 n b S).map 𝒜.ι
structure Sends {T : F.Lev} [IsLocalRing R] (f : 𝒜.A →+* R) (x : Pt O (T.Tor (n + 1)) R) : Prop where
  le : 𝒜.AugmentationIdealModP ≤ (maximalIdeal R).comap f
  torus : 𝒜.P.ToTorus b T (algebraMap O _) f x
  order : (𝒜.P.map f).InOrder T x.chr (maximalIdeal R)

variable (𝒜 : Base O (n + 1) b S) (α : Root F (n + 1))
def root : Ideal 𝒜.A := 𝒜.P.rootIdeal α ⊔ Ideal.span {𝒜.P.t (Fin.last n)}

structure IsFlagDer (d : 𝒜.A → 𝒜.A ⧸ 𝒜.root α) : Prop where
  der : d ∈ Der (Ideal.Quotient.mk _) ∅
  flag : 𝒜.P.map d = (𝒜.P.map (Ideal.Quotient.mk _)).flagVec α
end Base

variable [PComplete p O] (Th : Theory E O)

structure GenericLocalData (𝒜 : Base O (n + 1) b S) : Type 1 where
  C : Type
  X : Type
  [ringC : CommRing C]
  [isCompleteNoetherianLocal_C : IsCNL C]
  [ringX : CommRing X]
  [localX : IsLocalRing X]
  c : 𝒜.A →+* C
  x : Pt O (S.Tor (n + 2)) X
  j : X →+* C
  a : S.H
  ready : Ready (n + 1) b S
  max : 𝒜.AugmentationIdealModP.map c = maximalIdeal C
  comap_pow : ∀ k : ℕ, (maximalIdeal C ^ k).comap c = 𝒜.AugmentationIdealModP ^ k ⊔ Ideal.span {𝒜.P.t (Fin.last n)}
  dense : ∀ r, RegAt c (maximalIdeal C) 𝒜.AugmentationIdealModP r
  sheet : Th.IsSheet (.univ O _) x
  isLocalHom : IsLocalHom j
  sends : 𝒜.Sends c (x.map j)
  mem : a ∈ S.U₀
  isUnit : IsUnit ((𝒜.P.map c).lastTriple S a)
attribute [instance] GenericLocalData.ringC GenericLocalData.isCompleteNoetherianLocal_C GenericLocalData.ringX GenericLocalData.localX GenericLocalData.isLocalHom

variable (n b S) in
def auxiliaryLevels (Q : Finset F.Prime) : Set F.Lev := {T | S ≤ T ∧ T.primes ⊆ S.primes ∪ Q ∧ Ready n b T}

variable (b S) in
structure IsFam (Q : Finset F.Prime) (m : ℕ)
    (f : ∀ (T : F.Lev) (R : Type) [CommRing R] [IsLocalRing R], Pt O (T.Tor (n + 2)) R → R) : Prop where
  map : ∀ T ∈ auxiliaryLevels (n + 1) b S Q, ∀ {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
    (x : Pt O (T.Tor (n + 2)) R) (g : R →+* R'), Th.IsPointOfSheet x → T.IsChain (T.ratios x.centre) → Th.IsPointOfSheet (x.map g) →
    f T R' (x.map g) = g (f T R x)
  adm : ∀ T ∈ auxiliaryLevels (n + 1) b S Q, ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (T.Tor (n + 2)) R),
    Th.IsSheet (.univ O _) x → T.IsChain (T.ratios x.centre) → f T R x ∈ Th.Adm x .univ
  lower : ∀ T ∈ auxiliaryLevels (n + 1) b S Q, ∀ V ∈ auxiliaryLevels (n + 1) b S Q, T ≤ V → ∀ {R : Type} [CommRing R] [IsLocalRing R]
    (x : Pt O (V.Tor (n + 2)) R), Th.IsPointOfSheet x → V.IsChain (V.ratios x.centre) → V.Unr T x → ∀ x₀, x.pull (T.toTor V _ le_rfl) = x₀ →
    Th.IsPointOfSheet x₀ → T.IsChain (T.ratios x₀.centre) → f V R x = f T R x₀
  ord : ∀ T ∈ auxiliaryLevels (n + 1) b S Q, ∀ (𝒜 : Base O (n + 1) b T) (Γ : GenericLocalData Th 𝒜), Γ.x (T.u O (n + 1) Γ.a) ^ m ∣ f T Γ.X Γ.x

namespace GenericLocalData
variable {Th} {𝒜 : Base O (n + 1) b S} (Γ : GenericLocalData Th 𝒜)
def u (a : S.H) : Γ.X := Γ.x (S.u O (n + 1) a)
def diamondElement₂ (a : S.H) : Γ.C := (𝒜.P.map Γ.c).lastTriple S a
def lead (m : ℕ) (f : Γ.X) : Γ.C := Γ.j (Classical.epsilon fun f₀ => f = Γ.u Γ.a ^ m * f₀) * Γ.diamondElement₂ Γ.a ^ m
def ContinuationLaw : Prop := ∀ a ∈ S.U₀, Γ.lead 1 (Γ.u a) = Γ.diamondElement₂ a
def Order (Q : Finset F.Prime) (m : ℕ) (f : Γ.X) : Prop := Th.Persists (auxiliaryLevels (n + 1) b S Q) m 1 S Γ.X Γ.x f

def IsVal (Q : Finset F.Prime) (m : ℕ) (f : Γ.X) : Prop := ∃ φ, IsFam b S Th Q m φ ∧ φ S Γ.X Γ.x = f

variable (Th n b S) in
def Laws (Q : Finset F.Prime) : Prop := ∀ T ∈ auxiliaryLevels (n + 1) b S Q, ∀ (𝒜 : Base O (n + 1) b T) (Γ : GenericLocalData Th 𝒜), Γ.ContinuationLaw

structure Symbols (Q : Finset F.Prime) : Prop where
  low : ∀ (m e : ℕ) (ι : Type) [Fintype ι] (G : ι → 𝒜.A) (f : ι → Γ.X) (r : Γ.C), (∀ i, Γ.IsVal Q m (f i)) →
    ∑ i, Γ.c (G i) * Γ.lead m (f i) = p ^ e * r →
    ∃ s : 𝒜.A, (p : Γ.C) ∣ r - Γ.c s ∧ ∀ α d, 𝒜.IsFlagDer α d → (∀ i, d (G i) = 0) → (p : 𝒜.A ⧸ 𝒜.root α) ∣ d s
  high : Laws n b S Th Q → ∀ m f, Γ.IsVal Q m f → ∃ s : 𝒜.A, Γ.c s = Γ.lead m f ∧ ∀ α d, 𝒜.IsFlagDer α d → d s = 0

end GenericLocalData

variable {Th} in
theorem IsFam.anti {T : F.Lev} {Q Q' m f} (h : IsFam (n := n) b S Th Q m f) (le : auxiliaryLevels (n + 1) b T Q' ⊆ auxiliaryLevels (n + 1) b S Q) :
    IsFam b T Th Q' m f :=
  ⟨fun T a => h.map T (le a), fun T a => h.adm T (le a), fun T a V c => h.lower T (le a) V (le c), fun T a => h.ord T (le a)⟩

variable (F n) in
def LowerRankHypothesis : Prop := ∀ F' : Fld E, (F' = F ∨ ∃ ψ, F.IsStep F' ψ) → ∀ T : F'.Lev, T.IsDeep → T.Large → ∀ k ≤ n, Th.IsGalois T k

end ArtinAllFields.EisensteinContinuation₃
