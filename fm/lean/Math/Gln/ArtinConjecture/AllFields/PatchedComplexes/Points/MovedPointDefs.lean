import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPointDefs
import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszPowers
import Gln.ArtinConjecture.AllFields.Complexes.Transitions
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] {k : ℕ}

abbrev base (y : (ℕ → Iwasawa O Γ) →+* R) : Pt O Γ R := y.comp (Pi.constRingHom ℕ _)
abbrev movedPointPullback {Γ' : Type} [CommGroup Γ'] [TopologicalSpace Γ'] (y : (ℕ → Iwasawa O Γ) →+* R) (φ : Γ' →ₜ* Γ) : (ℕ → Iwasawa O Γ') →+* R :=
  y.comp ((push O φ).toRingHom.compLeft ℕ)

def IsUltra {A : Type} [CommRing A] (𝔷 : Ideal A) (y : (ℕ → A) →+* R) : Prop :=
  ∃ (_ : 𝔷.IsPrime) (g : UltraRing (Localization.AtPrime 𝔷) →+* R), y = g.comp (OperatorCalculus.ultra (algebraMap A _))

variable (S O k N) in
def eisFrom : Ideal (S.𝔸 O N) := Ideal.span {(p : S.𝔸 O N)} ⊔ ⨆ (i : Fin N) (_ : k ≤ i.1), S.GlobalCharacterIdeal O i

variable (S) in
structure IsFibreTaylorCondition [PComplete p R] (μ : Iwasawa R S.LevelClassGroup) : Prop where
  zero : S.int μ 1 = 0
  zero' : S.int μ F.dε = 0
  simple : ∃ η ∈ S.homs ℤ_[p], S.int μ η ≠ 0
  ne : S.int ((Pt.univ R S.LevelClassGroup).taylor μ) F.dε ∉ Ideal.span {μ} ⊔ tors R S.LevelClassGroup

def Through (c : S.LevelClassGroup →ₜ* S.H) (z : List (S.LevelClassGroup → S.𝔸 O N)) : Prop := ∀ l ∈ z, ∀ g, l g ∈ (push O (torMap N c)).range

def sandwich {α : Type} (z ls : List α) (n : ℕ) : List α :=
  (List.replicate (2 * n) z).flatten ++ ls.flatMap fun l => l :: (List.replicate (2 * n) z).flatten

namespace Patched
variable (Pa : Patched E O) (z : List (S.LevelClassGroup → S.𝔸 O k)) (e : ℕ → Bool)

abbrev onSeq (δ : S.Tor N →ₜ* Γ) (e : ℕ → Bool) (w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) := OperatorCalculus.seq fun m => Pa.on δ e (w m)

def LowVal (δ : S.Tor k →ₜ* Γ) (y : (ℕ → Iwasawa O Γ) →+* R) (l : S.LevelClassGroup → Iwasawa O Γ) (r : R) : Prop :=
  OperatorCalculus.Val y (OperatorCalculus.pows (Pa.on δ e (z.map (push O δ ∘ ·)))) (topDeg F k) (OperatorCalculus.seq fun _ => (Pa.ch δ).Z _ S l) r

variable (δ : S.Tor N →ₜ* Γ) (y : (ℕ → Iwasawa O Γ) →+* R)

def IsThetaZetaMeasure (i : Fin N) (μ : Iwasawa R S.LevelClassGroup) : Prop := ∀ f, S.IsFn f →
  Pa.LowVal z e (δ.comp (EisensteinContinuation₃.head S k N)) y (conv (Pa.tail (δ.comp (EisensteinContinuation₃.head S i N)) le_rfl k) (divBy O (δ.comp (S.glob i)) f)) (S.int μ f)

variable [IsLocalRing R]

structure IsGoodPt : Prop where
  large : S.Large
  par : IsPar δ
  pos : 0 < k
  le : k ≤ N
  ultra : ∃ 𝔰, Pa.IsSeedWord (.id _) 𝔰 z ∧ IsUltra 𝔰 (movedPointPullback y (δ.comp (EisensteinContinuation₃.head S k N)))
  global : eisFrom S N O k ≤ ((base y).pull δ).centre
  on : ¬ Pa.LowVal z e (δ.comp (EisensteinContinuation₃.head S k N)) ((residue R).comp y) 0 1
  simple : ∀ i : Fin N, k ≤ i.1 → ∃ (_ : PComplete p (ResidueField R)) (μ : _), Pa.IsThetaZetaMeasure z e δ ((residue R).comp y) i μ ∧ IsFibreTaylorCondition S μ

structure IsMoveWord (w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) : Prop where
  letter : ∀ m, ∀ l ∈ w m, IsLetter l
  polar : ∀ m (i : Fin N), k ≤ i.1 → ∃ l ∈ Pa.down δ (i + 1) (w m), Kills ((eisFrom S N O k).map (push O δ)) (δ.comp (S.glob i)) l
  shape : ∃ ls : List (S.LevelClassGroup → Iwasawa O Γ), (∀ l ∈ ls, IsLetter l ∧ ¬ Pa.LowVal z e (δ.comp (EisensteinContinuation₃.head S k N)) ((residue R).comp y) l 0) ∧
    ∀ m, List.Forall₂ (fun l l' => ∀ g, l g - l' g ∈ (eisFrom S N O k).map (push O δ)) (Pa.down δ k (w m))
      (sandwich (z.map (push O (δ.comp (EisensteinContinuation₃.head S k N)) ∘ ·)) ls m)

def movedModuleIdeal : Ideal R := Classical.epsilon fun I => ∀ w, Pa.IsMoveWord z e δ y w → ∃ v, OperatorCalculus.Defines y (maximalIdeal R) (Pa.onSeq δ e w) (topDeg F N) I v

end Patched
end ArtinAllFields.CyclicPatchedModules
