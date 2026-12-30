import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.StandardResolution
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Defs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Sh _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K) (B B' : Blk N M K)
  (δ δ' : Fin N → (Af K)ˣ →* Rˣ)

variable (p) in
structure Halves : Prop where
  even : N / 2 + N / 2 = N
  pos : M ≠ 0
  fst : ∀ v, B.o v + M ≤ N / 2
  snd : ∀ v, B'.o v = N / 2 + B.o v
  same : B'.V = B.V
  le : B.V ⊆ wild p K
  ne : B.V.Nonempty

variable (p) in
def radDim : ℕ := N / 2 * (N / 2) * ∑ᶠ v ∈ B.V, locDeg p v

def half₁ (i : Fin (N / 2)) : Fin N := ⟨i, by omega⟩
def half₂ (i : Fin (N / 2)) : Fin N := ⟨N / 2 + i, by omega⟩

def NotBig (I : Finset (Fin N)) : Prop := I.card = N / 2 ∧ ∃ i ∈ I, i.1 < N / 2

open scoped Classical in
def gap (v : Pl K) (I : Finset (Fin N)) (a : (Af K)ˣ) : R := ∏ i ∈ I with ¬ B.Has v i.1, (δ i (part {v} a) : R) - ∏ i, (δ (half₂ i) (part {v} a) : R)

variable (p) in
structure IsSwap (B _B' : Blk N M K) (δ δ' : Fin N → (Af K)ˣ →* Rˣ) : Prop where
  here : ∀ v ∈ B.V, ∀ i a, δ' (half₁ i) (part {v} a) = δ (half₂ i) (part {v} a)
  back : ∀ v ∈ B.V, ∀ i : Fin (N / 2), ¬ B.Has v i → ∀ a, δ' (half₂ i) (part {v} a) = δ (half₁ i) (part {v} a)
  away : ∀ i a, δ' i (part (wild p K \ B.V) a) = δ i (part (wild p K \ B.V) a)

def Big (a : GA K N) : Prop := ∀ v ∈ B.V, ev v (a.val.submatrix half₂ half₁).det ≠ 0

variable [Algebra ℤ_[p] R]

variable {X B B' δ δ'} in
def SupportedOffBigCell {π π' : Rep.{0} R (GA K M)} {k} (φ : (Sh.par X (wild p K) δ B).obj π ⟶ (std k).obj ((Sh.par X (wild p K) δ' B').obj π')) : Prop :=
  ∀ f : (Sh.par X (wild p K) δ B).obj π, (∀ a, ¬ Big B a → f.1 a = 0) → ∀ s, ((φ.hom f).1 s).1 1 = 0

inductive IsTerm (T : Set (Pl K)) (J J₀ : Subgroup (GA K M)) (𝒱 : Set (Af K)ˣ) : Rep.{0} R (GA K M) → Prop
  | test (W : Rep.{0} R J) : IsCompactOpenSubgroupAt T J → IsCompactOpenSubgroupAt T J₀ → IsSmoothRep W → Module.Free R W → (∀ g : J, g.1 ∈ J₀ → ∀ w, ∃ y, W.ρ g w = w + p • y) →
      IsTerm T J J₀ 𝒱 ((compactInductionFunctor R T J).obj W)
  | ps (δ₀ : Fin M → (Af K)ˣ →* Rˣ) : (∀ i, IsLocallyConstant (δ₀ i ∘ part T)) → (∀ a ∈ 𝒱, ∀ i, (p : R) ∣ δ₀ i (part T a) - 1) →
      IsTerm T J J₀ 𝒱 (Sh.ps X T δ₀)

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
