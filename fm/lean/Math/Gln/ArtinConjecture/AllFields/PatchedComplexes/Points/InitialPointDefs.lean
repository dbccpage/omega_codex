import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.Hypotheses
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.IdealDefs
import Gln.ArtinConjecture.AllFields.Complexes.Ends
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble Iwasawa Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R]

def Chains.word {Λ : Type} [CommRing Λ] (C : Chains S N Λ) (𝒮 : Set (S.Fam N)) {T : F.Lev} (z : List (T.LevelClassGroup → Λ)) : End (C.Y 𝒮) :=
  (z.map fun l => End.of (C.Z 𝒮 T l)).prod

def topDeg (F : Fld E) (N : ℕ) : ℤ := -(F.d * N.choose 2 : ℕ)

namespace Patched
variable (Pa : Patched E O)

def tail (δ : S.Tor N →ₜ* Γ) {T : F.Lev} (h : S ≤ T) (k : ℕ) : Iwasawa (Iwasawa O Γ) T.LevelClassGroup :=
  ∏ i : Fin N with k ≤ i.1, shift ((δ.comp (S.glob i)).comp (lower h)) (Pa.katz T)

def down (δ : S.Tor N →ₜ* Γ) (k : ℕ) (z : List (S.LevelClassGroup → Iwasawa O Γ)) : List (S.LevelClassGroup → Iwasawa O Γ) := z.map (conv (Pa.tail δ le_rfl k))

structure IsAdapted (δ : S.Tor N →ₜ* Γ) (𝔟 𝔰 : Ideal (Iwasawa O Γ)) (z : List (S.LevelClassGroup → Iwasawa O Γ)) : Prop where
  letter : ∀ l ∈ z, IsLetter l
  unit : ∀ l ∈ z, integ (Pa.tail δ le_rfl 0) l ∉ 𝔰
  polar : ∀ i : Fin N, ∃ l ∈ Pa.down δ (i + 1) z, Kills 𝔟 (δ.comp (S.glob i)) l

structure IsSeedWord (δ : S.Tor N →ₜ* Γ) (𝔰 : Ideal (Iwasawa O Γ)) (z : List (S.LevelClassGroup → Iwasawa O Γ)) : Prop
    extends Pa.IsAdapted δ ((S.eis O N).map (push O δ)) 𝔰 z where
  full : S.Ample
  par : IsPar δ
  prime : 𝔰.IsPrime
  seed : S.IsSeedPt (𝔰.comap (push O δ))

abbrev on (δ : S.Tor N →ₜ* Γ) (e : ℕ → Bool) {T : F.Lev} (z : List (T.LevelClassGroup → Iwasawa O Γ)) : End ((Pa.ch δ).Y (S.ends e N)) :=
  (Pa.ch δ).word _ z

def seedWord (𝔰 : Ideal (S.𝔸 O N)) : List (S.LevelClassGroup → S.𝔸 O N) := Classical.epsilon (Pa.IsSeedWord (.id _) 𝔰)

def toEnds : Ends E O where
  T e F _ N _ _ _ x := OperatorCalculus.ideal x (Pa.on (.id _) e (Pa.seedWord x.centre)) (topDeg F N)
  e₀ _ := true
  hecke {F S N _ _ _} x w := ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (Classical.epsilon <|
    OperatorCalculus.Val x (Pa.on (.id _) (fun _ => true) (Pa.seedWord x.centre)) (topDeg F N) ((Pa.ch (.id (S.Tor N))).hecke _ w i))

def IsKatzOf (e : ℕ → Bool) (z : List (S.LevelClassGroup → S.𝔸 O N)) {𝔰 : Ideal (S.𝔸 O N)} (θ : S.BoundedMeasures 𝔰) : Prop :=
  ∀ T ≥ S, ∀ {R : Type} [CommRing R] (y : Pt O (S.Tor N × T.LevelClassGroup) R), S.Over 𝔰 y.fst → IsNilpotent ((S.eis O N).map y.fst) →
    OperatorCalculus.Val y (Pa.on (.inl _ T.LevelClassGroup) e (z.map (push O (.inl _ T.LevelClassGroup) ∘ ·))) (topDeg F N)
      ((Pa.ch (.inl (S.Tor N) T.LevelClassGroup)).Z _ T fun g => of O (1, g)) (θ.val T y)

end Patched

variable (S) in
def IsRankStep (δ : S.H → R) (b : Bool) (m : (F.G → ℤ_[p]) → R) (𝔯₀ 𝔞 : Ideal R) : Prop :=
  let u := fun a : S.U => δ a - 1
  let 𝔯 := 𝔯₀ ⊔ Ideal.span (Set.range u)
  let L := m 1 + if b then F.q * m F.dε else 0
  let dL := fun a : S.U => m fun g => (S.kummerClass a g).val
  ∃ σ : S.U, orderOf σ = F.q ∧ IsSimple p σ 𝔯 L (m F.dε) dL ∧ Reg (𝔯 ⊔ Ideal.span {(p : R), L}) (m F.dε) ∧ IsStep p F.q u σ 𝔯 𝔞 L (m F.dε) dL

variable (S) in
def TorsFlat (δ : S.Tor N → R) (𝔞 : Ideal R) : Prop :=
  ∃ f : MonoidAlgebra ℤ (CommGroup.torsion (S.Tor N) ⧸ (S.U.map (Pi.constMonoidHom (Fin N) S.H)).subgroupOf _) →+* R ⧸ 𝔞,
    f.Flat ∧ ∀ t : CommGroup.torsion (S.Tor N), f (.single (QuotientGroup.mk t) 1) = Ideal.Quotient.mk _ (δ t)

variable (S) in
structure IsCyc (x : Pt O (S.Tor N) R) (𝔞 : Ideal R) : Prop where
  ne : 𝔞 ≠ ⊤
  cm : IsCM (R ⧸ 𝔞)
  reg : Reg 𝔞 (p : R)
  flat : TorsFlat S (fun t => (x.chr t : R)) 𝔞
  height : ∀ r (b : Fin (r + 1) → S.H), S.IsUBasis b → 𝔞.height + 1 = N * (r + 1)

end ArtinAllFields.CyclicPatchedModules
