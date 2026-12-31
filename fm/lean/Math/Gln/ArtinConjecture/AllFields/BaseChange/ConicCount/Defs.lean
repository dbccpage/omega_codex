import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.Defs
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} (S : F.Lev) {A : Type} [CommRing A] [IsLocalRing A] [PComplete p A]

variable (A) in
abbrev coef : S.Λ →+* Iwasawa A S.LevelClassGroup := mapCoeff S.LevelClassGroup (padicIntHom p A)
variable (A) in
def fib : Ideal (Iwasawa A S.LevelClassGroup) := (maximalIdeal A).map (algebraMap A _) ⊔ tors A S.LevelClassGroup
def diff (θ : Iwasawa A S.LevelClassGroup) : Iwasawa A S.LevelClassGroup := S.int ((Pt.univ A S.LevelClassGroup).taylor θ) F.dε
def diffInv (θ : Iwasawa A S.LevelClassGroup) : Iwasawa A S.LevelClassGroup := S.int ((Pt.univ A S.LevelClassGroup).taylor θ) fun g => -F.dε g⁻¹

def Adm (𝓝 : Set (Ideal S.Λ)) (T : F.Lev) : Prop := S.DeepLE T ∧ ∀ 𝔭 ∈ 𝓝, Spares S T 𝔭

structure IsFrame (𝓝 : Set (Ideal S.Λ)) (ψ : F.G → ℤ_[p]) (υ : ∀ T : F.Lev, Iwasawa A T.LevelClassGroup) : Prop where
  large : S.Large
  finite : 𝓝.Finite
  plain : ∀ 𝔭 ∈ 𝓝, IsPlain S 𝔭
  hom : ψ ∈ S.homs ℤ_[p]
  moves : ∃ g, F.ε g = 1 ∧ bar ψ g ≠ 0
  lower : ∀ T V (h : T ≤ V), Adm S 𝓝 T → Adm S 𝓝 V → Associated (push A (Lev.lower h) (υ V)) (υ T)

structure IsSystem (𝓝 : Set (Ideal S.Λ)) (υ : ∀ T : F.Lev, Iwasawa A T.LevelClassGroup) (m : ℕ) (θ : ∀ T : F.Lev, Iwasawa A T.LevelClassGroup) : Prop where
  pos : 0 < m
  reduce : ∀ T, Adm S 𝓝 T → ∃ u : (Iwasawa A T.LevelClassGroup)ˣ, θ T - u * (coef T A T.zeta * υ T) ^ m ∈ fib T A
  euler : ∀ T, Adm S 𝓝 T → ∀ w ∉ T, Adm S 𝓝 (T.add w) → ∀ φ : F.G, w.IsFrob F.G φ → ∃ e,
    Associated (push A (Lev.lower (T := T.add w) fun _ => Or.inl) (θ (T.add w))) (e * θ T) ∧ e - (1 - of A (T.toCl φ)) ^ m ∈ fib T A

def IsInertPow (𝓝 : Set (Ideal S.Λ)) (ψ : F.G → ℤ_[p]) (m : ℕ) (θ Θ : ∀ T : F.Lev, Iwasawa A T.LevelClassGroup) : Prop :=
  ∀ T, Adm S 𝓝 T → ∀ w ∉ T, Adm S 𝓝 (T.add w) → ∀ φ : F.G, w.IsFrob F.G φ → bar ψ φ ≠ 0 → ∃ α : A, α - 1 ∈ maximalIdeal A ∧
    Associated (push A (Lev.lower (T := T.add w) fun _ => Or.inl) (θ (T.add w))) ((1 - algebraMap A _ α * of A (T.toCl φ)) * θ T) ∧
    Associated (push A (Lev.lower (T := T.add w) fun _ => Or.inl) (Θ (T.add w))) ((1 - (algebraMap A _ α * of A (T.toCl φ)) ^ m) * Θ T)

structure IsComp (υ : Iwasawa A S.LevelClassGroup) (𝔓 : Ideal (Iwasawa A S.LevelClassGroup)) : Prop where
  minimal : 𝔓 ∈ (fib S A ⊔ Ideal.span {coef S A S.zeta}).minimalPrimes
  notMem : υ ∉ 𝔓

structure IsGood (ψ : F.G → ℤ_[p]) (υ : Iwasawa A S.LevelClassGroup) (𝔓 : Ideal (Iwasawa A S.LevelClassGroup)) : Prop extends IsComp S υ 𝔓 where
  zero : S.IsZero (𝔓.comap (coef S A))
  zeta' : coef S A S.zeta' ∉ 𝔓
  transverse : coef S A (S.zetaMul ψ) ∉ 𝔓

abbrev DvdAt (𝔓 : Ideal (Iwasawa A S.LevelClassGroup)) (θ Θ : Iwasawa A S.LevelClassGroup) : Prop := MemAt 𝔓 (tors A S.LevelClassGroup ⊔ Ideal.span {θ}) Θ

def LinkAt (𝔓 : Ideal (Iwasawa A S.LevelClassGroup)) (θ Θ : Iwasawa A S.LevelClassGroup) : Prop :=
  ∀ f ∈ ({Θ, diff S Θ} : Set _), MemAt 𝔓 (tors A S.LevelClassGroup ⊔ Ideal.span {θ, diff S θ}) f

def HasLinks (𝓝 : Set (Ideal S.Λ)) (ψ : F.G → ℤ_[p]) (υ θ Θ : ∀ T : F.Lev, Iwasawa A T.LevelClassGroup) : Prop :=
  ∀ T, Adm S 𝓝 T → ∀ 𝔓 : Ideal (Iwasawa A T.LevelClassGroup), 𝔓.IsPrime → υ T ∉ 𝔓 → T.IsLink (𝔓.comap (coef T A)) → coef T A (T.zetaMul ψ) ∉ 𝔓 →
    ∃ V, ∃ le : T ≤ V, Adm S 𝓝 V ∧ Spares T V (𝔓.comap (coef T A)) ∧ LinkAt V (𝔓.comap (push A (Lev.lower le))) (θ V) (Θ V)

end ArtinAllFields.BaseChange₃
