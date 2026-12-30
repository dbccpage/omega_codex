import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.GaloisDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.PurePointDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.GeometryDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ComplexComparison
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open CategoryTheory RankInduction₂ IsLocalRing
variable {p : ℕ} [Fact p.Prime] {W L : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n : ℕ} {S : D.K.Lev} (𝔣 : RankInduction₂.Frame W n S) {𝔫 : Num D.K}

def IsKatz {W₀ : Type} [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] (𝒪 : OrdTh D.E W₀) (a : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup) (T : 𝔣.Ops 𝔫) : Prop :=
  ∃ la, 𝔫.Approx (lim 𝔣.Λ) (fun h : S.LevelClassGroup => if h / a.2 ∈ a.1 then 1 else 0) la ∧ ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, T i = 𝔫.katz (n + 1) S (𝔫.kr 𝒪) S la i

def FrameRingQuotient : Type := OO 𝔣.Λ ⧸ Ideal.span {Pat.ultraLimitHom 𝔣.Λ fun _ => .X 𝔣.w}
instance : CommRing (FrameRingQuotient 𝔣) := inferInstanceAs (CommRing (_ ⧸ _))
def toRw : OO 𝔣.Λ →+* FrameRingQuotient 𝔣 := Ideal.Quotient.mk _

variable (z : L → 𝔣.Ops 𝔫) (φ : L → 𝒰 (OO W) D.K n) (𝔷 : Ideal (𝒰 (OO W) D.K n))

structure Stalk where
  (B k : Type)
  [ring : CommRing B] [cnl : ArtinSoluble.CA.IsCNL B] [field : Field k]
  f : FrameRingQuotient 𝔣 →+* B
  flat : f.Flat
  κ : B →+* k
  g : 𝒰 (OO W) D.K n →+* k
  ker : RingHom.ker g = 𝔷
  comm : ∀ a, κ (f (toRw 𝔣 a)) = g (data _ _ n (𝔣.ι a))
  r : Fin (Sh.codim (n + 1) S) → B
  reg : RingTheory.Sequence.IsRegular B (List.ofFn r)
  prime : (Ideal.span (Set.range r)).IsPrime
  e : List L →₀ B
  val : (e.sum fun l c => κ c * g (l.map φ).prod) ≠ 0
  part : ∀ 𝔭 : Ideal (𝒰 (OO W) D.K n), 𝔭.IsPrime → sols _ n S ≤ 𝔭 → Purity₃.Interior S (RankInduction₂.hecke 𝔭) →
    ∀ (C : Type) [CommRing C] [IsLocalRing C] (γ : B →+* C), IsUnit (p : C) → (∀ a, 𝔣.ι a ∉ RankInduction₂.hecke 𝔭 → IsUnit (γ (f (toRw 𝔣 a)))) →
    ∀ x, x = (γ.comp f).comp ((toRw 𝔣).comp (lim 𝔣.Λ)) → ∃ (ι : kosLine (γ ∘ r) (top (n + 1) 𝔫.K) ⟶ 𝔫.borelChartComplex ⊥ x 𝔣.y.st) (π : _ ⟶ _),
      ArtinAllFields.OperatorCalculus.Htpy (ι ≫ π) (𝟙 _) ∧ ArtinAllFields.OperatorCalculus.Htpy (π ≫ ι) (e.sum fun l c => γ c • (𝔫.sop ⊥ x 𝔣.y.st (l.map z).prod).asHom)
attribute [instance] Stalk.ring Stalk.cnl Stalk.field

structure IsFormula (𝔶 : Ideal (𝒰 (OO W) D.K n)) : Prop where
  stalk : ∀ 𝔷 ≤ 𝔶, ChainAt S (WeakLink S) 𝔷 → Nonempty (Stalk 𝔣 z φ 𝔷)
  theta : ∀ 𝔰 ≤ 𝔶, ChainAt S S.IsLink 𝔰 → ∀ Y, Purity₃.Btw (Cond.all (OO W) n {} S) Y 𝔰 → Purity₃.Interior S (RankInduction₂.hecke Y) → 𝔣.IsLine 𝔫 (RankInduction₂.hecke Y) →
    ∀ l a b, 𝔣.ThU Y (z l) a b → a - b * φ l ∈ 𝔰

end ArtinAllFields.EF.Sh.AutomorphicLocus
