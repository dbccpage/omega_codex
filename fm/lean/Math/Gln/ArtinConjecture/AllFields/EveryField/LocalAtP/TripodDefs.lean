import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RatioDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Local
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
variable {𝔜 : Chain O A} {E : Scal O}

variable (O D) in
def genericParallelLegIdeal : Ideal (PlainLocalUniversalRing O D Empty (2 * D.b)) :=
  sat (conditionLocalIdeal₂ O _ { blk D 0 with zero := .univ }) (conditionLocalIdeal₂ O _ (.diag { blk D 0 with zero := .univ }))

def Bases.fibre (B : Bases O A) (S : D.K.Lev) (𝔮 : Ideal (PlainLocalUniversalRing O D Empty (2 * D.b))) : Set (Ideal (PlainUniversalRingEmpty O D (2 * D.b))) :=
  {𝔓 ∈ (plainSolutionIdeal O 0 D.F S ⊔ 𝔮.map (comps O D _)).minimalPrimes | 𝔓 ≤ B.pt 0 _}

structure Linked (𝔜 : Chain O A) (S : D.K.Lev) (u : WildPrime D.K) (j : ℤ) (c : PlainUniversalRingEmpty O D (2 * D.b) →ₐ[O] E.Λ)
    (z z' : PlainUniversalRingEmpty O D (2 * D.b + 2 * D.b + 1) →ₐ[O] E.Λ) : Prop where
  loc : IsLocalHom z'
  mem : (Cond.locus { zero := {2 * D.b} } (𝔜.pt 0 _) S).comap (plainToLadder O D _) ≤ RingHom.ker z'
  reg : RegAt ((sheet 𝔜 S _).comap (plainToLadder O D _)) (RingHom.ker z')
  regWt : RegAt ((sheet 𝔜 S _).comap (plainToLadder O D _) ⊔ .span {r | z' r = 0 ∧ ∃ v ∈ DistinguishedWildPrimes D, ∃ (g : Dec v.1) (i : _) (h : ℤ),
    g.1.1 ∈ v.1.place.I ∧ r = (uP O D Empty _).δ v g i - epow O g.1 h}) (RingHom.ker z')
  first : z'.comp (subSolutionHom O D _ 0 (2 * D.b)) = z.comp (subSolutionHom O D _ 0 _)
  reg₂ : RegAt ((sheet 𝔜 S _).comap (plainToLadder O D _)) (RingHom.ker (z'.comp (subSolutionHom O D _ D.N (2 * D.b))))
  twist : let P := ((uP O D Empty _).map z').sub D.N (2 * D.b); let Q := (uP O D Empty _).map c
    P.t = Q.t ∧ (∀ g, ∃ a : E.Λ, (P.x g).y = a • (Q.x g).y) ∧ (∀ v, ∃ a : E.Λ, (P.j v).y = a • (Q.j v).y) ∧
      ∀ v g, (P.c v g).y = (epow O g.1 (if v = u then j else 0) : E.Λ) • (Q.c v g).y
  flat : ∀ ρ : OrdRatio E 𝔜 S, IsRoot ρ.q ((z.comp (subSolutionHom O D _ 0 (2 * D.b))).comp (plainDataHom O D _)) ρ.α →
    (∀ y ∈ [z, z'], ¬ IsRoot ρ.q ((y.comp (subSolutionHom O D _ D.N (2 * D.b))).comp (plainDataHom O D _)) ρ.α) →
    (∀ h, Above (𝔜 := 𝔜) (S := S) h z → ρ.Reg h) → ρ.Zero z' → ρ.Zero (z.comp (subSolutionHom O D _ 0 (2 * D.b))) →
    ∀ {R} (x₁ x₂ : Tay E _ R), Twin S (DistinguishedWildPrimes D \ {u}) z x₁ x₂ → ∃ h₁ h₂ : Tay E (NormalisedHeckeRing 𝔜 S _) R, Above h₁.f x₁.f ∧ Above h₂.f x₂.f ∧ ρ.G h₁ = ρ.G h₂

def Apart (γ : D.K.G) (z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ) : Prop := ∃ a : Fin (n + 1) → E.Λ,
  (((uP O D Empty n).map z).mat γ).charpoly = ∏ i, (.X - .C (a i)) ∧ ∀ k > 0, Function.Injective (a · ^ k)

structure Bases.General {C : Type} [Field C] [Algebra O C] (B : Bases O A) (S : D.K.Lev) (v₀ : PlainLocalUniversalRing O D Empty (2 * D.b) →ₐ[O] C)
    (X : Set (PlainUniversalRingEmpty O D (2 * D.b))) {N : Num O C} (y : PlainUniversalRingEmpty O D (2 * D.b) →ₐ[O] N.Λ) : Prop where
  comps : N.Λ.val.comp (y.comp (comps O D _)) = v₀
  ne : ∀ f ∈ X, y f ≠ 0
  mem : ∃ 𝔓 ∈ B.fibre S (RingHom.ker v₀), 𝔓 ≤ RingHom.ker y

end ArtinAllFields.EF.LocalAtP
