import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Kurihara
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lift
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.Secant
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.TripodDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.PeriodFamilyDefs
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
open scoped TensorProduct
variable {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CharZero C] [IsAlgClosed C]
  [Algebra O C] {N : Num O C}

section
variable {R : Type} [CommRing R]

structure LocalGroupEmbedding (u : DistinguishedWildPrimes D) where
  g : 𝔾 p
  e : (D.𝒦 g).fixingSubgroup ≃ₜ* Dec u.1.1
  place : D.B.place g = u.1.1.place
  eq : ∀ s, (e s).1.1 = D.B.dec g s

def LocalGroupEmbedding.U {u : DistinguishedWildPrimes D} (π : LocalGroupEmbedding u) (P : Blk D R) (s : (D.𝒦 π.g).fixingSubgroup) : Mat (2 * D.b) R :=
  if up u.1.1 then P.c u (π.e s) else (P.c u (π.e s⁻¹))ᵀ
def LocalGroupEmbedding.δ {u : DistinguishedWildPrimes D} (π : LocalGroupEmbedding u) (P : Blk D R) (s : (D.𝒦 π.g).fixingSubgroup) : Fin D.N → R := P.δ u (π.e (if up u.1.1 then s else s⁻¹))

variable (C) in
def LocalGroupEmbedding.Periods [Algebra C R] {u : DistinguishedWildPrimes D} (π : LocalGroupEmbedding u) (P : Blk D R) : Prop :=
  ∀ i ≠ Fin.last _, HasPeriod C fun s => π.δ P s i • (π.U P s⁻¹)ᵀ
def HasLocalConditionAtP (P : Blk D C) : Prop := ∀ (u : DistinguishedWildPrimes D) (π : LocalGroupEmbedding u), V2 (π.U P) (Fin.last _) (D.h 0 - D.h (Fin.last _))
end

variable (O D) in
structure DetChar where
  X : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → Ser O Unit
  par : ∀ (v u : DistinguishedWildPrimes D) (g : Dec v.1.1) (h : Dec u.1.1), u.1 = base D v → g.1.1 * carry D v = carry D v * h.1.1 →
    X v g = X u (if up v.1.1 then h else h⁻¹)
def DetChar.ideal (χ : DetChar O D) : Ideal (𝔹 O D) :=
  .span {r | ∃ v g, r = ((uB O D).c v g).det - Ser.ev O (fun _ => (uB O D).w) (χ.X v g) * ∏ i, (uB O D).δ v g i}

structure IsCond (V : ℕ → Ideal (𝔹 O D)) (χ : DetChar O D) : Prop extends RankInduction₂.IsLocal V (genericBlockIdeal O D) where
  det : ∀ m, χ.ideal ≤ V m
  slice : ∃ γ : WildPrime D.K → 𝔾 p, ∀ v : DistinguishedWildPrimes D, ∃ g : Dec v.1.1, g.1.1 * carry D v = carry D v * γ (base D v) ∧ g.1.1 ∈ v.1.1.place.I ∧
    D.K.ε g.1 ≠ 1 ∧ ∀ m i k, Out (up v.1.1) i k → (uB O D).c v g i k ∈ V m

variable (O D) in
def blockAlgHom : 𝔹 O D →ₐ[O] PlainLocalUniversalRing O D Empty (2 * D.b) := ((uQ O D Empty _).block D 0).hom O

def Contains (V : ℕ → Ideal (𝔹 O D)) (χ : DetChar O D) (m : ℕ) (z : 𝔹 O D →ₐ[O] N.Λ) : Prop :=
  ∀ (R : ArtinLocalAlgebra C) (y : Tay N.E (𝔹 O D) R), y.pt = z → blks O D ⊔ parallelBlockIdeal O D ⊔ χ.ideal ≤ y.ker → y.f (uB O D).w ^ m = 0 →
    (∀ u : DistinguishedWildPrimes D, up u.1.1 → ∃ π : LocalGroupEmbedding u, π.Periods C ((uB O D).map y.f)) →
    ∃ y' : Tay N.E _ R, y'.pt = z ∧ V m ≤ y'.ker ∧ let P := (uB O D).map y.f; let P' := (uB O D).map y'.f
      P'.w = P.w ∧ P'.δ = P.δ ∧ ∀ v, ∃ M : Mat (2 * D.b) R, M.map R.r = 1 ∧ ∀ g, P.c v g * M = M * P'.c v g

structure OrdinaryEigenvalueData (𝔜 : Chain O A) extends Kind O D where
  ord : ∀ S n (T : D.K.Lev), Meas (NormalisedHeckeRing 𝔜 S n) T.LevelClassGroup
  Crit : D.K.Lev → ∀ {E : Scal O} {R}, Tay E (PlainUniversalRingEmpty O D (2 * D.b)) R → (∀ T : D.K.Lev, Meas R T.LevelClassGroup) → Prop

variable {𝔜 : Chain O A} {E : Scal O} {R : ArtinLocalAlgebra E.κ}

def Line.Has {k : Kind O D} (τ : Line k S) (χ : τ.T.LevelClassGroup →* Oˣ) (x : Tay E (PlainUniversalRingEmpty O D n) R) (α : E.Λ) (θ : Meas R τ.T'.LevelClassGroup) (g : R ⊗[E.κ] E.W) : Prop :=
  IsUnit (τ.der χ θ (x.sol.dat.Q τ.q) α τ.lam) ∧ τ.ratio χ θ (x.sol.dat.Q τ.q) α = g

def Line.FitsAll {k : Kind O D} (τ : Line k S) (χ : τ.T.LevelClassGroup →* Oˣ) (B : Bases O A) (r : ℕ) : Prop :=
  Line.IsSmall χ ∧ (∀ n < r, ∀ b, IsSeg D 0 n b → ∀ (E : Scal O) (z : _ →ₐ[O] E.Λ) (α), IsLocalHom z → z.Finite → RingHom.ker z = B.Z 0 n b S →
    IsRoot τ.q ((z.comp (subSolutionHom O D _ 0 n)).comp (plainDataHom O D n)) α → τ.Fits χ z α) ∧
    Iwasawa.IsPrimitive (MC.Xi D.B k.t k.j (1 : MatRep D.K.G (Fin 1) O) τ.T')

namespace OrdinaryEigenvalueData
variable (ζ : OrdinaryEigenvalueData 𝔜) (B : Bases O A) (V : ℕ → Ideal (𝔹 O D))

def IsOrd (τ : Line ζ.toKind S) (χ : τ.T.LevelClassGroup →* Oˣ) (G : Line.Fun O D) (z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ) (α : E.Λ) : Prop :=
  ∀ {R} (x : Tay E _ R) (h : Tay E (NormalisedHeckeRing 𝔜 S n) R), x.pt = z.comp (toK O D Empty n) → Above h.f x.f → x.sol.toPar = x.const.toPar →
    τ.Has χ x α (h.f ∘ ζ.ord S n τ.T') (G n 0 E R x α)

structure AtSpecialPoint (τ : Line ζ.toKind S) (χ : τ.T.LevelClassGroup →* Oˣ) (G : Line.Fun O D) (m : ℕ) (z : PlainUniversalRingEmpty O D (2 * D.b + 2 * D.b + 1) →ₐ[O] E.Λ) (α : E.Λ) : Prop where
  tie : (τ.toRatio χ G).RootInFirstSummand V S m 0 z α
  closed : ∀ b ∈ [0, D.N], (τ.toRatio χ G).Closed V S m b (B.P 0 _ b S) z α
  closed₁ : (τ.toRatio χ G).Closed V S m 0 (B.P 0 (2 * D.b) 0 S) (z.comp (subSolutionHom O D _ 0 _)) α
  ord : ζ.IsOrd τ χ G z α
  ord₁ : ζ.IsOrd τ χ G (z.comp (subSolutionHom O D _ 0 (2 * D.b))) α
  crit : ∀ {R} (x : Tay E _ R), x.pt = (z.comp (subSolutionHom O D _ 0 (2 * D.b))).comp (toK O D Empty _) → onC V S m _ 0 ≤ x.ker →
    ∀ θ, ζ.Crit S x θ → τ.Has χ x α (θ τ.T') (G _ 0 E R x α)

def IsFun : Prop := ∀ m > 0, ∀ r ≥ 2 * D.N, ∀ᶠ S in high A, ∃ f ∉ B.Z 0 (2 * D.b) 0 S,
  let Ok {E : Scal O} (z : _ →ₐ[O] E.Λ) := IsLocalHom z ∧ B.Z 0 (2 * D.b) 0 S ≤ RingHom.ker z ∧ z f ≠ 0
  (∀ {E : Scal O} {R} (z) (x : Tay E (PlainUniversalRingEmpty O D (2 * D.b)) R), Ok z → x.pt = (z.comp (subSolutionHom O D _ 0 _)).comp (toK O D Empty _) → onC V S m _ 0 ≤ x.ker → ∃ θ, ζ.Crit S x θ) ∧
  ∀ (τ : Line ζ.toKind S) (χ), τ.FitsAll χ B r → ∃ G, (∀ n < r, ∀ b, IsSeg D 0 n b → (τ.toRatio χ G).Sound V S m b B n) ∧
    ∀ {E : Scal O} (z : _ →ₐ[O] E.Λ) (α), Ok z → τ.Fits χ z α → IsRoot τ.q ((z.comp (subSolutionHom O D _ 0 (2 * D.b))).comp (plainDataHom O D _)) α →
      ζ.AtSpecialPoint B V τ χ G m z α

structure IsProd (S : D.K.Lev) : Prop where
  t_mem : ∀ n < 3 * D.N, ∀ j : Fin n, (uS O D.K n).t j ∈ Cond.locus { zero := {j.1} } (𝔜.pt 0 n) S
  meas : ∀ {E : Scal O} {R n} (τ : Line ζ.toKind S) (h : Tay E (NormalisedHeckeRing 𝔜 S n) R), n < 3 * D.N → D.N ∣ n + 1 →
    IsLocalHom (h.pt.comp (Algebra.algHom O (𝕋 O D.K n) _)) →
    IsMeas (h.f ∘ ζ.ord S n τ.T')
  norm : ∀ {E : Scal O} {R n} (τ : Line ζ.toKind S) (h : Tay E (NormalisedHeckeRing 𝔜 S n) R), n < 3 * D.N → D.N ∣ n + 1 →
    IsLocalHom (h.pt.comp (Algebra.algHom O (𝕋 O D.K n) _)) → let Q := ((uT O D.K n).map (h.f.comp (Algebra.algHom O _ _))).Q τ.q
    ∀ χ α, Line.IsSmall χ → Simple Q α → integ (h.f ∘ ζ.ord S n τ.T') (τ.twist χ Q α) = 0
  face : ∀ {E : Scal O} {R n} (τ : Line ζ.toKind S) (c : Cut n) (h : Tay E (NormalisedHeckeRing 𝔜 S n) R) (h₁ h₂), n < 3 * D.N → D.N ∣ c.k + 1 → D.N ∣ c.k' + 1 →
    OnFace c h h₁ h₂ → ∀ ψ : τ.T'.LevelClassGroup →* R, IsCont E.Λ ψ → ∃ u, IsUnit u ∧
    let I := integ (h.f ∘ ζ.ord S n τ.T'); let I₁ := integ (h₁.f ∘ ζ.ord S _ τ.T'); let I₂ := integ (h₂.f ∘ ζ.ord S _ τ.T')
    I ψ = u * (I₁ ψ * I₂ ψ) ∧ ∀ ξ : τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p], MC.Tame ζ.X.set ∅ ξ →
      let F g := padicIntHom p O (ξ g).toAdd • ψ g
      I F = u * (I₁ F * I₂ ψ + I₁ ψ * I₂ F)

section
variable {ζ} (τ : Line ζ.toKind S) {I : Type} (χ : I → τ.T.LevelClassGroup →* Oˣ) (𝓡 : Submodule E.κ (I → E.W))
def CoordinatesMem (g : I → R ⊗[E.κ] E.W) : Prop := ∀ l : R →ₗ[E.κ] E.κ, (fun i => TensorProduct.lid _ _ (l.rTensor _ (g i))) ∈ 𝓡
def GoodAt (x : Tay E (PlainUniversalRingEmpty O D n) R) (α : E.Λ) (θ : Meas R τ.T'.LevelClassGroup) : Prop := ∃ g, CoordinatesMem 𝓡 g ∧ ∀ i, τ.Has (χ i) x α θ (g i)
def GoodOrd (z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ) (α : E.Λ) : Prop := ∀ {R} (x : Tay E _ R) (h : Tay E (NormalisedHeckeRing 𝔜 S n) R), x.pt = z → Above h.f x.f →
  x.sol.toPar = x.const.toPar → GoodAt τ χ 𝓡 x α (h.f ∘ ζ.ord S n τ.T')
end

variable (S) (m r : ℕ) (z z' : PlainUniversalRingEmpty O D (2 * D.b + 2 * D.b + 1) →ₐ[O] E.Λ) (x : Tay E (PlainUniversalRingEmpty O D (2 * D.b)) R)

def Spanned : Prop := ∀ (τ : Line ζ.toKind S) (α) (I : Type) (χ : I → _) (𝓡), (∀ i, τ.FitsAll (χ i) B r ∧ τ.Fits (χ i) z α) →
  IsRoot τ.q ((z.comp (subSolutionHom O D _ 0 (2 * D.b))).comp (plainDataHom O D _)) α →
  ¬ IsRoot τ.q ((z'.comp (subSolutionHom O D _ D.N (2 * D.b))).comp (plainDataHom O D _)) α →
  GoodOrd τ χ 𝓡 z' α → (∀ {R} (y : Tay E _ R), y.pt = x.pt.comp (toK O D Empty _) → onC V S m _ 0 ≤ y.ker → y.sol.δ = y.const.δ →
    ∀ θ, ζ.Crit S y θ → GoodAt τ χ 𝓡 y α (θ τ.T')) → CoordinatesMem 𝓡 fun i => τ.Γ (χ i) x.sol.mat α

def Agrees : Prop := parallelPartIdeal V S m _ 0 ≤ x.ker ∧ (∀ v ∉ DistinguishedWildPrimes D, x.sol.δ v = x.const.δ v) ∧ ∃ θ, ζ.Crit S (x.comp (toK O D Empty _)) θ ∧
  ∀ (τ : Line ζ.toKind S) (χ α), τ.FitsAll χ B r → τ.Fits χ z α → IsRoot τ.q ((z.comp (subSolutionHom O D _ 0 (2 * D.b))).comp (plainDataHom O D _)) α →
    τ.Has χ x α (θ τ.T') (τ.Γ χ x.sol.mat α)

def HasTestPoints (v₀ : PlainLocalUniversalRing O D Empty (2 * D.b) →ₐ[O] C) : Prop :=
  ∃ X : Set (PlainUniversalRingEmpty O D (2 * D.b)), X.Countable ∧ (∀ 𝔓 ∈ B.fibre S (RingHom.ker v₀), Disjoint X 𝔓) ∧
  ∀ (N : Num O C) (z : PlainUniversalRingEmpty O D (2 * D.b + 2 * D.b + 1) →ₐ[O] N.Λ) (c : _ →ₐ[O] N.Λ) (v : D.K.Prime), v.place ∈ A.set → B.Z 0 _ 0 S ≤ RingHom.ker z →
    SpansAt (fun g : D.Γ => (uP O D Empty _).r g) ⊤ (RingHom.ker z) → (∀ j, j.1 ≠ 2 * D.b → z ((uP O D Empty _).t j) ≠ 0) →
    Apart (E := N.E) (frob v) z → B.General S v₀ X (z.comp (subSolutionHom O D _ 0 _)) → B.General S v₀ X c →
    ∀ u : DistinguishedWildPrimes D, up u.1.1 = ζ.dual → ∀ k : ℕ, ∃ j : ℤ, ∀ z', Apart (E := N.E) (frob v) z' →
      Linked (E := N.E) 𝔜 S u (p ^ k * j) c (z.comp (toK O D Empty _)) z' →
      ∀ (m r) (R : ArtinLocalAlgebra C) (x : Tay N.E _ R), x.pt = z.comp (subSolutionHom O D _ 0 _) → plainSolutionIdeal O 0 D.F S ≤ x.ker →
        x.sol.δ u = x.const.δ u ∧ ζ.Spanned (E := N.E) S B V m r z z' x ∨ ζ.Agrees (E := N.E) S B V m r z x →
        ∀ π : LocalGroupEmbedding u, π.Periods C (x.sol.block D 0)
end OrdinaryEigenvalueData

structure Input (B : Bases O A) (V : ℕ → Ideal (𝔹 O D)) (ζ : Bool → OrdinaryEigenvalueData 𝔜) (Gen : Set (PlainLocalUniversalRing O D Empty (2 * D.b) →ₐ[O] C)) : Prop where
  under : B.Under 𝔜
  dual : ∀ s, (ζ s).dual = s
  isFun : ∀ s, (ζ s).IsFun B V
  isProd : ∀ s, ∀ᶠ S in high A, (ζ s).IsProd S
  gen : ∀ v₀ ∈ Gen, Module.Finite O v₀.range ∧ genericParallelLegIdeal O D ≤ RingHom.ker v₀ ∧ HasLocalConditionAtP ((uB O D).map (v₀.comp (blockAlgHom O D)))
  dense : ∀ g : ℕ → PlainLocalUniversalRing O D Empty (2 * D.b), (∀ i, g i ∉ genericParallelLegIdeal O D) → ∃ v₀ ∈ Gen, ∀ i, v₀ (g i) ≠ 0
  existsTestSequence : ∀ s, ∀ᶠ S in high A, ∃ g : ℕ → PlainLocalUniversalRing O D Empty (2 * D.b), (∀ i, g i ∉ genericParallelLegIdeal O D) ∧
    ∀ v₀ ∈ Gen, (∀ i, v₀ (g i) ≠ 0) → (ζ s).HasTestPoints S B V v₀

end ArtinAllFields.EF.LocalAtP
