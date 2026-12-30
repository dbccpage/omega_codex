import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.OperatorZeta
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Hypotheses
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔜 : Chain O A} {𝔈 : L.Loc.Curve p}
  [Fact (7 ≤ p)]

variable (D n) in
def twistedWeights₂ (j : ℤ) (i : Fin (n + 1)) : ℤ := D.h (Fin.ofNat _ i) + if i + D.N ≤ n then |j| else 0

section
variable (ζ : OrdinaryEigenvalueData 𝔜) {σ : Site ζ.toKind u} {P : Pt S N B} {i : Fin D.N} {b : ℤ} (M : L.Loc.Model 𝔈 σ.v.K) (c : Test σ P i b) (j : ℤ) (z : PlainUniversalRingEmpty O D n →ₐ[O] N.Λ)

structure Centre where
  [alg : Algebra (L.Loc.Z2 p) N.Λ]
  z2 : ∀ a, (alg.algebraMap a).1 = algebraMap (PadicAlgCl p) C a.1
  Θ : MC.Sys D.K N.Λ
  val : ∃ h : NormalisedHeckeRing 𝔜 S n →ₐ[O] N.Λ, Above h z ∧ ∀ T, (ζ.X ⊔ S).DeepLE T → meas (Θ T) = h ∘ ζ.ord S n T
  ρ : MatRep D.K.G (Fin (n + 1)) N.Λ
  ρ_eq : ∀ g, ρ g = ζ.rep ((uP O D Empty n).map z).mat g
  norm : ∀ T T' (l : T ≤ T'), (ζ.X ⊔ S).DeepLE T → T.DeepLE T' → MC.down l (Θ T') = MC.euler ρ T T' * Θ T
  ω : N.Λˣ
  ω_eq : algebraMap N.Λ _ ω = Companions₂.determinantAtP σ.v ρ
  low : Companions₂.Often σ.𝒯 (wildLev D.K) (ζ.X ⊔ S) fun T r => Companions₂.HasOrderLEAlong M (twistedWeights₂ D n j) (Companions₂.determinantAtP σ.v ρ) (r.edge ζ.t M (twistedWeights₂ D n j) (Θ T)) P.ι c.γ c.first.toNat

variable {ζ M c j z}
structure Centre.Model (Z : Centre ζ M c j z) (η : σ.𝒯.G →* R) (θ : ∀ T : D.K.Lev, Meas R T.LevelClassGroup) where
  Λ : Type
  [i₁ : CommRing Λ] [i₂ : CA.IsCNL Λ] [i₃ : PComplete p Λ] [i₄ : Algebra N.E.Λ Λ] [i₅ : Module.Finite N.E.Λ Λ] [i₆ : Module.Free N.E.Λ Λ] [i₇ : Algebra (L.Loc.Z2 p) Λ]
  z2 : ∀ a, algebraMap (L.Loc.Z2 p) Λ a = algebraMap N.E.Λ Λ (Z.alg.algebraMap a)
  out : Λ →ₐ[N.E.Λ] R
  e : Λ →+* N.Λ
  [loc : IsLocalHom e]
  nil : ∀ a, IsNilpotent (a - algebraMap N.E.Λ Λ (e a))
  s : ℕ
  Θ : MC.Sys D.K Λ
  eq : ∀ T, (ζ.X ⊔ S).DeepLE T → (Iwasawa.IsPrimitive (MC.Xi D.B ζ.t ζ.j (1 : MatRep D.K.G (Fin 1) O) T) → out ∘ meas (Θ T) = p ^ s • θ T) ∧
    MC.measureRingMap e (Θ T) = p ^ s • Z.Θ T
  η' : σ.𝒯.G →* Λˣ
  η_eq : ∀ g, out (η' g) = η g ∧ e (η' g) = 1
  φ : GL (Fin (n + 1)) σ.v.K → Λ
  cont : EF.Op.IsCont (IsLocalRing.maximalIdeal Λ) φ
  ω : Λˣ
  ext : ∀ T, (ζ.X ⊔ S).DeepLE T → ∀ (𝒯 : An.Torus σ.v.K) (π) (pr : 𝒯.G →ₜ* σ.𝒯.G), 𝒯.IsGlobalTwistAt T π → pr.comp 𝒯.S.π = σ.𝒯.S.π →
    ∀ x : An.BanachAlgebraPoint p Λ C, Module.Finite C x.A → (∀ a : N.Λ, x.baseRingHom₂ (algebraMap N.E.Λ Λ a) = algebraMap C _ a) →
    ∃ f, 𝒯.Continues M ζ.t b φ ω (MC.tw (η'.comp pr.toMonoidHom) (Iwasawa.push _ π (Θ T))) x f ∧
      (c.first → ∀ χ : Chars 𝒯.G C, χ.comp 𝒯.S.π = c.γ.χ.comp σ.𝒯.S.π → f χ = 0) ∧
      letI := Z.alg
      ∀ (x' : An.BanachAlgebraPoint p N.Λ C) (r : x.A →A[C] x'.A), (∀ a, r (x.ι a) = x'.ι (MC.𝕆.map e a)) →
        𝒯.Continues M ζ.t b (An.ref N.Λ (twistedWeights₂ D n j)) Z.ω (p ^ s • Iwasawa.push _ π (Z.Θ T)) x' (r ∘ f)
end

open Pat (OO)
variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [MC.Ints p W] [MC.Fits p W] [Algebra (OO W) C] {𝔨 : MC.GlobalChoices₂ D.B}

variable (C) in
structure Real (X : Rat.Ctx W A) (𝔬 : MC.FieldChoices 𝔨 X.𝔱.𝔫) (k : Kind (OO W) D) : Prop extends Ok C k where
  ctx : X.Ok
  inp : MC.Inputs
  bd : X.Bounded (Companions₂.zetaOfOperator 𝔬 k.dual) k
  dual : k.dual = 𝔨.s
  t : k.t = 𝔨.s
  X_eq : k.X = 𝔬.X
  const : ∀ a : W, MC.const W C a = algebraMap ℂ_[p] C (MC.Ints.e a)
  j : ∀ u a, MC.Ints.e (p := p) (X.𝔱.j u a) = (a : PadicAlgCl p)
  big : Nonempty (Companions₂.Big D W)
  [fin : Module.Finite (L.Op.Witt p) W]

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂
