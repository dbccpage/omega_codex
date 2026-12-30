import Gln.ArtinConjecture.AllFields.Lifts.WordAlgebra.Defs
import Gln.ArtinConjecture.AllFields.Lifts.Patterns.LiftDefs
import Gln.ArtinConjecture.AllFields.Lifts.MeasureGerms.Defs
import Gln.ArtinConjecture.AllFields.Lifts.Hypotheses
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearForms
noncomputable section
namespace ArtinAllFields.GaloisLifts.TwistRingValuations
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing CyclicPatchedModules Gal WordAlgebraLifts
open LiftingRing (𝒴 pt)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : LiftingRing.Base F} {S : F.Lev} {n : ℕ} {O Γ B κ 𝒪 Λ C A R k : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing B] [IsCNL B] [Field κ] [CommRing 𝒪] [CommRing Λ] [Algebra 𝒪 Λ]
  [CommRing C] [CommRing A] [CommRing R] [Field k] {Pa : Patched E O}

variable (Pa) in
def dn (δ : S.Tor (n + 1) →ₜ* Γ) (l : Letter S O Γ) : Letter S O Γ := ⟨conv (shift (δ.comp (S.glob (.last n))) (Pa.katz S)) l.1, l.2.conv _⟩

structure _root_.ArtinAllFields.GaloisLifts.LiftPatterns.Loc.IsRegSeed (x : LiftPatterns.Loc b.null n k) : Prop where
  st : x.IsSt ⊥ 0
  apart : ∀ w (I J : Finset (Fin (n + 1))), I.card = J.card → ∏ i ∈ I, x.u w i = ∏ i ∈ J, x.u w i → I = J

theorem _root_.ArtinAllFields.GaloisLifts.LiftPatterns.Loc.IsRegSeed.of_ker {x : LiftPatterns.Loc b.null n R} {f : R →+* k} {f' : R →+* κ} (h : (x.map f).IsRegSeed) (l : ∀ a, f' a = 0 → f a = 0)
    (st : (x.map f').IsSt ⊥ 0) : (x.map f').IsRegSeed := ⟨st, fun w I J c e => h.2 w I J c <| by
  have := l (∏ i ∈ I, x.u w i - ∏ i ∈ J, x.u w i)
  simp only [map_sub, map_prod, sub_eq_zero] at this
  exact this e⟩

variable (b S n Γ B κ Pa) in
structure Site where
  δ : S.Tor (n + 1) →ₜ* Γ
  ρ : Γ →ₜ* S.Tor (n + 1)
  χ : S.LevelClassGroup →ₜ* Γ
  x : Pt O Γ B
  r : B →+* κ
  o : 𝒴 n b S →+* κ
  o' : 𝒴 (n + 1) b S →+* κ
  S₁ : F.Lev
  φ : b.null → F.G
  z₁ : List (S₁.LevelClassGroup → Iwasawa O Γ)
  z : FreeMonoid (Letter S O Γ)
  e : (HeckeCohomologyModule S Pa δ x).E
  inputs : ∃ Th : Theory E O, Inputs Pa Th
  baseCondition₂ : StandingHypotheses₃ S Pa δ x
  f1 : F.F1
  deep : ∃ w ∈ S, w.IsDeep F.G
  polar : S.Polar
  polar₁ : S₁.Polar
  fixed : ∀ v ∈ S.primes, ¬ Wild v → ¬ Deep v → v.place.IsFixed
  frobs : LiftPatterns.IsFrobeniusFamily b φ
  ρ_δ : ∀ t, ρ (δ t) = t
  ρ_χ : ∀ c, ρ (χ c) = 1
  surj : Function.Surjective r
  trunc : LiftingRing.IsTrunc o' o
  null : LiftingRing.IsNull S₁ o
  null' : LiftingRing.IsNull S₁ o'
  unob : ∃ G S₀, LiftingRing.IsUnobstructed₄ G S₀ o ∧ LiftingRing.IsUnobstructed₄ G S₀ o'
  big : ∀ v ∈ b.null, 2 * (n + 1) < LiftingRing.Δ v
  centre : ((x.map r).pull δ).zp = LiftingRing.sumPt o S
  next : ((x.map r).pull χ).zp = (LiftingRing.sumPt o' S).pull (S.glob (.last _))
  cont : ∃ (A : Type) (_ : CommRing A) (_ : IsCNL A) (j : A →+* κ) (x₀ : Pt O Γ A) (f : 𝒴 (n + 1) b S →+* A),
    IsLocalHom x₀ ∧ IsLocalHom f ∧ x₀.map j = x.map r ∧ j.comp f = o'
  unit : ∀ l ∈ z.toList, IsUnit (x (integ (Pa.tail δ le_rfl 0) l.1))
  le : S₁ ≤ S
  adapted : Pa.IsAdapted (δ.comp (S₁.toTor S _ le_rfl)) x.centre x.centre z₁
  lift : List.Forall₂ (fun l l' => WordAlgebraLifts.IsLift δ le l l'.1) z₁ z.toList
  isFitting : IsFit B ((HeckeCohomologyModule S Pa δ x).act (mon B z)) e

namespace Site
variable (X : Site b S n Γ B κ Pa)

abbrev M := HeckeCohomologyModule S Pa X.δ X.x
def t : Γ →* B := (X.x : Iwasawa O Γ →+* B).toMonoidHom.comp (of O)
def frob (w : b.null) (i : Fin (n + 1)) : Γ := X.δ (S.emb i (S.loc w.1.place (X.φ w)))
def diamondElement₃ (w : b.null) (i : Fin (n + 1)) : Γ := X.δ (S.emb i (S.loc w.1.place (tau w.1)))
def off : Set Γ := {γ | ∀ v : S.primes, v.1 ∈ b.null → ∀ i, S.proj v (X.ρ γ i) = 1}
def eig (l : Letter S O Γ) : B := X.x (integ (Pa.tail X.δ le_rfl 0) l.1)
abbrev δ₁ : X.S₁.Tor (n + 1) →ₜ* Γ := X.δ.comp (X.S₁.toTor S _ le_rfl)
abbrev sph (w : FreeMonoid (Letter S O Γ)) := wd Pa X.δ₁ (X.S₁.ends (fun _ => true) _) w

structure Plain [IsLocalRing R] (g : B →+* R) : Prop where
  char : (p : R) ∈ maximalIdeal R
  interior : X.S₁.IsInterior (((X.x.map g).pull X.δ₁).map (residue R)).chr
  apart : ∀ w, Function.Injective fun i => residue R (g (X.t (X.frob w i)))

def IsMeas (v : X.M.E → C) (θ : Iwasawa C S.LevelClassGroup) : Prop := ∀ f (l : Letter S O Γ), S.IsFn f → l.1 = divBy O X.χ f → S.int θ f = v (X.M.Z l)

structure Below (X' : Site b S (n + 1) Γ B κ Pa) : Prop where
  x : X.x = X'.x
  r : X.r = X'.r
  δ : X.δ = X'.δ.comp (S.trunc _)
  ρ : ∀ γ i, X.ρ γ i = X'.ρ γ i.castSucc
  z : X.z = X'.z.map (dn Pa X'.δ)

end Site

def IsUniversalLiftMeasure (Ξ : Iwasawa (𝒴 n b S) S.LevelClassGroup) : Prop := ∃ ρ : MatRep F.G (Fin (n + 1)) (𝒴 n b S), ⇑ρ = (LiftingRing.universalLift n b S).mat ∧ MeasureGerms.IsXi (𝒴 n b S) S ρ Ξ

variable (S) in
def classesKilledByTypedTwists : Set S.LevelClassGroup := S.art '' {a | IsOfFinOrder a ∧ ∀ v : S.primes, ¬ Wild v.1 → ¬ Deep v.1 → S.proj v a ^ F.q = 1}

variable [Algebra (WittVector p κ) 𝒪]

variable (𝒪 Λ) in
structure Fam (X : Site b S n Γ B κ Pa) where
  f : 𝒴 n b S →+* Λ
  r : Λ →+* κ
  ξ : Γ →* Λ
  ω : b.null → Fin (n + 1) → 𝒪
  roots : ∀ v ∈ S.primes, ¬ Wild v → ¬ Deep v → ∃ ζ : 𝒪, IsPrimitiveRoot ζ (LiftingRing.Δ v)
  r_witt : ∀ w : WittVector p κ, r (algebraMap 𝒪 Λ (algebraMap _ 𝒪 w)) = WittVector.constantCoeff w
  r_f : r.comp f = X.o
  r_ξ : ∀ γ, r (ξ γ) = X.r (X.t γ)
  chars : ∀ v ∈ X.S₁.primes, LiftingRing.CharsAt (pt f) (ξ.toHomUnits.comp X.δ.toMonoidHom) v
  typed : ∃ t : Γ →* 𝒪, (∀ γ, X.ρ γ = 1 → IsOfFinOrder γ → ξ γ = algebraMap 𝒪 Λ (t γ)) ∧ ∀ c ∈ classesKilledByTypedTwists S, t (X.χ c) = 1
  type : (LiftPatterns.base b X.φ (pt f)).IsType ω

variable {X : Site b S n Γ B κ Pa} (Y : Fam 𝒪 Λ X)

namespace Fam

abbrev base : LiftPatterns.Base b.null n Λ := LiftPatterns.base b X.φ (pt Y.f)

structure IsPoint [IsLocalRing R] (y : LiftPatterns.AmbientPatternRing n b.null Λ →+* R) : Prop where
  char : (p : R) ∈ maximalIdeal R
  on : Y.base.OnY Y.ω (.last n) y
  moves : ((Y.base.loc y).map (residue R)).Moves (.last n)

structure IsPair (q : Pt (𝒴 n b S) S.LevelClassGroup Λ) : Prop where
  lift : q.comp (algebraMap _ _) = Y.f
  chr : ∀ c, q (of _ c) = Y.ξ (X.χ c⁻¹)
  range : (Y.r.comp q).range ≤ X.o'.range

end Fam

variable (b S n 𝒪 Λ C) in
def twists [Algebra Λ C] : Ideal (Iwasawa C S.LevelClassGroup) := augIdeal C (classesKilledByTypedTwists S) ⊔ .span (.range fun w : b.null => (of C (S.toCl (tau w.1)) - 1) ^ (LiftingRing.Δ w.1 - (n + 1))) ⊔
  .span ((fun a => algebraMap C _ (algebraMap Λ C (algebraMap 𝒪 Λ a))) '' nonunits 𝒪)

variable (C) [IsLocalRing C] [Algebra Λ C]

structure Label where
  g : B →+* C
  v : X.M.E →ₛₗ[g] C
  res : ∀ a l, X.r a = Y.r l → g a - algebraMap Λ C l ∈ maximalIdeal C
  off : ∀ γ ∈ X.off, g (X.t γ) = algebraMap Λ C (Y.ξ γ)
  dia : ∀ w i, g (X.t (X.diamondElement₃ w i)) = algebraMap Λ C (algebraMap 𝒪 Λ (Y.ω w i))
  one : v 1 = 1
  mul : ∀ a a', v (a * X.e * a') = v a * v a'
  eis : ∃ c : Oˣ, ∀ f, v (X.M.act f) - g (FreeAlgebra.lift B (fun l => X.x (algebraMap O _ c) * X.eig l) f) ∈ maximalIdeal C
  hecke : ∀ (t : HeckeCoefficientIndex₂ S) (φ : F.G), t.1.1.IsFrob F.G φ → v (X.M.T t) = algebraMap Λ C (((pt Y.f).mat φ).charpolyRev.coeff t.2)

structure Value extends Label C Y where
  val : ∀ {R : Type} [CommRing R] [IsLocalRing R] {y : _ →+* R}, Y.IsPoint y → C →+* R
  val_base : ∀ {R : Type} [CommRing R] [IsLocalRing R] {y : _ →+* R} (h : Y.IsPoint y) l, val h (algebraMap Λ C l) = y (.C l)
  nat : ∀ {R R' K : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] [CommRing K] {y y'} (q : R →+* K) (q' : R' →+* K)
    (h : Y.IsPoint y) (h' : Y.IsPoint y'), q.comp y = q'.comp y' → q.comp (val h) = q'.comp (val h')
  frob : ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsDomain R] {y : _ →+* R} (h : Y.IsPoint y) {π}, Y.base.IsPatternLocusPoint p π (.last n) false y →
    ∀ w i, val h (g (X.t (X.frob w i))) = (Y.base.loc y).u w i
  katz : ∀ [PComplete p (𝒴 n b S)] {q Ξ}, Y.IsPair q → IsUniversalLiftMeasure Ξ → ∀ a a', ∃ θ u, X.IsMeas (fun Z => v (X.M.act a * Z * X.M.act a')) θ ∧
    θ - u * mapCoeff _ (algebraMap Λ C) (q.taylor Ξ) ∈ twists b S n 𝒪 Λ C ∧ (IsUnit (v (X.M.act (a * a'))) → IsUnit u)
  flat : ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsDomain R] {y : _ →+* R} (h : Y.IsPoint y), Y.base.IsPatternLocusPoint p ⊥ (.last n) true y →
    ∀ {I s}, OperatorCalculus.Defines X.x (maximalIdeal B) (Pa.on X.δ₁ (fun _ => true) X.z₁) (CyclicPatchedModules.topDeg F (n + 1)) I s →
      (∀ a ∈ I, val h (g a) = 0) ∧ ∀ w, val h (v (X.M.act (mon B w))) = val h (g (s (X.sph w)))
  seed : ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] {y : _ →+* R} (h : Y.IsPoint y), ((Y.base.loc y).map (residue R)).IsRegSeed →
    ∀ j, j = (val h).comp g → Pa.toEnds.IsPointOfLocus (fun _ => true) ((X.x.map j).pull X.δ) ∧
      ∀ z u, Pa.IsSeedWord X.δ (X.x.map j).centre z → (∀ w, OperatorCalculus.Val (X.x.map j) (Pa.on X.δ (fun _ => true) z) (CyclicPatchedModules.topDeg F (n + 1)) (wd Pa X.δ _ w) (u w)) →
        ∀ ε, X.M.act ε = X.e → IsUnit (form j u ε) ∧ ∀ f, form j u (ε * f * ε) = form j u ε * val h (v (X.M.act f))

end ArtinAllFields.GaloisLifts.TwistRingValuations
