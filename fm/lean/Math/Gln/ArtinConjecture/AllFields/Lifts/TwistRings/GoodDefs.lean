import Gln.ArtinConjecture.AllFields.Lifts.TwistRings.Defs
import Gln.ArtinConjecture.AllFields.Lifts.TwistRings.IwasawaSubstitution
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.Representability
noncomputable section
namespace ArtinAllFields.GaloisLifts.TwistRingValuations
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing CyclicPatchedModules Gal WordAlgebraLifts
open LiftingRing (𝒴 pt)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : LiftingRing.Base F} {S : F.Lev} {n : ℕ} {O Γ B κ 𝒪 Λ C A R k : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing B] [IsCNL B] [Field κ] [CommRing 𝒪] [CommRing Λ] [Algebra 𝒪 Λ]
  [CommRing C] [CommRing A] [CommRing R] [Field k] {Pa : Patched E O}
  [CharP κ p] [IsAlgClosed κ] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra (WittVector p κ) 𝒪] [Module.Finite (WittVector p κ) 𝒪] [LiftPatterns.IsCoef 𝒪 p] [IsCNL Λ]
  {X : Site b S n Γ B κ Pa} {Y : Fam 𝒪 Λ X}

variable (X) in
def Site.ArtinianPointsOnSeedModule [IsLocalRing A] (g : B →+* A) : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (q : A →+* R) [IsLocalHom q],
  Pa.toEnds.IsPointOfLocus (fun _ => true) ((X.x.map (q.comp g)).pull X.δ)

variable (Pa) in
def DividesThetaOfSeedWords [IsLocalRing A] (δ : S.Tor (n + 1) →ₜ* Γ) (χ : S.LevelClassGroup →ₜ* Γ) (x : Pt O Γ A) (ξ : A) : Prop := ∀ z, Pa.IsSeedWord δ x.centre z →
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (q : A →+* R) [IsLocalHom q] r,
    OperatorCalculus.Val (x.map q) (Pa.on δ (fun _ => true) z) (CyclicPatchedModules.topDeg F (n + 1)) ((Pa.ch δ).Z _ S (divBy O χ 1)) r → q ξ ∣ r

variable (X) in
def Site.CharacterQuotientCondition [IsLocalRing A] (g : B →+* C) (Ψ : Iwasawa C S.LevelClassGroup →+* A) (ξ : A) : Prop :=
  DividesThetaOfSeedWords Pa ((ContinuousMonoidHom.inl Γ S.LevelClassGroup).comp X.δ) (X.χ.prod (ContinuousMonoidHom.id S.LevelClassGroup)⁻¹) (((X.x.map g).germ S.LevelClassGroup).map Ψ) ξ

variable (Y) in
structure Fam.Lands [IsLocalRing A] (y : LiftPatterns.AmbientPatternRing n b.null Λ →+* A) (g : B →+* A) : Prop where
  point : Y.IsPoint y
  st : ((Y.base.loc y).map (residue A)).IsSt ⊥ 0
  top : ∃ g₁ : B →+* Λ, Y.r.comp g₁ = X.r ∧ ∀ a, g a - y (.C (g₁ a)) ∈ maximalIdeal A
  off : ∀ γ ∈ X.off, g (X.t γ) = y (.C (Y.ξ γ))
  dia : ∀ w i, g (X.t (X.diamondElement₃ w i)) = y (algebraMap 𝒪 _ (Y.ω w i))
  frob : ∀ (k : Type) [Field k] (q : A →+* k), (p : k) = 0 → (∀ w i, q (g (X.t (X.frob w i))) = q ((Y.base.loc y).u w i)) ∧
    ∀ v ∈ S.primes, LiftingRing.CharsAt ((pt Y.f).map ((q.comp y).comp MvPolynomial.C)) ((X.x.map (q.comp g)).pull X.δ).chr v
  on : X.ArtinianPointsOnSeedModule g
  hecke : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (q : A →+* R) [IsLocalHom q], ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → ∀ i,
    (Pa.toEnds.hecke ((X.x.map (q.comp g)).pull X.δ) (F.prime w)).coeff i = q (y (.C (((pt Y.f).mat φ).charpolyRev.coeff i)))

structure Flat [IsCNL C] [PComplete p C] (φ : b.null → F.G) (u : b.null × Fin (n + 1) → C) (Ξ β : Iwasawa C S.LevelClassGroup) (𝔮 : Ideal C) : Prop where
  coord : IsCoord p (.range fun w => S.toCl (φ w)) β
  euler : Ξ - β * ∏ α : b.null × Fin (n + 1), (of C (S.toCl (φ α.1))⁻¹ - algebraMap C _ (u α)) ∈ 𝔮.map (algebraMap C _) ⊔ tors C S.LevelClassGroup
  node : ∀ α : b.null × Fin (n + 1), ∃ 𝔫 : Ideal (Iwasawa C S.LevelClassGroup), 𝔫.IsPrime ∧ 𝔫.comap (algebraMap C _) = 𝔮 ∧ β ∈ 𝔫 ∧
    of C (S.toCl (φ α.1))⁻¹ - algebraMap C _ (u α) ∈ 𝔫 ∧ (∀ α', of C (S.toCl (φ α'.1))⁻¹ - algebraMap C _ (u α') ∈ 𝔫 → α'.1 = α.1) ∧
    Ξ ∉ 𝔮.map (algebraMap C _) ⊔ augIdeal C (classesKilledByTypedTwists S ∪ {c | ∃ v ∈ S.primes, ¬ Wild v ∧ ¬ Deep v ∧ v ≠ α.1 ∧ c = S.toCl (tau v)}) ⊔ 𝔫 ^ 2

variable (Y) in
structure Fam.Good : Prop where
  free : Y.base.IsFree 𝒪 p
  inner : ∀ (k : Type) [Field k] (y : LiftPatterns.AmbientPatternRing n b.null Λ →+* k), RingHom.ker y = Y.base.zIdeal p ⊥ (.last n) true →
    ∀ T, X.S₁ ≤ T → LiftPatterns.Inner T ((pt Y.f).map (y.comp MvPolynomial.C))
  flat : ∀ {q Ξ}, Y.IsPair q → IsUniversalLiftMeasure Ξ → ∀ (C : Type) [CommRing C] [IsCNL C] [PComplete p C] (y : LiftPatterns.AmbientPatternRing n b.null Λ →+* C), (y.comp MvPolynomial.C).Finite →
    ∀ (𝔮 : Ideal C) [𝔮.IsPrime] π, 𝔮.comap y = Y.base.zIdeal p π (.last n) true →
      ∃ β, Flat X.φ (fun α => y (.C (Y.ξ (X.χ (S.toCl (X.φ α.1))⁻¹))) * y (.X (.inl α))) (mapCoeff _ (y.comp MvPolynomial.C) (q.taylor Ξ)) β 𝔮

structure Fam.Hom (Y : Fam 𝒪 Λ X) [Algebra 𝒪 R] (Y' : Fam 𝒪 R X) (ι : Λ →ₐ[𝒪] R) : Prop where
  r : ∀ l, Y'.r (ι l) = Y.r l
  f : Y'.f = ι.toRingHom.comp Y.f
  ξ : ∀ γ ∈ X.off, Y'.ξ γ = ι (Y.ξ γ)
  ω : Y'.ω = Y.ω

variable (S) in
abbrev Shallow : Type := {v : S.primes // ¬ Wild v.1 ∧ ¬ Deep v.1}

variable (S) in
structure Split (φ : b.null → F.G) (G : Type) [CommGroup G] [TopologicalSpace G] where
  q : S.LevelClassGroup →ₜ* G
  s : G →ₜ* S.LevelClassGroup
  q_s : ∀ g, q (s g) = g
  s_q : ∀ w, s (q (S.toCl (φ w))) = S.toCl (φ w)
  gen : ∀ c, c / s (q c) ∈ Submonoid.closure (classesKilledByTypedTwists S ∪ .range fun v : Shallow S => (S.toCl (tau v.1.1))⁻¹)
  pow : ∀ v : Shallow S, S.toCl (tau v.1.1) ^ LiftingRing.Δ v.1.1 ∈ classesKilledByTypedTwists S ∧ ∃ a, LiftingRing.Δ v.1.1 = p ^ a
  chr : ∀ (M : Type) [CommMonoid M] (t : Shallow S → M), (∀ v, t v ^ LiftingRing.Δ v.1.1 = 1) →
    ∃ c : S.LevelClassGroup →* M, (∀ v, c (S.toCl (tau v.1.1))⁻¹ = t v) ∧ (∀ a ∈ classesKilledByTypedTwists S, c a = 1) ∧ ∀ g, c (s g) = 1
  free : IsFreeFamily p fun w => q (S.toCl (φ w))⁻¹

end ArtinAllFields.GaloisLifts.TwistRingValuations
