import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Continuation.Order
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Expansion
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.Purity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open Iwasawa
open An.Two.Aux
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T T' Z : F.Lev}
open scoped An
variable [Algebra (Z2 p) R] [IsDomain R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G ν R} {ι : 𝕆 R →+* C}

def eScal (𝒯 : Torus u.K) (ι : 𝕆 R →+* C) (r : T.LevelClassGroup →ₜ* 𝒯.G) (g : F.G) : C :=
  ι (MC.𝕆.of R ((MC.onePow R (MC.unitLog₂ (F.ε g) / 𝒯.d (r (T.toCl g)))).1))

def eFac (x : MatRep F.G ν R) (ι : 𝕆 R →+* C) (g : F.G) (c : C) : C := (1 - c • (x g).map (restrictToBase ι)).det

theorem eFac_finite (x : MatRep F.G ν R) (ι : 𝕆 R →+* C) (g : F.G) : {c : C | eFac x ι g c = 0}.Finite := by
  let P : Polynomial C := ((1 : Matrix ν ν (Polynomial C)) - (Polynomial.X : Polynomial C) • ((x g).map (restrictToBase ι)).map Polynomial.C).det
  have e : ∀ c : C, P.eval c = eFac x ι g c := fun c => by
    show Polynomial.evalRingHom c _ = _
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i k => ?_)
    simp [Matrix.one_apply, apply_ite, mul_comm c]
  have ne : P ≠ 0 := fun h => by
    have := e 0
    simp [h, eFac] at this
  exact (P.finite_setOf_isRoot ne).subset fun c hc => by
    show P.eval c = 0
    rw [e]; exact hc

def pull (l : T ≤ T') (d : S.DeepLE T) (r : CyclotomicRetraction 𝒯 (Gal.wildLev F) S T) : CyclotomicRetraction 𝒯 (Gal.wildLev F) S T' :=
  have e : ∀ g : F.G, Cl.map (K := F.G) (L := F.G) le_rfl l (T'.toCl g) = T.toCl g := fun g => ArtinAllFields.BaseChange₃.UniversalTwistPairs.map_toCl le_rfl l g
  ⟨⟨r.1.φ.comp (Cl.map le_rfl l), fun g => by
      show r.1.φ (Cl.map (K := F.G) (L := F.G) le_rfl l _) = _
      rw [e, r.1.here],
    ⟨fun v hv g hg => by
      show r.1.φ (Cl.map (K := F.G) (L := F.G) le_rfl l _) = 1
      rw [e, r.1.away.triv v hv g hg],
     fun v hv => absurd hv (Set.notMem_empty v)⟩⟩,
    fun g => by
      show 𝒯.d (r.1.φ (Cl.map (K := F.G) (L := F.G) le_rfl l _)) = _
      rw [e, r.2]⟩

theorem continues_pull (pt : IsPt p ι) {b : ℤ} {ω : Rˣ} {l : T ≤ T'} (d : S.DeepLE T) (r : CyclotomicRetraction 𝒯 (Gal.wildLev F) S T) {Θ : MC.𝔸 R T.LevelClassGroup} {Θ' : MC.𝔸 R T'.LevelClassGroup}
    (norm : down l Θ' = euler x T T' * Θ) {f : Chars 𝒯.G C → C}
    (c : 𝒯.an.Continues M t b (An.ref R w) ω (Iwasawa.push _ r.1.φ Θ) ⟨C, ι, pt⟩ f) :
    ∃ a : MC.𝕀 R 𝒯.G, 𝒯.an.Continues M t b (An.ref R w) ω (Iwasawa.push _ (pull l d r).1.φ Θ') ⟨C, ι, pt⟩
        (fun χ => ι 1 * ev (ι.comp (MC.𝕆.of R)) a χ * f χ) ∧
      ∀ χ : Chars 𝒯.G C, ev (ι.comp (MC.𝕆.of R)) a χ = ∏ v ∈ T'.primes \ T.primes, eFac x ι (Gal.frob v) (eScal 𝒯 ι r.1.φ (Gal.frob v) * χ (r.1.φ (T.toCl (Gal.frob v)))) := by
  let rep : MatRep F.G ν (MC.𝕀 R 𝒯.G) :=
    (((x.base R⟦X⟧).twist (((MC.onePow R).comp (MC.unitLog₂.comp F.ε)) / ((MC.onePow R).comp (𝒯.d.comp (r.1.φ.toMonoidHom.comp T.toCl.toMonoidHom))))).base (MC.𝕀 R 𝒯.G)).twist
      ((univChar R⟦X⟧ 𝒯.G).comp (r.1.φ.toMonoidHom.comp T.toCl.toMonoidHom))
  let a : MC.𝕀 R 𝒯.G := ∏ v ∈ T'.primes \ T.primes, (1 - rep (Gal.frob v)).det
  have entry : ∀ g, (universalTwist F.ε T.toCl.toMonoidHom x g).map (Iwasawa.push R⟦X⟧ r.1.φ) = (rep g).map (tw R 𝒯.d) := fun g => by
    refine Matrix.ext fun i k => ?_
    simp [universalTwist, rep, MatRep.twist, MatRep.base, univChar, tw_of, tw_alg, Iwasawa.push_of, div_eq_mul_inv]
    have one : algebraMap R⟦X⟧ (MC.𝕀 R 𝒯.G) (MC.onePow R (𝒯.d (r.1.φ (T.toCl g)))).1 *
        algebraMap R⟦X⟧ (MC.𝕀 R 𝒯.G) (MC.onePow R (𝒯.d (r.1.φ (T.toCl g))))⁻¹.1 = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    linear_combination (norm := ring1) -(Iwasawa.of R⟦X⟧ (r.1.φ (T.toCl g)) * algebraMap R⟦X⟧ (MC.𝕀 R 𝒯.G) (MC.onePow R (MC.unitLog₂ (F.ε g))).1 * algebraMap R⟦X⟧ (MC.𝕀 R 𝒯.G) (PowerSeries.C (x g i k))) * one
  have hE : Iwasawa.push (𝕆 R) r.1.φ (euler x T T') = MC.inc R _ (tw R 𝒯.d a) := by
    show Iwasawa.push (𝕆 R) r.1.φ (mapCoeff _ (MC.𝕆.of R) _) = mapCoeff _ (MC.𝕆.of R) _
    rw [push_mapCoeff]
    refine congrArg _ ?_
    show Iwasawa.push R⟦X⟧ r.1.φ (∏ v ∈ T'.primes \ T.primes, _) = tw R 𝒯.d (∏ v ∈ T'.primes \ T.primes, _)
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [AlgHom.map_det, RingHom.map_det, map_sub, map_sub, map_one, map_one]
    exact congrArg (fun A => (1 - A).det) (entry _)
  refine ⟨a, ?_, fun χ => ?_⟩
  · obtain ⟨e, α, z, hz, hu, q⟩ := id c
    have := c.smul e.m a 1
    have eq : Iwasawa.push _ (pull l d r).1.φ Θ' = (1 : 𝕆 R) • (e.m.mc (An.Two.of _ _ a) * Iwasawa.push _ r.1.φ Θ) := by
      rw [one_smul, An.Diag.mc_of]
      show Iwasawa.push _ (r.1.φ.comp (Cl.map le_rfl l)) Θ' = _
      rw [← Iwasawa.push_push, ← hE, ← map_mul, ← norm]
      rfl
    rw [eq]
    exact this
  · letI i₁ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
    haveI i₂ : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
    have pp : IsPoint ι := pt.point
    rw [← ev_mapCoeff (p := p) ι (MC.𝕆.of R) a χ]
    show pp.evHom χ (mapCoeff 𝒯.G (MC.𝕆.of R) a) = _
    simp only [a, map_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [RingHom.map_det, RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i k => ?_)
    simp [rep, eScal, MatRep.twist, MatRep.base, univChar, div_eq_mul_inv, ev_of, ev_algebraMap, Matrix.one_apply, apply_ite]
    change pp.evHom χ _ = _
    rw [map_sub, map_mul, map_mul, map_mul, apply_ite (pp.evHom χ), map_one, map_zero]
    simp only [IsPoint.evHom_apply, ev_of (p := p), ev_algebraMap (p := p), Algebra.algebraMap_self, RingHom.id_apply]
    ring

theorem not_dvd_mul {k : ℕ} {a f : C⟦X⟧} (ha : PowerSeries.constantCoeff a ≠ 0) (h : ¬ PowerSeries.X ^ (k + 1) ∣ f) :
    ¬ PowerSeries.X ^ (k + 1) ∣ a * f := fun d =>
  h ((IsUnit.dvd_mul_left (PowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit ha))).1 d)

end ArtinAllFieldsProofs.RetractionTameTwist
