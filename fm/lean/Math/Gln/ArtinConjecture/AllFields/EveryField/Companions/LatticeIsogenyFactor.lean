import Gln.ArtinConjecture.AllFields.EveryField.Companions.LatticeIndependence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.ReferenceFunction
import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable [Algebra (Z2 p) R] [IsDomain R] [IsIntegrallyClosed R] [CharZero R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ}

theorem isSel_of_sim {x x' : MatRep F.G ν R} (h : Good X T x) (h' : Small T x') {P : Matrix ν ν R} (det : P.det ≠ 0) (e : ∀ g, x g * P = P * x' g) {Θ}
    {Q} (le : Q ≤ S) (sim : Sim (tameKer X.set Q.set T) Θ (Xi B t (j.comp (CharacterCase.CharacterBoundary.unr u.K)) x' T))
    (ext : ∀ r : Retr 𝒯 X T, Nonempty (𝒯.an.Ext M t (An.ref R w) (Iwasawa.push _ r.φ Θ))) (anti : StrictAnti w) : IsSel t S j x fun r : Retr 𝒯 X T => r.edge t M w Θ := by
  have a := An.ContinuationRules.cen_ref_of_strictAnti R M anti
  obtain ⟨β, un⟩ := EF.Op.mu_unit M t 𝒯.S₀ R a.cont An.ContinuationRules.support_reference_subset (g := 1) (a.one ▸ isUnit_one)
  rw [show (fun r : Retr 𝒯 X T => r.edge t M w Θ) = fun r => Edge.map 𝒯.hom (.id _) ((ext r).some.m.edge (ext r).some.θ) from funext fun r => dif_pos (ext r)]
  exact LatticeIndependence.isSel h.toSmall h' det e le sim (fun r => (ext r).some.m) (fun r => (ext r).some.θ) (fun r => (ext r).some.u) (fun r => (ext r).some.unit)
    (fun r r' => An.ContinuationRules.u_eq (ext r').some (ext r).some un) fun r => (ext r).some.eq

end ArtinAllFields.EF.Companions₂
