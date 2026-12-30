import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TotallyRealStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility.ParameterRestrictionAtPlace
variable {k K : Fld} [NumberField k] [NumberField K] {m : ℕ}
theorem transportedInvariant_eq_parameter (τ : AutomorphicRepresentationsGL.Cusp k (Fin m)) (t) {P : Ideal Zb} (hP : P.IsMaximal) (g) :
    AutomorphicRepresentationsGL.CM.TransportedLocalInvariant (AutomorphicRepresentationsGL.CM.fam τ) t P g = Z (ptP k inferInstance P hP) (AutomorphicRepresentationsGL.Cusp.par (ptP k inferInstance P hP) τ) t g :=
  AutomorphicRepresentationsGL.CM.Tg_fam_eq_Z_par (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) τ t hP g
theorem z_res (h : k ≤ K) {P : Ideal Zb} (hP : P.IsMaximal) (φ : Par (ptP k inferInstance P hP)) (t) {g} (hg : g ∈ Gal K) :
    Z (ptP K inferInstance P hP) (AutomorphicRepresentationsGL.resP (ptP k inferInstance P hP) (ptP K inferInstance P hP) 1 φ) t g =
      Z (ptP k inferInstance P hP) φ t g :=
  AutomorphicRepresentationsGL.CM.Z_res1 h hP φ t hg
theorem transportedInvariant_restrict (h : k ≤ K) (τ : AutomorphicRepresentationsGL.Cusp k (Fin m)) (τK : AutomorphicRepresentationsGL.Cusp K (Fin m))
    (H : ∀ v w, AutomorphicRepresentationsGL.PlaceLiesOver₆ h v w → AutomorphicRepresentationsGL.Cusp.par (ptV K w) τK =
      AutomorphicRepresentationsGL.resP (ptV k v) (ptV K w) (WeilDeligneTheory.mv (ptV k v) (ptV K w)) (AutomorphicRepresentationsGL.Cusp.par (ptV k v) τ))
    (t) {P : Ideal Zb} (hP : P.IsMaximal) {g} (hg : g ∈ Gal K) :
    AutomorphicRepresentationsGL.CM.TransportedLocalInvariant (AutomorphicRepresentationsGL.CM.fam τK) t P g = AutomorphicRepresentationsGL.CM.TransportedLocalInvariant (AutomorphicRepresentationsGL.CM.fam τ) t P g :=
  AutomorphicRepresentationsGL.CM.Tg_eq_of_restriction h H t hP hg
theorem par_res (h : k ≤ K) (τ : AutomorphicRepresentationsGL.Cusp k (Fin m)) (τK : AutomorphicRepresentationsGL.Cusp K (Fin m))
    (H : ∀ v w, AutomorphicRepresentationsGL.PlaceLiesOver₆ h v w → AutomorphicRepresentationsGL.Cusp.par (ptV K w) τK =
      AutomorphicRepresentationsGL.resP (ptV k v) (ptV K w) (WeilDeligneTheory.mv (ptV k v) (ptV K w)) (AutomorphicRepresentationsGL.Cusp.par (ptV k v) τ))
    {P : Ideal Zb} (hP : P.IsMaximal) :
    AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τK =
      AutomorphicRepresentationsGL.resP (ptP k inferInstance P hP) (ptP K inferInstance P hP) 1 (AutomorphicRepresentationsGL.Cusp.par (ptP k inferInstance P hP) τ) :=
  AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_ext fun t g hg => by
    have hgK : g ∈ Gal K := ((LocalCoefficients.wlf.weil.le _).2 hg).2
    rw [z_res h hP _ t hgK, ← transportedInvariant_eq_parameter, ← transportedInvariant_eq_parameter]
    exact transportedInvariant_restrict h τ τK H t hP hgK
end AutomorphyLifting.TrivialMonodromyCompatibility.ParameterRestrictionAtPlace
namespace AutomorphyLifting.TrivialMonodromyCompatibility
theorem resPt : ResPt := fun _ _ _ _ h _ _ τ τK _ _ R _ hP => ParameterRestrictionAtPlace.par_res h τ τK R.1 hP
end AutomorphyLifting.TrivialMonodromyCompatibility
