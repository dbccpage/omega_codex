import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.SliceHypotheses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.PrincipalExtension
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.AnalyticTower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.SplittingLeadingForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.Compatibility
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.GaloisSlices
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RepresentationExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Assembly.HypothesisDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ShearedSystems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Defs
namespace ArtinSoluble.L.Model
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {M : Model G B}

theorem _root_.ArtinSoluble.L.SliceTheory.ext_padic {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X X' : R.Slice D} (E : X.Ext X') (a) :
    E.f (algebraMap ℤ_[p] _ a) = algebraMap ℤ_[p] _ a := (IsHausdorff.eq_iff_smodEq (I := IsLocalRing.maximalIdeal X'.Λ)).2 fun n => by
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n a)
  rw [SModEq.sub_mem, eq_add_of_sub_eq e]
  simpa [← mul_sub] using Ideal.mul_mem_right (E.f (algebraMap ℤ_[p] _ c) - algebraMap ℤ_[p] _ c) _ (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p X'.Λ) n)

theorem centre_spec_comp {p : ℕ} [Fact p.Prime] {D : Setting p} {X X' : R.Slice D.toR} (E : X.Ext X') {A : Type} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [PComplete p A] (f : A →+* X.Λ) (g : A →+* X'.Λ) [IsLocalHom f] [IsLocalHom g] (e : g = E.f.comp f) (T : KuriharaNumbers.KuriharaLevel D.K) (a) :
    Fam.CentralTwist.centre D X'.Λ le_rfl T.S (Edge.spec _ g a) = Edge.spec _ E.f (Fam.CentralTwist.centre D X.Λ le_rfl T.S (Edge.spec _ f a)) := by
  subst e
  have h := Fam.AtAux.spec_twist (E := Fam.edge D.B D.K T.S) E.f _ (Fam.CentralTwist.half_mem D X.Λ le_rfl _) (Edge.spec _ f a)
  rw [show (Units.map E.f.toMonoidHom).comp (Fam.CentralTwist.half D X.Λ le_rfl T.S) = Fam.CentralTwist.half D X'.Λ le_rfl T.S from
    MonoidHom.ext fun _ => Units.ext (SliceTheory.ext_padic E _)] at h
  refine (h.snd.trans (congrArg (Fam.CentralTwist.centre D X'.Λ le_rfl T.S) ?_)).symm
  unfold Edge.spec
  apply Edge.map_map

end ArtinSoluble.L.Model

