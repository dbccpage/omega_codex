import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Assembly.Bundles
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Bundles.AmplePure
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Bundles.AnalyticPoint
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slices.ThetaPrimitive
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slices.BasicForm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.GaloisSystems
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Statement
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.GaloisRepresentations.EulerBranch
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slice.MeasureOfLayers
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Model
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {M : Model G B}

theorem Slices.bundles_of (s : M.Slices) (hF : Main.FamilyTheorems) (h2 : Main.PartB2 Δ) (𝔰 : Fam.Source B) (hV : (𝔰.values M.setting.basic).Laws)
    (hy : SliceTheory.Inst.Hyp s.𝒯 (𝔰.values _)) (atR : SliceTheory.Inst.AtR s.𝒯) :
    ∃ Y : Rep.SelmerModules s.X, Nonempty (Rep.Split Y fun t b => ((M.whole hF hV t b).map s.cut.f).sheared) := by
  have hM := SliceTheory.Meas.of_layers hy atR
  have pure := LagrangianBundles.TrueSliceHypotheses.pure s hF h2 𝔰 hy
  have inp := Fam.Source.input (D := M.setting) 𝔰
  have eq (t b) (T : KuriharaNumbers.KuriharaLevel M.setting.K) (h : M.S.pR ⊆ T.S) : Fam.CentralTwist.centre M.setting s.X.Λ le_rfl T.S (Edge.spec _ s.cut.f (M.theta hF (𝔰.values _) b T.S t)) =
      (((SliceTheory.Meas.of s.𝒯 (𝔰.values _)).map s.E).baseFieldSystem t b).meas T :=
    (centre_spec_comp s.E s.cut₀.f s.cut.f s.f_eq T _).trans
      (congrArg (fun a => Edge.spec _ s.E.f (Fam.CentralTwist.centre M.setting s.X₀.Λ le_rfl T.S a)) (s.theta_eq hF hV h b t))
  have I := LagrangianBundles.imports hM s.E s.inj (hM.toLaws.liftable (LagrangianBundles.TrueSliceHypotheses.ample s hF h2 𝔰 hy) pure.1 hM.fits)
    (LagrangianBundles.analytic hM hV (s.prim hF inp) s.cut₀.mu pure.2) fun b => (M.galSys_cut hF inp 𝔰.isStd s.cut b).some.congr fun S l h t => by
      refine (congrArg (Edge.spec _ (Ideal.Quotient.mk s.X.𝔓)) (eq t b ⟨S, l.out⟩ h).symm).trans ?_
      refine (Fam.GalAux.spec_centre (D := M.setting) (Ideal.Quotient.mk s.X.𝔓) le_rfl S _).trans ?_
      exact Edge.map_map _ _ _ _ (Edge.isHom_id _) _
  exact (hM.map s.E s.inj).split (fun t b => (M.whole hF hV t b).map s.cut.f) (fun _ _ => rfl)
    (fun _ _ w _ => (Polynomial.map_map ..).trans (s.cut.H w).symm) eq I

theorem Slices.bundles (s : M.Slices) (hF : Main.FamilyTheorems) (h2 : Main.PartB2 Δ) (𝔰 : Fam.Source B) (hV : (𝔰.values M.setting.basic).Laws) :
    ∃ Y : Rep.SelmerModules s.X, Nonempty (Rep.Split Y fun t b => ((M.whole hF hV t b).map s.cut.f).sheared) :=
  (s.tidy hF).bundles_of hF h2 𝔰 hV (LagrangianBundles.TrueSliceHypotheses.hyp s hF 𝔰) (s.map_heckePolynomial_eq_charpolyRev hF)

end ArtinSoluble.L.Model

