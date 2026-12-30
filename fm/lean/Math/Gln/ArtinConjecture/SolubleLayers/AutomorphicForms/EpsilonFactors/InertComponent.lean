import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.LocalProduct
import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.GammaFromParameter
import Gln.ArtinConjecture.GaloisFields.LFunctions.SupercuspidalPlaces.FamilyMember
import Gln.ArtinConjecture.GaloisFields.Families.LocalComponents.Tempered
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.InertSatakeParameters
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalVectors.SatakeNonzero
noncomputable section
namespace ArtinSoluble.X.L7
open NumberField MeasureTheory Filter Topology
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductOverPlaces
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} {n N r : ℕ}
open ArtinGaloisProofs.TowerMemberLocalComponents ArtinGaloisProofs.FamilyCount in
theorem member_inert (hP : Tf.FunctionalEquationPremises) (hk : BaseField k) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) {Tw : Tower2 k} (hN : Tw.N = 2 * n + 1)
    {i : ArtinGalois.PW.Fam Tw} {t} (ht : t ∈ i.2.1) {φ : RamanujanSelberg.G k (2 * n + 1) → ℂ} {hφ}
    (hm : Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩) (v : (places k).V) (h : ¬ (places k).split v) :
    ∃ τ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1), ArtinGalois.Aut.Loc (g.Qi v h).w φ τ ∧ (rr _ _ τ).IsTemperedParameter ∧
      ∃ g' : grp n ((places k).split v), IsUnramifiedWithPowerSums τ fun m => (g'.val.val ^ m).trace := by
  obtain ⟨tr, -, -, -, -, e1, -, -, -, ms, np, -, -, sl, -, -, sp, -⟩ := hP
  suffices ∀ w, w = v.1 → ∃ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1), ArtinGalois.Aut.Loc w φ τ ∧ (rr _ _ τ).IsTemperedParameter ∧
    ∃ g' : grp n ((places k).split v), IsUnramifiedWithPowerSums τ fun m => (g'.val.val ^ m).trace from this _ (g.hi v h).1
  rintro _ rfl
  have s := member_sph hm
  choose σ l _ using comp_gen tr _ s
  have off : v.1 ∉ Tw.S := fun m => h (ArtinGaloisProofs.EllipticSupercuspidalDual.split_of_mem m)
  obtain ⟨u, -, sh⟩ := ms k Tw n i.1 hk hN t ⟨_, hm⟩ v.1 off
  obtain ⟨α, rt, sa⟩ := ArtinGaloisProofs.UnramifiedWhittakerComponent.point_inert Tw n i t v h u (sh (not_not.1 h))
  refine ⟨σ _, l _, ?_, pointAt Tw n i t v, fun a ε r hL => ?_⟩
  · obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.EpsilonGammaBounds.ofForm_ex tr.comp hL s
    obtain ⟨w, m⟩ := Tw.ne
    obtain ⟨temp, -⟩ := tr.caraianiRamanujanSupercuspidalCase a ε rr hL k ⟨_, _, φ, hφ⟩ Φ hm.1.2.2 ⟨n, rfl⟩ ⟨w, σ w, l w, sc_sd sp sl e1 hm m (l w)⟩ hΦ
    obtain ⟨hn, par⟩ := (tr.compF a ε rr hL k _ s).2.2 Φ hΦ
    exact weilDeligne_tempered_of_cast hn _ (weilDeligne_tempered_of_iso ((par v.1 _).1 ⟨σ _, l _, wd_iso_refl _⟩) (temp _))
  obtain ⟨⟨N, V, _, _, _, _, _⟩, hΦ⟩ := ArtinGaloisProofs.EpsilonGammaBounds.ofForm_ex tr.comp hL s
  obtain ⟨rfl : 2 * n + 1 = N, par⟩ := (tr.compF a ε r hL k _ s).2.2 _ hΦ
  have iso : (r _ (2 * n + 1) (σ v.1)).Iso (V v.1) := (par v.1 _).1 ⟨σ _, l _, wd_iso_refl _⟩
  obtain ⟨un, ro⟩ := (np a ε r hL k _ _ hΦ).2.1 v.1 _ (hm.2.2.1 ⟨v.1, off⟩)
  dsimp only at un ro
  generalize r _ (2 * n + 1) (σ v.1) = U at iso ⊢
  obtain ⟨X, eN, eρ⟩ := iso
  replace eρ (w) := X.eq_inv_mul_iff_mul_eq.2 (eρ w).symm
  refine ⟨⟨by simpa [un.1] using eN.symm, ?_⟩, fun w m d _ => ?_⟩
  · have iff (U : LocalCorrespondence.WD (LocalCorrespondence.lf v.1) (2 * n + 1)) : U.inv = ⊤ ↔ ∀ y w, LocalCorrespondence.LF.deg w = 0 → (U.ρ w).mulVec y = y := by
      rw [Submodule.eq_top_iff']; simp [LocalCorrespondence.WD.inv, sub_eq_zero]
    refine (iff _).2 fun y w d => ?_
    rw [eρ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (iff _).1 un.2 _ w d, Matrix.mulVec_mulVec, X.inv_mul, Matrix.one_mulVec]
  obtain ⟨Φ, fr⟩ := (tr.llc.2.1.1 (LocalCorrespondence.lf v.1)).2.2
  beta_reduce
  rw [LocalCorrespondence.WD.tr, eρ, ← mul_assoc, Matrix.trace_units_conj', ArtinGaloisProofs.ShintaniFormula.rho_pow un Φ w fr m d, AutomorphicRepresentationsGL.tr_pow, AutomorphicRepresentationsGL.tr_pow, ro Φ fr, ← rt, sa,
    satAt, dif_pos off]
end ArtinSoluble.X.L7
