import Gln.Functoriality.SmallRank.Statements.FontaineMazur.IrreducibleResidual
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.StatementComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.PolarisingTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.LiftingTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.CliffordIndexTwo
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.AbstractDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.CentraliserElement
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.ArithmeticModules
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.SplitPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.WeightDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.AutomorphyLifting
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ParallelWeight
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.PrescribedInfinityComponent
import Gln.Functoriality.SmallRank.Statements.FontaineMazur.SystemsAndTotallyReal
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix

noncomputable section
namespace DworkFamily.FontaineMazurIrreducibleResidual
variable {p n : ℕ} [Fact p.Prime]

theorem irr_trans {F : Fld} {r : Rep n (Ol p)} (h : DworkFamily.St.IrrRes F r) : Irr (Gal F ⊓ Gal (cyc p)) (red r) := h

theorem fontaineMazurRegular_residuallyIrreducible_holds : DworkFamily.St.FontaineMazurOddPrimeRankResIrred := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := DworkFamily.fontaineMazur_regularWeights_holds n hn hn2
  obtain ⟨C', hB⟩ := AutomorphyLifting.Q.big_of_irreducible n hn.pos
  refine ⟨max (max C C') 2, ?_⟩
  intro p _ F _ _ ι μ r hp hz H
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep H.rep hX
  have h1 : C < p := by
    have := le_max_left (max C C') 2
    have := le_max_left C C'
    omega
  have h2 : C' < p := by
    have := le_max_left (max C C') 2
    have := le_max_right C C'
    omega
  obtain ⟨π, c, -, hI, ha⟩ := hC p F ι r μ h1 hz hr
    (DworkFamily.SatakeParameterLemmas.pol_lift H.rep hX fun s hs => (H.pol s hs).imp fun X h => h.2) H.unr H.reg
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := H.pcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    (hB p F r h2 inferInstance hr (irr_trans H.irr))
  exact DworkFamily.BrauerSubgroupMaps.out hn hn2 c hI ha

theorem fontaineMazurOddRank_residuallyIrreducible_holds : DworkFamily.St.FontaineMazurOddRankResIrred := by
  intro n hn od
  obtain ⟨C, hC⟩ := DworkFamily.fontaineMazur_odd_rank n hn od
  obtain ⟨C', hB⟩ := AutomorphyLifting.Q.big_of_irreducible n (by omega)
  refine ⟨max (max C C') 2, ?_⟩
  intro p _ F _ _ ι μ r hp hz H
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep H.rep hX
  have h1 : C < p := by
    have := le_max_left (max C C') 2
    have := le_max_left C C'
    omega
  have h2 : C' < p := by
    have := le_max_left (max C C') 2
    have := le_max_right C C'
    omega
  obtain ⟨π, c, -, hI, ha⟩ := hC p F ι r μ h1 hz hr
    (DworkFamily.SatakeParameterLemmas.pol_lift H.rep hX fun s hs => (H.pol s hs).imp fun X h => h.2) H.unr H.reg
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := H.pcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    (hB p F r h2 inferInstance hr (irr_trans H.irr))
  exact DworkFamily.FontaineMazurStatementComparison.form_half (by omega) c hI ha

theorem fontaineMazurConsecutive_residuallyIrreducible_holds : DworkFamily.St.FontaineMazurConsecutiveResIrred := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := DworkFamily.fontaineMazur_consecutiveWeights_holds n hn hn2
  obtain ⟨C', hB⟩ := AutomorphyLifting.Q.big_of_irreducible n hn.pos
  refine ⟨max (max C C') 2, ?_⟩
  intro p _ F _ _ ι r hp H0 hin
  have H : DworkFamily.St.ResiduallyIrreducibleHypotheses F (PolarisedDeformation.eta p n) r := DworkFamily.WeakInductionSupercuspidal.mu_eq p n ▸ H0
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep H.rep hX
  have h1 : C < p := by
    have := le_max_left (max C C') 2
    have := le_max_left C C'
    omega
  have h2 : C' < p := by
    have := le_max_left (max C C') 2
    have := le_max_right C C'
    omega
  obtain ⟨π, hW, ha⟩ := hC p F ι r h1 hr
    (DworkFamily.SatakeParameterLemmas.pol_lift H.rep hX fun s hs => (H.pol s hs).imp fun X h => h.2) H.unr
    (fun P hP hlP => DworkFamily.SatakeParameterLemmas.fin_lift H.rep hX (by
      have := (hin P hP hlP).image (Matrix.GeneralLinearGroup.map (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing p).subtype)
      rwa [Set.image_image] at this))
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := H.pcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    (hB p F r h2 inferInstance hr (irr_trans H.irr))
  exact DworkFamily.WeakInductionSupercuspidal.out hn hn2 hW.1 (DworkFamily.WeakInductionSupercuspidal.inf_w0 ι hW.2) ha
end DworkFamily.FontaineMazurIrreducibleResidual

theorem DworkFamily.St.fontaineMazur_regular_of_residually_irreducible : DworkFamily.St.FontaineMazurOddPrimeRankResIrred := DworkFamily.FontaineMazurIrreducibleResidual.fontaineMazurRegular_residuallyIrreducible_holds
theorem DworkFamily.St.fontaineMazur_odd_rank_of_residually_irreducible : DworkFamily.St.FontaineMazurOddRankResIrred := DworkFamily.FontaineMazurIrreducibleResidual.fontaineMazurOddRank_residuallyIrreducible_holds
theorem DworkFamily.St.fontaineMazur_consecutive_of_residually_irreducible : DworkFamily.St.FontaineMazurConsecutiveResIrred := DworkFamily.FontaineMazurIrreducibleResidual.fontaineMazurConsecutive_residuallyIrreducible_holds

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.T.TotallyRealReductionTwist
open DworkFamily.X.T

theorem tw_tw_inv {n : ℕ} {A : Type} [CommRing A] (r : Rep n A) (θ : G → Aˣ) :
    TensorProductLifting.tw (TensorProductLifting.tw r θ) (fun g => (θ g)⁻¹) = r := by
  funext g
  have h : TensorProductLifting.dg (fun _ : Fin n => fun g => (θ g)⁻¹) g * TensorProductLifting.dg (fun _ : Fin n => θ) g = 1 := by
    ext i j
    simp [TensorProductLifting.dg, Matrix.one_apply, Matrix.diagonal_apply]
  simp only [TensorProductLifting.tw, ← mul_assoc, h, one_mul]

theorem tr_conj_of {n p : ℕ} [Fact p.Prime] {F : Fld} {r : Rep n (Ol p)} (hr : IsHom (Gal F) r) {s x : G}
    (hs : s ∈ Gal F) (hx : x ∈ Gal F) : (gen r (s * x * s⁻¹)).val.trace = (gen r x).val.trace := by
  have e1 : r 1 = 1 := by
    have := hr 1 (one_mem _) 1 (one_mem _)
    simpa using this
  have h0 : r s⁻¹ = (r s)⁻¹ := by
    have := hr s hs s⁻¹ (inv_mem hs)
    rw [mul_inv_cancel, e1] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  have h1 : r (s * x * s⁻¹) = r s * r x * (r s)⁻¹ := by
    rw [hr _ (mul_mem hs hx) _ (inv_mem hs), hr _ hs _ hx, h0]
  simp only [gen, h1, map_mul, map_inv, Units.val_mul]
  exact Matrix.trace_units_conj _ _

theorem pol_of {n p : ℕ} [Fact p.Prime] {F F' : Fld} {r : Rep n (Ol p)} (hr : IsRep (Gal F) r) (hp : IsPolarisedOverField p F r)
    (hle : F ≤ F') (hkp : PolarisedDeformation.kp F' = F) : PolarisedDeformation.Pol (PolarisedDeformation.kp F') F' (eps p) (gen r) := by
  rw [hkp]
  intro s hs _ g hg
  have hgF : g ∈ Gal F := IntermediateField.fixingSubgroup_le hle hg
  have := hp (s * g * s⁻¹) (mul_mem (mul_mem hs hgF) (inv_mem hs))
  rw [PolarisedDeformation.quotientKrullDim.eps_conj] at this
  rw [this, show (s * g * s⁻¹)⁻¹ = s * g⁻¹ * s⁻¹ by group, tr_conj_of hr.1 hs (inv_mem hgF)]

theorem hyp_res {n p : ℕ} [Fact p.Prime] {F F' : Fld} [NumberField F] [NumberField F'] {r : Rep n (Ol p)}
    {μ : HodgeTateWeightFamily p} (h : FontaineMazurHypotheses p n F r μ) (hle : F ≤ F') (hd : n * n < (Gal (cyc p)).relIndex (Gal F'))
    (hc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F' P r ∧ PadicHodge.D.dR n p F' P r μ)
    (hb : PolarisedDeformation.Big F' (red r)) : FontaineMazurHypotheses p n F' r μ := by
  have hs : Gal F' ≤ Gal F := IntermediateField.fixingSubgroup_le hle
  refine ⟨hd, ⟨fun a ha b hb => h.rep.1 a (hs ha) b (hs hb), h.rep.2.mono hs⟩, ?_, h.reg, hc, hb⟩
  obtain ⟨B, hB⟩ := h.unr
  exact ⟨B, fun P hP hO g hg => hB P hP hO g ⟨hg.1, hs hg.2⟩⟩

theorem attached_twist_of_attached_twistedRep {n p : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] (hn : 0 < n) (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p))
    (θ : G → (Ol p)ˣ) (η : AutomorphicRepresentationsGL.Hecke F) (e' : ℤ) (hη : AutomorphyLifting.E.IsAttachedHalfExponent η.cusp ι e' (PolarisedDeformation.c1 fun g => (θ g)⁻¹))
    (π : Cusp F (Fin n)) (k : ℤ) (hu : π.Unitary) (hA : AutomorphyLifting.E.IsAttachedHalfExponent π ι k (TensorProductLifting.tw r θ)) :
    AutomorphyLifting.E.IsAttachedHalfExponent (π.tw η) ι (k + e') r := by
  have := ((AutomorphyLifting.E.at' p n F ι π k (TensorProductLifting.tw r θ)).2 hn hu hA).2.1 η e' _ hη
  rwa [tw_tw_inv] at this

end DworkFamily.X.T.TotallyRealReductionTwist

namespace DworkFamily

theorem fontaineMazurTotallyReal_of_cm (fmw : DworkFamily.FontaineMazurRegularWeights₂) (kit : AutomorphicRepresentationsGL.GaloisRepresentationFacts) (tw : X.T.PolTwist) (cq : X.T.CMQuad) (qd : X.T.QuadDesc) : DworkFamily.FontaineMazurTotallyRealOddPrimeRank := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := fmw n hn hn2
  refine ⟨C, fun p _ F _ ι r χ μ hCp hTR hdeg hr hχ htr hunr hreg hcr norms_le_uniformBound => ?_⟩
  have h0 : X.T.FontaineMazurHypotheses p n F r μ := ⟨hdeg, hr, hunr, hreg, hcr, norms_le_uniformBound⟩
  obtain ⟨θ, μ', hθ, hu, hs, hreg', hc, polarization_condition, η, e', hη, N, hN, hfin⟩ := tw n hn hn2 p F ι r χ μ hTR h0 hχ htr
  have h1 := X.T.PolarisationTwistHypotheses.hyp_tw h0 hθ hu hs hreg' hc
  obtain ⟨F', i1, i2, hle, hkp, hd', hc', hb'⟩ := cq n hn hn2 p F _ μ' hTR h1 polarization_condition
  have h' := X.T.TotallyRealReductionTwist.hyp_res h1 hle hd' hc' hb'
  obtain ⟨π', hcsd, hra', -, hatt⟩ := hC p F' ι _ μ' hCp h'.deg h'.rep (X.T.TotallyRealReductionTwist.pol_of h1.rep polarization_condition hle hkp) h'.unr h'.reg h'.cr h'.big
  obtain ⟨π, k, hu, hπ, hA⟩ := qd n hn hn2 p F F' ι _ π' hTR hle hkp h1.rep polarization_condition
    (DworkFamily.F.irreducible_of_residually_irreducible p n F' _ h'.rep h'.big) hcsd hra' hatt
  exact ⟨π.tw η, k + e', AutomorphicRepresentationsGL.regularAlgebraic_twist_finite_order kit hπ hN hfin, X.T.TotallyRealReductionTwist.attached_twist_of_attached_twistedRep hn.pos ι r θ η e' hη π k hu hA⟩

end DworkFamily

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily

theorem fontaineMazurTotallyRealCyclotomic_of_cm (fmw : DworkFamily.FontaineMazurRegularWeights₂) (cq : DworkFamily.X.T.CMQuad) (qd : DworkFamily.X.T.QuadDesc) : DworkFamily.FontaineMazurTotallyRealCyclotomic := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := fmw n hn hn2
  refine ⟨C, fun p _ F _ ι r μ hCp hTR hdeg hr polarization_condition hunr hreg hcr norms_le_uniformBound => ?_⟩
  have h0 : X.T.FontaineMazurHypotheses p n F r μ := ⟨hdeg, hr, hunr, hreg, hcr, norms_le_uniformBound⟩
  obtain ⟨F', i1, i2, hle, hkp, hd', hc', hb'⟩ := cq n hn hn2 p F r μ hTR h0 polarization_condition
  have h' := X.T.TotallyRealReductionTwist.hyp_res h0 hle hd' hc' hb'
  obtain ⟨π', hcsd, hra', -, hatt⟩ := hC p F' ι r μ hCp h'.deg h'.rep (X.T.TotallyRealReductionTwist.pol_of h0.rep polarization_condition hle hkp) h'.unr
    h'.reg h'.cr h'.big
  exact qd n hn hn2 p F F' ι r π' hTR hle hkp h0.rep polarization_condition (DworkFamily.F.irreducible_of_residually_irreducible p n F' r h'.rep h'.big) hcsd hra' hatt

end DworkFamily

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DworkFamily.X.QuadraticConjugationData

theorem conj_data {F F' : Fld} [NumberField F] [NumberField F'] [IsCMField F'] (hTR : TR F) (hkp : PolarisedDeformation.kp F' = F) :
    ∃ c ∈ Gal F, c ∉ Gal F' ∧ c * c = 1 ∧
      ∀ a : F', c (a : Qb) = ((IsCMField.complexConj F' a : F') : Qb) := by
  have : IsTotallyReal F := hTR.2
  obtain ⟨c, hc⟩ := PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas.ex_conj (k := F) (Classical.arbitrary (InfinitePlace F))
  have m : c ∈ Gal F := PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas.conj_mem (IsTotallyReal.isReal _) hc
  have e : IsEmpty {w : InfinitePlace F' // w.IsReal} :=
    ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)) w.2⟩
  have n : c ∉ Gal F' := PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas.conj_not (k := F) (L := F') e hc
  refine ⟨c, m, n, WeilDeligneTheory.A.conj_sq hc, fun a => AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conj_eq F' ?_ n a⟩
  rw [PolarisedDeformation.kb.maximalReal_eq_maximalReal, hkp]
  exact m

theorem gal_le {F F' : Fld} (hle : F ≤ F') : Gal F' ≤ Gal F := IntermediateField.fixingSubgroup_antitone hle

theorem rel_two {F F' : Fld} [NumberField F'] [IsCMField F'] (hkp : PolarisedDeformation.kp F' = F) : (Gal F').relIndex (Gal F) = 2 := by
  have := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two F'
  rwa [PolarisedDeformation.kb.maximalReal_eq_maximalReal F', hkp] at this

theorem rank_two {F F' : Fld} [NumberField F] [NumberField F'] [IsCMField F'] (hle : F ≤ F') (hkp : PolarisedDeformation.kp F' = F) :
    F.relfinrank F' = 2 := by
  rw [← (NonSolubleDescent.fl.2.1 F F' hle).2]
  exact rel_two hkp

theorem gal_over {F F' : Fld} [NumberField F'] [IsCMField F'] (hle : F ≤ F') (hkp : PolarisedDeformation.kp F' = F) : GalOver F F' := by
  obtain ⟨hprod, -⟩ := DworkFamily.X.T.RegularAlgebraicTwist₂.idx_two hkp
  refine ⟨hle, fun g hg h hh => ?_⟩
  by_cases hgF : g ∈ Gal F'
  · exact mul_mem (mul_mem hgF hh) (inv_mem hgF)
  · have hhF : h ∈ Gal F := gal_le hle hh
    have h1 : g * h ∉ Gal F' := fun m => hgF (by simpa using mul_mem m (inv_mem hh))
    exact hprod (g * h) (mul_mem hg hhF) g⁻¹ (inv_mem hg) h1 (fun m => hgF (by simpa using inv_mem m))

section ext
variable {F F' : Fld} {c : G} (hc : c ∈ Gal F) (hcn : c ∉ Gal F') (hcc : c * c = 1)
  (hprod : ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal F' → h ∉ Gal F' → g * h ∈ Gal F') (gal : GalOver F F')
include hc hcn hprod

def proj_gal (g : Gal F) : Gal F' :=
  if h : (g : G) ∈ Gal F' then ⟨g, h⟩ else ⟨c * g, hprod c hc g g.2 hcn h⟩

theorem proj_in (g : Gal F) (h : (g : G) ∈ Gal F') : proj_gal hc hcn hprod g = ⟨g, h⟩ := dif_pos h

theorem proj_out (g : Gal F) (h : (g : G) ∉ Gal F') :
    proj_gal hc hcn hprod g = ⟨c * g, hprod c hc g g.2 hcn h⟩ := dif_neg h

include hcc gal in
theorem proj_mul (χ : Gal F' →* ℂˣ) (inv : NonSolubleDescent.IsConjInvariantGaloisChar F χ) (g h : Gal F) :
    χ (proj_gal hc hcn hprod (g * h)) = χ (proj_gal hc hcn hprod g) * χ (proj_gal hc hcn hprod h) := by
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  have g2 : ∀ g ∈ Gal F, ∀ h ∈ Gal F', g * h * g⁻¹ ∈ Gal F' := by unfold GalOver at gal; exact gal.2
  have cj : ∀ (x : G) (hx : x ∈ Gal F'), χ ⟨c * x * c, by simpa [ci] using g2 c hc x hx⟩ = χ ⟨x, hx⟩ :=
    fun x hx => inv c hc ⟨x, hx⟩ _ (by simp [ci])
  by_cases hg : (g : G) ∈ Gal F' <;> by_cases hh : (h : G) ∈ Gal F'
  · rw [proj_in _ _ _ _ (mul_mem hg hh), proj_in _ _ _ _ hg, proj_in _ _ _ _ hh, ← map_mul]; rfl
  · have m : ((g * h : Gal F) : G) ∉ Gal F' := fun m => hh (by simpa using mul_mem (inv_mem hg) m)
    rw [proj_out _ _ _ _ m, proj_in _ _ _ _ hg, proj_out _ _ _ _ hh, ← cj _ hg, ← map_mul]
    congr 1; apply Subtype.ext; simp only [Subgroup.coe_mul]
    rw [mul_assoc (c * g) c, ← mul_assoc c c, hcc, one_mul, mul_assoc]
  · have m : ((g * h : Gal F) : G) ∉ Gal F' := fun m => hg (by simpa using mul_mem m (inv_mem hh))
    rw [proj_out _ _ _ _ m, proj_out _ _ _ _ hg, proj_in _ _ _ _ hh, ← map_mul]
    congr 1
  · have m : ((g * h : Gal F) : G) ∈ Gal F' := hprod g g.2 h h.2 hg hh
    have hc' : (h : G) * c ∈ Gal F' := hprod h h.2 c hc hh hcn
    have e4 : χ ⟨c * h, hprod c hc h h.2 hcn hh⟩ = χ ⟨h * c, hc'⟩ := by
      rw [← cj _ hc']; congr 1; apply Subtype.ext
      show c * (h : G) = c * ((h : G) * c) * c
      rw [mul_assoc, mul_assoc, hcc, mul_one]
    rw [proj_in _ _ _ _ m, proj_out _ _ _ _ hg, proj_out _ _ _ _ hh, ← cj _ m, e4, ← map_mul]
    congr 1

include hcc gal in
theorem ext_inv (χ : Gal F' →* ℂˣ) (fl : SolubleTowers.HasFiniteLevel₅ χ) (inv : NonSolubleDescent.IsConjInvariantGaloisChar F χ) [NumberField F'] :
    ∃ θ : Gal F →* ℂˣ, SolubleTowers.HasFiniteLevel₅ θ ∧ ∀ (x : Gal F') (y : Gal F), (y : G) = x → θ y = (χ x)⁻¹ := by
  let θ : Gal F →* ℂˣ :=
    { toFun := fun g => (χ (proj_gal hc hcn hprod g))⁻¹
      map_one' := by
        rw [proj_in _ _ _ _ (one_mem _)]
        exact (congrArg _ (map_one χ)).trans inv_one
      map_mul' := fun g h => by
        rw [proj_mul hc hcn hcc hprod gal χ inv, mul_inv] }
  refine ⟨θ, ?_, fun x y e => ?_⟩
  · obtain ⟨N, fdN, hN⟩ := fl
    have := fdN
    refine ⟨N ⊔ F', inferInstance, fun g hg => ?_⟩
    have h1 : (g : G) ∈ Gal F' := gal_le le_sup_right hg
    show (χ (proj_gal hc hcn hprod g))⁻¹ = 1
    rw [proj_in _ _ _ _ h1, hN _ (gal_le le_sup_left hg), inv_one]
  · have h1 : (y : G) ∈ Gal F' := e ▸ x.2
    show (χ (proj_gal hc hcn hprod y))⁻¹ = _
    rw [proj_in _ _ _ _ h1]
    congr 2
    exact Subtype.ext e

end ext
end DworkFamily.X.QuadraticConjugationData
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open NonSolubleDescent AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.QuadraticBaseChangeTrace

variable {l n : ℕ} [Fact l.Prime] {F F' : Fld} [NumberField F] [NumberField F'] {ι : Ql l ≃+* ℂ}
  {r : Rep n (Ol l)} {π' : Cusp F' (Fin n)}

theorem satI_singleton_eq_sat_loc {k : Fld} [NumberField k] (π : Cusp k (Fin n)) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl k) :
    satI ({cf π hn} : Isob k) v = sat (π.loc v) := by
  simp [satI]

theorem traceFunction_ae_eq_restriction (hn : 0 < n) (od : Odd n) (hle : F ≤ F') (hr : IsRep (Gal F) r) (att : PolarisedDeformation.IsAttachedIntegerExponent π' ι (PolarisedDeformation.hf n) r) :
    AgreeAtAlmostAllPrimes F (tf F' {cf π' hn}) (inF F' * multisetTrace F (AutomorphyLifting.E.HalfExponentDescent.tv ι F r (AutomorphyLifting.E.hf n))) := by
  have e := AutomorphyLifting.E.HalfExponentDescent.ae_sat hle (PolarisedDeformation.hu.hom_gen hr.1) ((DworkFamily.X.PrimeSwitchCompositumData.attachment_iff_of_odd od).2 att)
  refine TraceFunctionModel.ae_trans (TraceFunctionAlmostEqual.traceFunction_ae_eq_of_eventually_eq fsA hle _ _ ?_) ((fsR F F F' le_rfl _).1 hle)
  filter_upwards [e] with x hx
  rw [satI_singleton_eq_sat_loc]
  exact hx

theorem inv_ae (hn : 0 < n) (od : Odd n) (gal : GalOver F F') (hr : IsRep (Gal F) r)
    (att : PolarisedDeformation.IsAttachedIntegerExponent π' ι (PolarisedDeformation.hf n) r) : ∀ s ∈ Gal F, AgreeAtAlmostAllPrimes F (cjF s (tf F' {cf π' hn})) (tf F' {cf π' hn}) := by
  intro s hs
  have b := traceFunction_ae_eq_restriction hn od gal.1 hr att
  have c1 : cjF s (inF F' * multisetTrace F (AutomorphyLifting.E.HalfExponentDescent.tv ι F r (AutomorphyLifting.E.hf n))) =
      inF F' * multisetTrace F (AutomorphyLifting.E.HalfExponentDescent.tv ι F r (AutomorphyLifting.E.hf n)) := by
    rw [GaloisInvariantCharacters.conjFn_mul_distrib, GaloisInvariantCharacters.conjFn_indicatorFn gal hs, TraceFunctionAlmostEqual.conjFn_multisetTrace fsA le_rfl _ s hs]
  have c2 := (fsA F F' gal.1).2.2.1 s hs _ _ b
  rw [c1] at c2
  exact TraceFunctionModel.ae_trans c2 (TraceFunctionModel.ae_symm b)

theorem st_ae [IsCMField F'] (hn : 0 < n) (od : Odd n) (gal : GalOver F F') (hr : IsRep (Gal F) r)
    (att : PolarisedDeformation.IsAttachedIntegerExponent π' ι (PolarisedDeformation.hf n) r) (conjSelfDual₂ : PolarisedDeformation.IsUnitaryConjSelfDual π') {c : G} (hc : c ∈ Gal F) (hcc : c * c = 1)
    (hca : ∀ a : F', c (a : Qb) = ((IsCMField.complexConj F' a : F') : Qb)) :
    AgreeAtAlmostAllPrimes F (stF (tf F' {cf π' hn})) (tf F' {cf π' hn}) := by
  obtain ⟨σ, hσ, hT⟩ := (fsR F F' F' gal.1 (satI {cf π' hn})).2 c hc (GaloisInvariantCharacters.ck gal hc)
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  have eσ : σ = (IsCMField.complexConj F').toRingEquiv := by
    ext a
    rw [hσ a, ci, hca]
    rfl
  obtain ⟨_, _, hcj⟩ := conjSelfDual₂
  have cjd : π'.cj σ = π'.dual := by rw [eσ]; convert hcj
  have e1 : AgreeAtAlmostAllPrimes F (tf F' {cf π'.dual hn}) (cjF c (tf F' {cf π' hn})) := by
    refine hT _ ?_
    have := ((NonSolubleDescent.B.au F').2.2.2.2.2 σ (cf π' hn)).2
    filter_upwards [this] with v hv
    rw [← hv]
    simp [BaseChangeAndInduction.cjI, cjd]
  have e2 := TraceFunctionModel.ae_trans e1 (inv_ae hn od gal hr att c hc)
  have e3 : AgreeAtAlmostAllPrimes F (tf F' {cf π'.dual hn}) (stF (tf F' {cf π' hn})) := by
    refine TraceFunctionModel.ae_trans (TraceFunctionAlmostEqual.traceFunction_ae_eq_of_eventually_eq fsA gal.1 _ (fun v => (satI {cf π' hn} v).map (·⁻¹)) ?_)
      ((fsA F F' gal.1).2.2.2.2.2 _ 0).2.2.1
    have := ((NonSolubleDescent.B.au F').1 {cf π' hn}).2.2.1
    filter_upwards [this] with v hv
    rw [← hv]
    simp [AutomorphicTensorProduct.dualI]
  exact TraceFunctionModel.ae_trans (TraceFunctionModel.ae_symm e3) e2

end DworkFamily.X.QuadraticBaseChangeTrace
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open NonSolubleDescent AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.QuadraticDescentTwist

variable {n : ℕ} {F F' : Fld} [NumberField F] [NumberField F']

theorem descent [IsCMField F'] (hn : 0 < n) (gal : GalOver F F') (cop : n.Coprime (F.relfinrank F'))
    (π' : Cusp F' (Fin n)) (u : π'.Unitary) (hI : ∀ s ∈ Gal F, AgreeAtAlmostAllPrimes F (cjF s (tf F' {cf π' hn})) (tf F' {cf π' hn})) :
    ∃ (χ : Gal F' →* ℂˣ) (π₀ : Cusp F (Fin n)), SolubleTowers.HasFiniteLevel₅ χ ∧ IsConjInvariantGaloisChar F χ ∧ π₀.Unitary ∧
      AgreeAtAlmostAllPrimes F (inF F' * tf F {cf π₀ hn}) (exF (fun g => (χ g : ℂ)) * tf F' {cf π' hn}) := by
  obtain ⟨χ, π₀, fl, iv, u0, rk, ae⟩ :=
    NonSolubleDescent.B.desc NonSolubleDescent.C.tf F F' (cf π' hn) gal (Or.inr inferInstance) u hI (Or.inr cop)
  obtain ⟨⟨m, ρ⟩, hm⟩ := π₀
  have e : m = n := rk
  subst e
  exact ⟨χ, ρ, fl, iv, u0, ae⟩

theorem twist (hn : 0 < n) (gal : GalOver F F') {c : G} (hc : c ∈ Gal F) (hcn : c ∉ Gal F') (hcc : c * c = 1)
    (hprod : ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal F' → h ∉ Gal F' → g * h ∈ Gal F') (π' : Cusp F' (Fin n))
    (χ : Gal F' →* ℂˣ) (π₀ : Cusp F (Fin n)) (fl : SolubleTowers.HasFiniteLevel₅ χ) (iv : IsConjInvariantGaloisChar F χ) (u0 : π₀.Unitary)
    (ae : AgreeAtAlmostAllPrimes F (inF F' * tf F {cf π₀ hn}) (exF (fun g => (χ g : ℂ)) * tf F' {cf π' hn})) :
    ∃ π : Cusp F (Fin n), π.Unitary ∧ AgreeAtAlmostAllPrimes F (inF F' * tf F {cf π hn}) (tf F' {cf π' hn}) := by
  obtain ⟨θ, flθ, hθ⟩ := QuadraticConjugationData.ext_inv hc hcn hcc hprod gal χ fl iv
  obtain ⟨η, uη, eη⟩ := (NonSolubleDescent.B.ag F F le_rfl).1 θ flθ
  refine ⟨π₀.tw η, ((NonSolubleDescent.B.au F).2.2.2.1 (cf π₀ hn) u0).2.2.1 η uη, ?_⟩
  have e1 : AgreeAtAlmostAllPrimes F (tf F {cf (π₀.tw η) hn}) (exF (fun g => (θ g : ℂ)) * tf F {cf π₀ hn}) :=
    TraceFunctionModel.ae_trans (GaloisInvariantCharacters.tw_ae fsA NonSolubleDescent.B.au η (cf π₀ hn)) (TraceFunctionModel.ae_mul eη (TraceFunctionModel.ae_refl _))
  have e2 := TraceFunctionModel.ae_mul (TraceFunctionModel.ae_refl (inF F')) e1
  have e3 := TraceFunctionModel.ae_mul (TraceFunctionModel.ae_refl (exF (fun g => (θ g : ℂ)))) ae
  have inv : inF F' * tf F' {cf π' hn} = tf F' {cf π' hn} :=
    ((fsA F F' gal.1).2.2.2.2.2 (satI {cf π' hn}) 0).2.2.2.1
  have key : exF (fun g => (θ g : ℂ)) * exF (fun g => (χ g : ℂ)) * inF F' = inF F' := by
    funext P g
    simp only [Pi.mul_apply, NonSolubleDescent.exF, NonSolubleDescent.inF, WeilDeligneTheory.subgroupExtendByZero₃]
    by_cases h : g ∈ Gal F'
    · have hF : g ∈ Gal F := QuadraticConjugationData.gal_le gal.1 h
      rw [dif_pos hF, dif_pos h, if_pos h, hθ ⟨g, h⟩ ⟨g, hF⟩ rfl]
      simp
    · rw [if_neg h, mul_zero]
  have fin : exF (fun g => (θ g : ℂ)) * (exF (fun g => (χ g : ℂ)) * tf F' {cf π' hn}) = tf F' {cf π' hn} := by
    calc _ = exF (fun g => (θ g : ℂ)) * exF (fun g => (χ g : ℂ)) * inF F' * tf F' {cf π' hn} := by
            rw [mul_assoc (exF (fun g => (θ g : ℂ)) * exF (fun g => (χ g : ℂ))), inv, mul_assoc]
      _ = _ := by rw [key, inv]
  refine TraceFunctionModel.ae_trans e2 ?_
  rw [show inF F' * (exF (fun g => (θ g : ℂ)) * tf F {cf π₀ hn}) =
    exF (fun g => (θ g : ℂ)) * (inF F' * tf F {cf π₀ hn}) by ring]
  rw [← fin]
  exact e3

theorem weakBaseChange_of_traceFunction_ae_eq (hn : 0 < n) (hle : F ≤ F') (π : Cusp F (Fin n)) (π' : Cusp F' (Fin n))
    (ae : AgreeAtAlmostAllPrimes F (inF F' * tf F {cf π hn}) (tf F' {cf π' hn})) : PolarisedDeformation.IsWeakBaseChangeOf π π' := by
  refine ⟨hle, hn, ?_⟩
  have e := TraceFunctionModel.ae_trans ((fsR F F F' le_rfl (satI {cf π hn})).1 hle) ae
  have nz : EventuallyNonzeroParameters fun w => (satI {cf π hn} (und hle w)).map (· ^ fd hle w) := by
    have h0 := TraceFunctionAlmostEqual.nz NonSolubleDescent.B.au ({cf π hn} : Isob F)
    have h1 : ∀ᶠ w : AutomorphicTensorProduct.Pl F' in cofinite, 0 ∉ satI {cf π hn} (und hle w) :=
      BaseChangeAndInduction.ev_ov'.2 (h0.mono fun v hv w e => e ▸ hv)
    filter_upwards [h1] with w hw
    intro m
    obtain ⟨a, ha, h⟩ := Multiset.mem_map.1 m
    have a0 : a = 0 := by first | exact pow_eq_zero h | exact pow_eq_zero_iff'.1 h |>.1
    exact hw (a0 ▸ ha)
  have := TraceFunctionAlmostEqual.t_inj fsA hle _ _ nz (TraceFunctionAlmostEqual.nz NonSolubleDescent.B.au _) e
  filter_upwards [this] with w hw using hw.symm

end DworkFamily.X.QuadraticDescentTwist
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open NonSolubleDescent AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.QuadraticBaseChangeFibre

variable {n : ℕ} {F F' : Fld} [NumberField F] [NumberField F']

theorem smul_one_mv {m : ℕ} (b : ℂ) (w : Fin m → ℂ) : Matrix.mulVec (b • (1 : NonSolubleDescent.Mat m)) w = b • w := by
  first
  | rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  | (ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply])
  | (ext i; simp [Matrix.mulVec, Matrix.one_apply])

theorem dim_one {m : ℕ} (θ : Gal F →* NonSolubleDescent.Mat m) (irr : NonSolubleDescent.Irr θ) (χ : Gal F' →* ℂˣ) (sc : ScG θ χ⁻¹) {c : G}
    (hc : c ∈ Gal F) (hcn : c ∉ Gal F')
    (hprod : ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal F' → h ∉ Gal F' → g * h ∈ Gal F') (hcc : c * c = 1) : m = 1 := by
  obtain ⟨hm, hirr⟩ := irr
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let c' : Gal F := ⟨c, hc⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (θ c'))
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have ev : Matrix.mulVec (θ c') v = μ • v := by
    have := Module.End.mem_eigenspace_iff.1 hv.1
    rwa [Matrix.toLin'_apply] at this
  have scale₃ : ∀ g : Gal F, (g : G) ∈ Gal F' → ∃ b : ℂ, θ g = b • (1 : NonSolubleDescent.Mat m) := fun g h =>
    ⟨_, sc ⟨g, h⟩ g rfl⟩
  have inv : ∀ g : Gal F, ∀ w ∈ Submodule.span ℂ {v}, Matrix.mulVec (θ g) w ∈ Submodule.span ℂ {v} := by
    intro g w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [Matrix.mulVec_smul]
    refine Submodule.smul_mem _ a ?_
    by_cases h : (g : G) ∈ Gal F'
    · obtain ⟨b, hb⟩ := scale₃ g h
      rw [hb, smul_one_mv]
      exact Submodule.smul_mem _ b (Submodule.mem_span_singleton_self v)
    · have h1 : c * (g : G) ∈ Gal F' := hprod c hc g g.2 hcn h
      obtain ⟨b, hb⟩ := scale₃ (c' * g) h1
      have e : g = c' * (c' * g) := by
        apply Subtype.ext
        show (g : G) = c * (c * g)
        rw [← mul_assoc, hcc, one_mul]
      rw [e, map_mul, ← Matrix.mulVec_mulVec, hb, smul_one_mv, Matrix.mulVec_smul, ev, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  rcases hirr _ inv with h | h
  · exact absurd (Submodule.span_singleton_eq_bot.1 h) hv.2
  · have := finrank_span_singleton (K := ℂ) hv.2
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    exact this

theorem trace_function_conj_invariant {m : ℕ} (θ : Gal F →* NonSolubleDescent.Mat m) (s : G) (hs : s ∈ Gal F) :
    cjF s (exF fun g => (θ g).trace) = exF fun g => (θ g).trace := by
  funext P g
  simp only [cjF, NonSolubleDescent.exF, WeilDeligneTheory.subgroupExtendByZero₃]
  by_cases h : g ∈ Gal F
  · have h' : s⁻¹ * g * s ∈ Gal F := mul_mem (mul_mem (inv_mem hs) h) hs
    rw [dif_pos h', dif_pos h]
    have e : (⟨s⁻¹ * g * s, h'⟩ : Gal F) = (⟨s, hs⟩ : Gal F)⁻¹ * ⟨g, h⟩ * ⟨s, hs⟩ := rfl
    rw [e, map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, mul_inv_cancel, map_one, one_mul]
  · have h' : s⁻¹ * g * s ∉ Gal F := fun m => h (by
      have := mul_mem (mul_mem hs m) (inv_mem hs)
      simpa [mul_assoc] using this)
    rw [dif_neg h', dif_neg h]

theorem ind_self (Θ : Fn) (hΘ : ∀ s ∈ Gal F, cjF s Θ = Θ) : inducedWeilFunction F F Θ = Θ := by
  haveI : Subsingleton (Gal F ⧸ (Gal F).subgroupOf (Gal F)) :=
    ⟨fun a b => Quotient.inductionOn₂' a b fun x y => QuotientGroup.eq.2 (by simp [Subgroup.subgroupOf_self])⟩
  haveI : Unique (Gal F ⧸ (Gal F).subgroupOf (Gal F)) := uniqueOfSubsingleton (QuotientGroup.mk 1)
  funext P g
  simp only [inducedWeilFunction]
  rw [finsum_unique]
  exact congrFun (congrFun (hΘ _ (Subtype.property _)) P) g

theorem fibre [IsCMField F'] (hn : 0 < n) (gal : GalOver F F') {c : G} (hc : c ∈ Gal F) (hcn : c ∉ Gal F')
    (hcc : c * c = 1) (hprod : ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal F' → h ∉ Gal F' → g * h ∈ Gal F')
    (π' : Cusp F' (Fin n)) (u' : π'.Unitary) (χ : Gal F' →* ℂˣ) (π₀ : Cusp F (Fin n)) (fl : SolubleTowers.HasFiniteLevel₅ χ) (iv : IsConjInvariantGaloisChar F χ)
    (u0 : π₀.Unitary) (ae0 : AgreeAtAlmostAllPrimes F (inF F' * tf F {cf π₀ hn}) (exF (fun g => (χ g : ℂ)) * tf F' {cf π' hn}))
    (σ : CF F) (uσ : σ.f.Unitary) (aeσ : AgreeAtAlmostAllPrimes F (inF F' * tf F {σ}) (tf F' {cf π' hn})) :
    ∃ θ : Gal F →* ℂˣ, SolubleTowers.HasFiniteLevel₅ θ ∧ (∀ (x : Gal F') (y : Gal F), (y : G) = x → θ y = (χ x)⁻¹) ∧
      AgreeAtAlmostAllPrimes F (tf F {σ}) (exF (fun g => (θ g : ℂ)) * tf F {cf π₀ hn}) := by
  have fb := (NonSolubleDescent.B.fib F F F' (cf π' hn) (cf π₀ hn) χ le_rfl gal.1 gal (Or.inr inferInstance) u' u0
    (fun s hs _ => hs) fl iv ae0).2 σ 0 uσ (fun _ h => absurd h (Multiset.notMem_zero _)) (by simpa using aeσ)
  obtain ⟨m, θm, flm, irr, sc, aeL⟩ := fb
  obtain rfl : m = 1 := dim_one θm irr χ sc hc hcn hprod hcc
  let θ : Gal F →* ℂˣ := (Matrix.detMonoidHom.comp θm).toHomUnits
  have tr : ∀ g, (θm g).trace = (θ g : ℂ) := fun g => by
    simp [θ, Matrix.trace_fin_one, Matrix.det_fin_one]
  refine ⟨θ, ?_, fun x y e => ?_, ?_⟩
  · obtain ⟨N, fdN, hN⟩ := flm
    exact ⟨N, fdN, fun g hg => Units.ext (by simp [θ, hN g hg])⟩
  · apply Units.ext
    rw [← tr, sc x y e]
    simp [Matrix.trace_fin_one]
  · have e1 : lift F (cf π₀ hn) θm = exF (fun g => (θm g).trace) * tf F {cf π₀ hn} := by
      unfold lift
      refine ind_self _ fun s hs => ?_
      rw [GaloisInvariantCharacters.conjFn_mul_distrib, trace_function_conj_invariant θm s hs]
      exact congrArg _ (TraceFunctionAlmostEqual.conjFn_multisetTrace fsA le_rfl (satI {cf π₀ hn}) s hs)
    rw [e1] at aeL
    convert aeL using 3
    funext g
    exact (tr g).symm

end DworkFamily.X.QuadraticBaseChangeFibre
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open NonSolubleDescent AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.QuadraticBaseChangeDual

variable {n : ℕ} {F F' : Fld} [NumberField F] [NumberField F']

theorem dual_st (hn : 0 < n) (π : Cusp F (Fin n)) : AgreeAtAlmostAllPrimes F (tf F {cf π.dual hn}) (stF (tf F {cf π hn})) := by
  refine TraceFunctionModel.ae_trans (TraceFunctionAlmostEqual.traceFunction_ae_eq_of_eventually_eq fsA le_rfl _ (fun v => (satI {cf π hn} v).map (·⁻¹)) ?_)
    ((fsA F F le_rfl).2.2.2.2.2 _ 0).2.2.1
  have := ((NonSolubleDescent.B.au F).1 {cf π hn}).2.2.1
  filter_upwards [this] with v hv
  rw [← hv]
  simp [AutomorphicTensorProduct.dualI]

omit [NumberField F] [NumberField F'] in
theorem in_st (k : Fld) (Θ : Fn) : inF k * stF Θ = stF (inF k * Θ) := by
  funext P g
  simp only [Pi.mul_apply, stF, inF, inv_mem_iff]

theorem dual_traceFunction_ae_eq (hn : 0 < n) (π : Cusp F (Fin n)) (π' : Cusp F' (Fin n))
    (ae : AgreeAtAlmostAllPrimes F (inF F' * tf F {cf π hn}) (tf F' {cf π' hn}))
    (st : AgreeAtAlmostAllPrimes F (stF (tf F' {cf π' hn})) (tf F' {cf π' hn})) :
    AgreeAtAlmostAllPrimes F (inF F' * tf F {cf π.dual hn}) (tf F' {cf π' hn}) := by
  have e1 := TraceFunctionModel.ae_mul (TraceFunctionModel.ae_refl (inF F')) (dual_st hn π)
  rw [in_st] at e1
  exact TraceFunctionModel.ae_trans e1 (TraceFunctionModel.ae_trans ((fsA F F le_rfl).2.2.2.1 _ _ ae) st)

omit [NumberField F] in
theorem eps_ex (χ : Gal F' →* ℂˣ) (A₀ A₁ A₂ : Fn) (θ₁ θ₂ : Gal F →* ℂˣ) (fl₁ : SolubleTowers.HasFiniteLevel₅ θ₁) (fl₂ : SolubleTowers.HasFiniteLevel₅ θ₂)
    (h₁ : ∀ (x : Gal F') (y : Gal F), (y : G) = x → θ₁ y = (χ x)⁻¹)
    (h₂ : ∀ (x : Gal F') (y : Gal F), (y : G) = x → θ₂ y = (χ x)⁻¹)
    (a₁ : AgreeAtAlmostAllPrimes F A₁ (exF (fun g => (θ₁ g : ℂ)) * A₀)) (a₂ : AgreeAtAlmostAllPrimes F A₂ (exF (fun g => (θ₂ g : ℂ)) * A₀)) :
    ∃ ε : Gal F →* ℂˣ, SolubleTowers.HasFiniteLevel₅ ε ∧ (∀ y : Gal F, (y : G) ∈ Gal F' → ε y = 1) ∧
      AgreeAtAlmostAllPrimes F A₂ (exF (fun g => (ε g : ℂ)) * A₁) := by
  refine ⟨θ₂ * θ₁⁻¹, ?_, fun y hy => ?_, ?_⟩
  · obtain ⟨N₁, f₁, k₁⟩ := fl₁
    obtain ⟨N₂, f₂, k₂⟩ := fl₂
    have := f₁
    have := f₂
    refine ⟨N₁ ⊔ N₂, inferInstance, fun g hg => ?_⟩
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, k₁ g (QuadraticConjugationData.gal_le le_sup_left hg),
      k₂ g (QuadraticConjugationData.gal_le le_sup_right hg), inv_one, mul_one]
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, h₁ ⟨y, hy⟩ y rfl, h₂ ⟨y, hy⟩ y rfl, mul_inv_cancel]
  · have e : exF (fun g => (θ₂ g : ℂ)) * A₀ = exF (fun g => ((θ₂ * θ₁⁻¹) g : ℂ)) * (exF (fun g => (θ₁ g : ℂ)) * A₀) := by
      funext P g
      simp only [Pi.mul_apply, NonSolubleDescent.exF, WeilDeligneTheory.subgroupExtendByZero₃]
      by_cases h : g ∈ Gal F
      · rw [dif_pos h, dif_pos h, dif_pos h, ← mul_assoc, ← Units.val_mul, MonoidHom.mul_apply, MonoidHom.inv_apply,
          inv_mul_cancel_right]
      · rw [dif_neg h, dif_neg h, dif_neg h]; ring
    rw [e] at a₂
    exact TraceFunctionModel.ae_trans a₂ (TraceFunctionModel.ae_mul (TraceFunctionModel.ae_refl _) (TraceFunctionModel.ae_symm a₁))

end DworkFamily.X.QuadraticBaseChangeDual
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open NonSolubleDescent AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.QuadraticDescentSelfDual

variable {n : ℕ} {F : Fld} [NumberField F]

theorem single_ae (a b : AutomorphicTensorProduct.Pl F → ℂ) (ha : ∀ v, a v ≠ 0) (hb : ∀ v, b v ≠ 0)
    (e : AgreeAtAlmostAllPrimes F (multisetTrace F fun v => {a v}) (multisetTrace F fun v => {b v})) : ∀ᶠ v in cofinite, a v = b v := by
  have := TraceFunctionAlmostEqual.t_inj fsA le_rfl _ _ (Eventually.of_forall fun v => by simpa using (ha v).symm)
    (Eventually.of_forall fun v => by simpa using (hb v).symm) e
  filter_upwards [this] with v hv using Multiset.singleton_inj.1 hv

theorem ex_mul (f g : Gal F → ℂ) : exF f * exF g = exF (fun x => f x * g x) := by
  funext P x
  simp only [Pi.mul_apply, NonSolubleDescent.exF, WeilDeligneTheory.subgroupExtendByZero₃]
  split_ifs <;> simp

theorem ex_one : exF (fun _ : Gal F => (1 : ℂ)) = inF F := by
  funext P x
  simp only [NonSolubleDescent.exF, WeilDeligneTheory.subgroupExtendByZero₃, NonSolubleDescent.inF]
  split_ifs <;> rfl

theorem multisetTrace_singleton_mul (a b : AutomorphicTensorProduct.Pl F → ℂ) : multisetTrace F (fun v => {a v}) * multisetTrace F (fun v => {b v}) = multisetTrace F fun v => {a v * b v} := by
  rw [← TraceFunctionAlmostEqual.multisetTrace_tens fsA le_rfl]
  simp only [TraceFunctionAlmostEqual.tens_singleton_singleton]

theorem prod_smul (z : ℂ) (S : Multiset ℂ) : (S.map (z * ·)).prod = z ^ S.card * S.prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp [ih, pow_succ]; ring

theorem prod_inv (S : Multiset ℂ) : (S.map (·⁻¹)).prod = S.prod⁻¹ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp [ih, mul_comm]

theorem self_dual (hn : 0 < n) (od : Odd n) {c : G} (hc : c ∈ Gal F) (hcc : c * c = 1) {F' : Fld}
    (hcn : c ∉ Gal F') (hprod : ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal F' → h ∉ Gal F' → g * h ∈ Gal F')
    (π : Cusp F (Fin n)) (u : π.Unitary) (ε : Gal F →* ℂˣ) (flε : SolubleTowers.HasFiniteLevel₅ ε)
    (triv : ∀ y : Gal F, (y : G) ∈ Gal F' → ε y = 1)
    (ae : AgreeAtAlmostAllPrimes F (tf F {cf π.dual hn}) (exF (fun g => (ε g : ℂ)) * tf F {cf π hn})) : π.dual = π := by
  let c' : Gal F := ⟨c, hc⟩
  have cc : c' * c' = 1 := Subtype.ext hcc
  have esq : ∀ g : Gal F, ε g * ε g = 1 := fun g => by
    rw [← map_mul]
    by_cases h : (g : G) ∈ Gal F'
    · exact triv _ (mul_mem h h)
    · exact triv _ (hprod g g.2 g g.2 h h)
  obtain ⟨k, hk⟩ := od
  obtain ⟨z, hz, -⟩ := (NonSolubleDescent.fsC NonSolubleDescent.fl) F F le_rfl ε flε
  have z2 : ∀ᶠ v in cofinite, (z v : ℂ) * z v = 1 := by
    refine single_ae _ (fun _ => 1) (fun v => by simp) (fun _ => one_ne_zero) ?_
    rw [← multisetTrace_singleton_mul]
    refine TraceFunctionModel.ae_trans (TraceFunctionModel.ae_mul hz hz) ?_
    rw [ex_mul]
    refine TraceFunctionModel.ae_trans ?_ (TraceFunctionModel.ae_symm (TraceFunctionAlmostEqual.t_one fsA le_rfl))
    rw [← ex_one]
    simp only [← Units.val_mul, esq, Units.val_one]
    exact TraceFunctionModel.ae_refl _
  have s1 : ∀ᶠ v in cofinite, satI {cf π.dual hn} v = (satI {cf π hn} v).map ((z v : ℂ) * ·) := by
    have e : AgreeAtAlmostAllPrimes F (tf F {cf π.dual hn}) (multisetTrace F fun v => (satI {cf π hn} v).map ((z v : ℂ) * ·)) := by
      refine TraceFunctionModel.ae_trans ae ?_
      have := TraceFunctionModel.ae_mul (TraceFunctionModel.ae_symm hz) (TraceFunctionModel.ae_refl (multisetTrace F (satI {cf π hn})))
      rw [← TraceFunctionAlmostEqual.multisetTrace_tens fsA le_rfl] at this
      simp only [TraceFunctionAlmostEqual.tens_s] at this
      exact this
    refine TraceFunctionAlmostEqual.t_inj fsA le_rfl _ _ (TraceFunctionAlmostEqual.nz NonSolubleDescent.B.au _) ?_ e
    filter_upwards [TraceFunctionAlmostEqual.nz NonSolubleDescent.B.au ({cf π hn} : Isob F)] with v hv m
    obtain ⟨a, ha, h0⟩ := Multiset.mem_map.1 m
    exact hv ((mul_eq_zero.1 h0).resolve_left (Units.ne_zero _) ▸ ha)
  have s2 := ((NonSolubleDescent.B.au F).1 {cf π hn}).2.2.1
  have s3 := ((NonSolubleDescent.B.au F).1 {cf π hn}).2.1
  obtain ⟨ω, -, hω⟩ := ((NonSolubleDescent.B.au F).2.2.2.1 (cf π hn) u).2.2.2
  have w2 : ∀ᶠ v in cofinite, NonSolubleDescent.val ω v ^ 2 * z v = 1 := by
    filter_upwards [s1, s2, s3, hω, z2] with v h1 h2 h3 h4 h5
    have hd : dualI ({cf π hn} : Isob F) = {cf π.dual hn} := by simp [AutomorphicTensorProduct.dualI]
    rw [hd, h1] at h2
    have e := congrArg Multiset.prod h2
    rw [prod_inv, prod_smul, h3, ← h4] at e
    have r : (AutomorphicTensorProduct.rank ({cf π hn} : Isob F)) = n := by simp [AutomorphicTensorProduct.rank]
    rw [r, hk, pow_succ, pow_mul, pow_two, h5, one_pow, one_mul] at e
    calc NonSolubleDescent.val ω v ^ 2 * z v = NonSolubleDescent.val ω v * (z v * NonSolubleDescent.val ω v) := by ring
      _ = NonSolubleDescent.val ω v * (NonSolubleDescent.val ω v)⁻¹ := by rw [← e]
      _ = 1 := mul_inv_cancel₀ (TraceFunctionAlmostEqual.val_ne ω v)
  have w4 : ∀ᶠ v in cofinite, NonSolubleDescent.val (ω.pow 4) v = NonSolubleDescent.val (AutomorphicRepresentationsGL.Hecke.one F) v := by
    filter_upwards [w2, z2] with v h1 h2
    have : NonSolubleDescent.val ω v ^ 4 = 1 := by
      calc NonSolubleDescent.val ω v ^ 4 = (NonSolubleDescent.val ω v ^ 2 * z v) ^ 2 * ((z v : ℂ) * z v)⁻¹ := by
            rw [h2, inv_one, mul_one]; ring_nf; rw [show (z v : ℂ) ^ 2 = z v * z v by ring, h2, mul_one]
        _ = 1 := by rw [h1, h2]; simp
    simpa [NonSolubleDescent.val, AutomorphicRepresentationsGL.Hecke.pow, AutomorphicRepresentationsGL.Hecke.one] using this
  have heq := ((NonSolubleDescent.B.au F).2.1 (ω.pow 4)).2.2 (AutomorphicRepresentationsGL.Hecke.one F) w4
  have fin : IsOfFinOrder ω.χ := isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, by
    have h4 : ω.χ ^ (4 : ℤ) = 1 := by simpa [AutomorphicRepresentationsGL.Hecke.pow, AutomorphicRepresentationsGL.Hecke.one] using congrArg AutomorphicRepresentationsGL.Hecke.χ heq
    rw [← zpow_natCast]
    exact h4⟩
  obtain ⟨ψ, flψ, aψ⟩ := (NonSolubleDescent.B.ag F F le_rfl).2.1 ω fin
  obtain ⟨z', hz', -⟩ := (NonSolubleDescent.fsC NonSolubleDescent.fl) F F le_rfl ψ flψ
  have wz : ∀ᶠ v in cofinite, NonSolubleDescent.val ω v = z' v :=
    single_ae _ _ (TraceFunctionAlmostEqual.val_ne ω) (fun v => Units.ne_zero _) (TraceFunctionModel.ae_trans
      (TraceFunctionModel.ae_symm (TraceFunctionAlmostEqual.sing fsA NonSolubleDescent.B.au le_rfl ω)) (TraceFunctionModel.ae_trans aψ (TraceFunctionModel.ae_symm hz')))
  have eA : AgreeAtAlmostAllPrimes F (exF fun g => (ψ g : ℂ) * ψ g * ε g) (inF F) := by
    rw [← ex_mul, ← ex_mul]
    refine TraceFunctionModel.ae_trans (TraceFunctionModel.ae_mul (TraceFunctionModel.ae_mul (TraceFunctionModel.ae_symm hz') (TraceFunctionModel.ae_symm hz')) (TraceFunctionModel.ae_symm hz)) ?_
    rw [multisetTrace_singleton_mul, multisetTrace_singleton_mul]
    refine TraceFunctionModel.ae_trans (TraceFunctionAlmostEqual.traceFunction_ae_eq_of_eventually_eq fsA le_rfl _ (fun _ => {1}) ?_) (TraceFunctionAlmostEqual.t_one fsA le_rfl)
    filter_upwards [w2, wz] with v h1 h2
    rw [← h2, ← h1]; ring_nf
  let f : Gal F → ℂ := fun g => (ψ g : ℂ) * ψ g * ε g - 1
  have hf : exF f = (exF fun g => (ψ g : ℂ) * ψ g * ε g) - inF F := by
    funext P x
    simp only [Pi.sub_apply, NonSolubleDescent.exF, WeilDeligneTheory.subgroupExtendByZero₃, NonSolubleDescent.inF, f]
    split_ifs <;> simp
  have ae0 : AgreeAtAlmostAllPrimes F (exF f) 0 := by
    obtain ⟨B, h⟩ := eA
    exact ⟨B, fun P hP hO g hg => by rw [hf]; simp [h P hP hO g hg]⟩
  obtain ⟨Nψ, fψ, kψ⟩ := flψ
  obtain ⟨Nε, fε, kε⟩ := flε
  have := fψ
  have := fε
  obtain ⟨M, _, galM, hXM⟩ := NonSolubleDescent.fl.2.2.2.1 F (Nψ ⊔ Nε) inferInstance
  have f0 := (NonSolubleDescent.B.ag F F le_rfl).2.2 M f inferInstance galM (fun g h hh => by
    have h1 := QuadraticConjugationData.gal_le hXM hh
    simp only [f, map_mul, kψ h (QuadraticConjugationData.gal_le le_sup_left h1), kε h (QuadraticConjugationData.gal_le le_sup_right h1), mul_one]) ae0
  have fc := congrFun f0 c'
  have ψc : (ψ c' : ℂ) * ψ c' = 1 := by rw [← Units.val_mul, ← map_mul, cc, map_one, Units.val_one]
  simp only [f, ψc, one_mul, Pi.zero_apply, sub_eq_zero] at fc
  have εc : ε c' = 1 := Units.ext fc
  have ε1 : ∀ g : Gal F, ε g = 1 := fun g => by
    by_cases h : (g : G) ∈ Gal F'
    · exact triv g h
    · have := triv (c' * g) (hprod c hc g g.2 hcn h)
      rwa [map_mul, εc, one_mul] at this
  have exε : exF (fun g => (ε g : ℂ)) = inF F := by
    rw [← ex_one]; congr 1; funext g; rw [ε1]; rfl
  have inv : inF F * tf F {cf π hn} = tf F {cf π hn} := ((fsA F F le_rfl).2.2.2.2.2 (satI {cf π hn}) 0).2.2.2.1
  rw [exε, inv] at ae
  have ud : π.dual.Unitary := ((NonSolubleDescent.B.au F).2.2.2.1 (cf π hn) u).1
  have sm := NonSolubleDescent.B.I.smo F {cf π.dual hn} {cf π hn} (TraceFunctionAlmostEqual.unit_s ud) (TraceFunctionAlmostEqual.unit_s u)
    (TraceFunctionAlmostEqual.t_inj fsA le_rfl _ _ (TraceFunctionAlmostEqual.nz NonSolubleDescent.B.au _) (TraceFunctionAlmostEqual.nz NonSolubleDescent.B.au _) ae)
  have e1 := congrArg (fun x : CF F => x.1) (Multiset.singleton_inj.1 sm)
  exact eq_of_heq (Sigma.mk.inj_iff.1 e1).2

end DworkFamily.X.QuadraticDescentSelfDual
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open NonSolubleDescent AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.RegularAlgebraicDescent

variable {n : ℕ} {F F' : Fld} [NumberField F] [NumberField F']

theorem ext_emb (h : F ≤ F') (τ : F →+* ℂ) : ∃ φ : F' →+* ℂ, φ.comp (AutomorphicRepresentationsGL.incl h) = τ := by
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_ext F τ
  exact ⟨φ.comp (algebraMap F' Qb), RingHom.ext fun x => hφ x⟩

theorem regularAlgebraic_of_baseChange₂ [IsTotallyReal F] (tK : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F') (π : Cusp F (Fin n)) (π' : Cusp F' (Fin n)) (u : π.Unitary)
    (u' : π'.Unitary) (bc : PolarisedDeformation.IsWeakBaseChangeOf π π') (ra : π'.IsRegularAlgebraic) : π.IsRegularAlgebraic := by
  obtain ⟨h, hn, w⟩ := bc
  have inf : ∀ φ : F' →+* ℂ, π'.inf φ = π.inf (φ.comp (AutomorphicRepresentationsGL.incl h)) := fun φ => by
    have := TotallyRealModularity.BaseChangeInfinitesimalCharacter.inf_tr CyclicBaseChange.T.reRes h tK (TraceFunctionAlmostEqual.unit_s (π := cf π hn) u) (TraceFunctionAlmostEqual.unit_s (π := cf π' hn) u') w φ
    simpa [BaseChangeAndInduction.isobaricInfinitesimalCharacter] using this
  obtain ⟨a', ha'⟩ := ra
  choose e he using ext_emb h
  refine ⟨fun τ => a' (e τ), fun τ => ⟨(ha' (e τ)).1, ?_⟩⟩
  rw [← (ha' (e τ)).2, inf, he]

end DworkFamily.X.RegularAlgebraicDescent
end
end
section

namespace DworkFamily.X.T

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

theorem quadDescent : QuadDescent := by
  intro n hn hn2 p _ F F' _ _ _ ι r π' hTR hle hkp hr conjSelfDual₂ hra hatt
  have : IsTotallyReal F := hTR.2
  have hn0 : 0 < n := hn.pos
  have od : Odd n := hn.odd_of_ne_two hn2
  obtain ⟨c, hc, hcn, hcc, hca⟩ := DworkFamily.X.QuadraticConjugationData.conj_data hTR hkp
  obtain ⟨hprod, -⟩ := DworkFamily.X.T.RegularAlgebraicTwist₂.idx_two hkp
  have gal := DworkFamily.X.QuadraticConjugationData.gal_over hle hkp
  have u' : π'.Unitary := conjSelfDual₂.1
  have hI := DworkFamily.X.QuadraticBaseChangeTrace.inv_ae hn0 od gal hr hatt
  have st := DworkFamily.X.QuadraticBaseChangeTrace.st_ae hn0 od gal hr hatt conjSelfDual₂ hc hcc hca
  have cop : n.Coprime (F.relfinrank F') := by
    rw [DworkFamily.X.QuadraticConjugationData.rank_two hle hkp]
    exact (Nat.coprime_primes hn Nat.prime_two).2 hn2
  obtain ⟨χ, π₀, fl, iv, u0, ae0⟩ := DworkFamily.X.QuadraticDescentTwist.descent hn0 gal cop π' u' hI
  obtain ⟨π, u, ae⟩ := DworkFamily.X.QuadraticDescentTwist.twist hn0 gal hc hcn hcc hprod π' χ π₀ fl iv u0 ae0
  have aeD := DworkFamily.X.QuadraticBaseChangeDual.dual_traceFunction_ae_eq hn0 π π' ae st
  have ud : π.dual.Unitary := ((NonSolubleDescent.B.au F).2.2.2.1 (AutomorphicTensorProduct.cf π hn0) u).1
  obtain ⟨θ₁, f₁, h₁, a₁⟩ :=
    DworkFamily.X.QuadraticBaseChangeFibre.fibre hn0 gal hc hcn hcc hprod π' u' χ π₀ fl iv u0 ae0 (AutomorphicTensorProduct.cf π hn0) u ae
  obtain ⟨θ₂, f₂, h₂, a₂⟩ :=
    DworkFamily.X.QuadraticBaseChangeFibre.fibre hn0 gal hc hcn hcc hprod π' u' χ π₀ fl iv u0 ae0 (AutomorphicTensorProduct.cf π.dual hn0) ud aeD
  obtain ⟨ε, fε, tε, aε⟩ := DworkFamily.X.QuadraticBaseChangeDual.eps_ex χ _ _ _ θ₁ θ₂ f₁ f₂ h₁ h₂ a₁ a₂
  have sd := DworkFamily.X.QuadraticDescentSelfDual.self_dual hn0 od hc hcc hcn hprod π u ε fε tε aε
  have bc := DworkFamily.X.QuadraticDescentTwist.weakBaseChange_of_traceFunction_ae_eq hn0 hle π π' ae
  exact ⟨π, u, DworkFamily.X.RegularAlgebraicDescent.regularAlgebraic_of_baseChange₂ (Or.inr inferInstance) π π' u u' bc hra, sd, bc⟩

end DworkFamily.X.T

end
section

open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DworkFamily.X.QuadraticSignCharacter
open DworkFamily.X.T

variable {p : ℕ} [Fact p.Prime]

theorem ite_cont {X : Type} [TopologicalSpace X] (F' : Fld) [NumberField F'] (a b : X) :
    Continuous fun g : G => if g ∈ Gal F' then a else b := by
  have hc : IsClopen {g : G | g ∈ Gal F'} := ⟨isClosed_Gal F', isOpen_Gal F'⟩
  refine continuous_if (fun g hg => ?_) continuousOn_const continuousOn_const
  rw [hc.frontier_eq] at hg
  exact absurd hg (Set.notMem_empty g)

theorem mul_out {F F' : Fld} [NumberField F'] [IsCMField F'] (hkp : PolarisedDeformation.kp F' = F) {g h : G} (hg : g ∈ Gal F)
    (hh : h ∈ Gal F) (gn : g ∉ Gal F') (hn : h ∉ Gal F') : g * h ∈ Gal F' := by
  have i2 : (Gal F').relIndex (Gal F) = 2 := by
    have := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two F'
    rwa [PolarisedDeformation.kb.maximalReal_eq_maximalReal F', hkp] at this
  exact (Subgroup.mul_mem_iff_of_index_two (H := (Gal F').subgroupOf (Gal F)) i2 (a := ⟨g, hg⟩)
    (b := ⟨h, hh⟩)).2 (iff_of_false gn hn)

theorem sgn_hom {F F' : Fld} [NumberField F'] [IsCMField F'] (hkp : PolarisedDeformation.kp F' = F) :
    IsHom (Gal F) (quadSgn p F') := fun a ha b hb => by
  unfold quadSgn
  by_cases h1 : a ∈ Gal F' <;> by_cases h2 : b ∈ Gal F'
  · simp [h1, h2, mul_mem h1 h2]
  · have : a * b ∉ Gal F' := fun e => h2 (by simpa using mul_mem (inv_mem h1) e)
    simp [h1, h2, this]
  · have : a * b ∉ Gal F' := fun e => h1 (by simpa using mul_mem e (inv_mem h2))
    simp [h1, h2, this]
  · simp [h1, h2, mul_out hkp ha hb h1 h2]

theorem quadSgn_isCharacter {F F' : Fld} [NumberField F'] [IsCMField F'] (hkp : PolarisedDeformation.kp F' = F) :
    TensorProductLifting.IsCh (Gal F) (quadSgn p F') := by
  refine ⟨sgn_hom hkp, Continuous.continuousOn ?_⟩
  have e : (fun g => ((quadSgn p F' g : Ol p) : Ql p)) = fun g => if g ∈ Gal F' then (1 : Ql p) else -1 := by
    funext g
    unfold quadSgn
    split_ifs <;> simp
  rw [e]
  exact ite_cont F' _ _

theorem sgn_isChr {F F' : Fld} [NumberField F'] [IsCMField F'] (hkp : PolarisedDeformation.kp F' = F) :
    AutomorphicRepresentationsGL.IsChr (Gal F) fun g => ((quadSgn p F' g : Ol p) : Ql p) := by
  refine ⟨fun a ha b hb => by simp [sgn_hom hkp a ha b hb], by simp [quadSgn, one_mem], Continuous.continuousOn ?_⟩
  have e : (fun g => ((quadSgn p F' g : Ol p) : Ql p)) = fun g => if g ∈ Gal F' then (1 : Ql p) else -1 := by
    funext g
    unfold quadSgn
    split_ifs <;> simp
  rw [e]
  exact ite_cont F' _ _

end DworkFamily.X.QuadraticSignCharacter

namespace DworkFamily.X.T
open DworkFamily.X.QuadraticSignCharacter

theorem quadSign : QuadSign := by
  intro p _ F F' _ _ _ ι _ _ hkp
  have hμ := sgn_isChr (p := p) hkp
  let d : Gal F →* ℂˣ := MonoidHom.toHomUnits ⟨⟨fun g => ι ((quadSgn p F' g : Ol p) : Ql p), by simp [hμ.2.1]⟩,
    fun x y => by simp only [Subgroup.coe_mul, hμ.1 _ x.2 _ y.2, map_mul]⟩
  have dv : ∀ g, (d g : ℂ) = ι ((quadSgn p F' g : Ol p) : Ql p) := fun _ => rfl
  have d1 : ∀ g : Gal F, (g : G) ∈ Gal F' → d g = 1 := fun g hg => Units.ext (by
    rw [dv]; simp [quadSgn, hg])
  have d2 : ∀ g, d g ^ 2 = 1 := fun g => Units.ext (by
    rw [Units.val_pow_eq_pow_val, dv]
    unfold quadSgn
    split_ifs <;> simp)
  have cd : Continuous d := AutomorphicRepresentationsGL.cont_fin inferInstance d1
  obtain ⟨η, A⟩ := AutomorphicRepresentationsGL.exists_artin_heckeCharacter ClassFieldsTheory.classFieldTheory_of_reciprocity cd
  have e2 : ∀ x, η.χ x ^ 2 = 1 := AutomorphicRepresentationsGL.IsArt.pow cd A 2 d2
  have hu : η.cusp.Unitary := (AutomorphicRepresentationsGL.Hecke.unitary_iff η).2 fun x => by
    have := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (e2 x)
    simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have hc : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η fun g => ((quadSgn p F' g : Ol p) : Ql p) := ⟨hμ, fun P hP hl w => by
    have m := ((WeilDeligneTheory.weil.le (AutomorphicRepresentationsGL.ptk F P hP)).2 w.2).2
    have h4 := (LocalCoefficients.wlf.hecke.spec F ℂˣ d cd).2.2.2 (AutomorphicRepresentationsGL.ptk F P hP).v P hP (AutomorphicRepresentationsGL.ptk F P hP).ov w ⟨w, m⟩ _ rfl (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion _ _)
    rw [AutomorphicRepresentationsGL.Hecke.loc_apply, A]
    exact congrArg Units.val h4.symm⟩
  have e0 : η.mul (AutomorphicRepresentationsGL.Hecke.abs F (-(((0 : ℤ) : ℂ) / 2))) = η := AutomorphicRepresentationsGL.Hecke.ext' fun x => by
    simp [AutomorphicRepresentationsGL.Hecke.mul, AutomorphicRepresentationsGL.Hecke.abs, AutomorphicRepresentationsGL.Hecke.mk']
  refine ⟨η, 0, hu, e2, TotallyRealModularity.PrescribedInfinityComponent.attached_rank_one_of_reciprocity (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (quadSgn_isCharacter hkp)) ?_⟩
  rw [e0]
  exact hc

end DworkFamily.X.T

end
end
section

namespace DworkFamily.X.T

theorem fontaineMazurTotallyRealCyclotomic_holds : DworkFamily.FontaineMazurTotallyRealCyclotomic :=
  DworkFamily.fontaineMazurTotallyRealCyclotomic_of_cm DworkFamily.fontaineMazur_regularWeights_holds cmQuad (quadDesc quadDescent quadSign)

end DworkFamily.X.T

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial
open scoped Matrix

noncomputable section
namespace DworkFamily.FontaineMazurIrreducibleVariants
variable {p n : ℕ} [Fact p.Prime] {F : Fld}

theorem irrOfRes {r : Rep n (Ol p)} (h : DworkFamily.St.IrrRes F r) : Irr (Gal F ⊓ Gal (cyc p)) (red r) := h

theorem autOfHyp [NumberField F] [IsCMField F] {C C' : ℕ} (hn : n.Prime) (hn2 : n ≠ 2)
    (hC : ∀ (F : Fld) [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p), C < p →
      n * n < (Gal (cyc p)).relIndex (Gal F) → IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
      (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) → IsRegularHodgeTate n μ →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
      PolarisedDeformation.Big F (red r) →
      ∃ π : AutomorphicRepresentationsGL.Cusp F (Fin n), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ InfMu ι μ π ∧ PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) r)
    (hC' : ∀ (K : Fld) (R : Rep n (Ol p)), C' < p → FiniteDimensional ℚ K → IsRep (Gal K) R →
      Irr (Gal K ⊓ Gal (cyc p)) (red R) → PolarisedDeformation.Big K (red R))
    {ι : Ql p ≃+* ℂ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} (hp : max C C' < p)
    (hz : n * n < (Gal (cyc p)).relIndex (Gal F)) (H : DworkFamily.St.ResiduallyIrreducibleHypotheses F μ r) :
    DworkFamily.St.IsAutomorphicOfWeight₂ F ι μ (AutomorphyLifting.LiftingStatements.gen r) := by
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep H.rep hX
  obtain ⟨π, c, -, hI, ha⟩ := hC F ι r μ (lt_of_le_of_lt (le_max_left _ _) hp) hz hr
    (DworkFamily.SatakeParameterLemmas.pol_lift H.rep hX fun s hs => (H.pol s hs).imp fun X h => h.2) H.unr H.reg
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := H.pcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    (hC' F r (lt_of_le_of_lt (le_max_right _ _) hp) inferInstance hr (irrOfRes H.irr))
  exact DworkFamily.BrauerSubgroupMaps.out hn hn2 c hI ha

theorem offParts {B₀ B : Finset ℕ} {l q : ℕ} (hl : l.Prime) (hq : q.Prime) {P : Ideal Zb}
    (h : Off (B₀ ∪ B ∪ {l, q}) P) : Off B₀ P ∧ Off B P ∧ (l : Zb) ∉ P ∧ (q : Zb) ∉ P :=
  ⟨fun x hx => h x (by simp [hx]), fun x hx => h x (by simp [hx]), h l (by simp) hl, h q (by simp) hq⟩

theorem symmMap {R : Type} [CommRing R] (ι : R ≃+* ℂ) (f : R[X]) :
    (f.map ι.toRingHom).map ι.symm.toRingHom = f := by
  have e : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id _ := by ext x; simp
  rw [Polynomial.map_map, e, Polynomial.map_id]

theorem mapSymm {R : Type} [CommRing R] (ι : R ≃+* ℂ) (f : ℂ[X]) :
    (f.map ι.symm.toRingHom).map ι.toRingHom = f := by
  have e : ι.toRingHom.comp ι.symm.toRingHom = RingHom.id _ := by ext x; simp
  rw [Polynomial.map_map, e, Polynomial.map_id]

theorem sysMain : DworkFamily.St.FontaineMazurCompatibleSystem := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := DworkFamily.fontaineMazur_regularWeights_holds n hn hn2
  obtain ⟨C', hC'⟩ := AutomorphyLifting.Q.big_of_irreducible n hn.pos
  refine ⟨max C C', ?_⟩
  intro F _ _ φ₀ r H B p _ ιp μ rp hrep hcomp hp hz hrp hyp
  obtain ⟨hn', φ, hφ, hc, hi, B₀, hm⟩ :=
    autOfHyp (ι := ιp) hn hn2 (fun F _ _ => hC p F) (fun K R => hC' p K R) hp hz hyp
  refine ⟨hn', φ, hφ, hc, hi, fun l _ ι => ⟨B₀ ∪ B ∪ {l, p}, fun P v hP ho hv => ?_⟩⟩
  obtain ⟨o0, oB, ol, op⟩ := offParts (Fact.out : l.Prime) (Fact.out : p.Prime) ho
  obtain ⟨a, hs, hf⟩ := hm P v hP o0 hv
  refine ⟨a, hs, fun s fs => ?_⟩
  have e1 := (hcomp l ι P hP oB ol).2 s fs
  have e2 := (hcomp p ιp P hP oB op).2 s fs
  have e3 := hf s fs
  rw [hrp s⁻¹ (inv_mem fs.1)] at e3
  rw [e3, mapSymm] at e2
  rw [← symmMap ι (r l ι s⁻¹).val.charpoly, e1, ← e2]

theorem cpowHalfInt (q : ℕ) (k : ℤ) : (q : ℂ) ^ ((k : ℂ) / 2) = (Real.sqrt (q : ℝ) : ℂ) ^ k := by
  have e : (k : ℂ) / 2 = (k : ℂ) * (1 / 2 : ℂ) := by ring
  rw [e, Complex.cpow_int_mul]
  congr 1
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg q)]
  push_cast
  rfl

theorem heckeHalf [NumberField F] {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) (k : ℤ) {P : Ideal Zb} (hP : P.IsMaximal)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v.asIdeal = P.under (𝓞 F)) :
    AutomorphyLifting.E.hp π k P hP = DworkFamily.St.twistedHeckePolynomial k v (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt F P hP).v)) := by
  unfold AutomorphyLifting.E.hp DworkFamily.St.twistedHeckePolynomial
  rw [DworkFamily.SatakeParameterLemmas.q_eq hv]
  simp only [cpowHalfInt]

theorem traceMult [NumberField F] {r : Rep n (Ol p)} (hrep : DworkFamily.St.IsRep F (AutomorphyLifting.LiftingStatements.gen r))
    {X : GL (Fin n) (Ql p)} {g : G} (hg : g ∈ Gal F)
    (hX : (AutomorphyLifting.LiftingStatements.gen r g).val = (DworkFamily.St.eps p g)⁻¹ ^ (n - 1) • (X.val * (AutomorphyLifting.LiftingStatements.gen r g)⁻¹.val.transpose * X⁻¹.val)) :
    eps p g ^ (n - 1) * (gen r g).val.trace = (gen r g⁻¹).val.trace := by
  have h1 : (X.val * (AutomorphyLifting.LiftingStatements.gen r g)⁻¹.val.transpose * X⁻¹.val).trace = ((AutomorphyLifting.LiftingStatements.gen r g)⁻¹).val.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul, Matrix.trace_transpose]
  have h2 : (gen r g⁻¹).val.trace = ((AutomorphyLifting.LiftingStatements.gen r g)⁻¹).val.trace := by
    rw [← DworkFamily.SatakeParameterLemmas.rho_inv hrep hg]; rfl
  have h3 : (gen r g).val.trace = (AutomorphyLifting.LiftingStatements.gen r g).val.trace := rfl
  rw [h2, h3, hX, Matrix.trace_smul, h1, smul_eq_mul, ← mul_assoc, ← mul_pow]
  change (eps p g * (eps p g)⁻¹) ^ (n - 1) * _ = _
  rw [mul_inv_cancel₀ (DworkFamily.SatakeParameterLemmas.eps_ne g), one_pow, one_mul]

theorem trMain : DworkFamily.St.FontaineMazurTotallyRealResIrred := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := DworkFamily.X.T.fontaineMazurTotallyRealCyclotomic_holds n hn hn2
  obtain ⟨C', hC'⟩ := AutomorphyLifting.Q.big_of_irreducible n hn.pos
  refine ⟨max C C', ?_⟩
  intro p _ F _ _ ι μ r hp hz hrep polarization_condition hunr hpcr hreg hirr
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep hrep hX
  obtain ⟨Z, hZ⟩ := polarization_condition
  obtain ⟨π, k, hu, -, ha⟩ := hC p F ι r μ (lt_of_le_of_lt (le_max_left _ _) hp)
    ⟨inferInstance, inferInstance⟩ hz hr (fun g hg => traceMult hrep hg (hZ g hg)) hunr hreg
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := hpcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    (hC' p F r (lt_of_le_of_lt (le_max_right _ _) hp) inferInstance hr (irrOfRes hirr))
  obtain ⟨⟨m, hm, φ, hφ⟩, e, fs, -⟩ := RamanujanSelberg.up F ⟨⟨n, π⟩, hn.pos, hu⟩
  obtain rfl : m = n := e
  have fs' : ∀ v : AutomorphicTensorProduct.Pl F, (π.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (π.loc v)) := fs
  obtain ⟨-, B, hB⟩ := ha
  refine ⟨φ, k, hφ, B, fun P v hP ho hv => ?_⟩
  obtain ⟨⟨_, s⟩, -, hf⟩ := hB P hP ho
  have e : (PolarisedDeformation.pt F P hP).v = v := HeightOneSpectrum.ext hv.symm
  have e3 := heckeHalf π k hP hv
  subst e
  refine ⟨_, fs' _ s, fun g hg => ?_⟩
  have g1 := (hf g hg).trans e3
  have g2 := congrArg (Polynomial.map ι.symm.toRingHom) g1
  rw [symmMap] at g2
  exact g2
end DworkFamily.FontaineMazurIrreducibleVariants

theorem DworkFamily.St.fontaineMazur_system_of_residually_irreducible : DworkFamily.St.FontaineMazurCompatibleSystem := DworkFamily.FontaineMazurIrreducibleVariants.sysMain
theorem DworkFamily.St.fontaineMazur_totallyReal_of_residually_irreducible : DworkFamily.St.FontaineMazurTotallyRealResIrred := DworkFamily.FontaineMazurIrreducibleVariants.trMain

end
end
section

namespace DworkFamily.FontaineMazurTheorems
theorem allStatements : St.FontaineMazurRegularWeights ∧ St.FontaineMazurConsecutiveWeights ∧ St.FontaineMazurOddRankAtLeastThree ∧ St.FontaineMazurOddRankSqDegree ∧ St.FontaineMazurOddPrimeRankResIrred ∧ St.FontaineMazurOddRankResIrred ∧ St.FontaineMazurConsecutiveResIrred ∧
    St.FontaineMazurCompatibleSystem ∧ St.FontaineMazurTotallyRealResIrred ∧ St.FontaineMazurOddSmallPrime ∧ St.FontaineMazurOddRankAdequate :=
  ⟨DworkFamily.St.fontaineMazur_regularWeights_statement_holds, DworkFamily.St.fontaineMazur_consecutiveWeights_statement_holds, DworkFamily.St.fontaineMazur_odd_rank, DworkFamily.St.fontaineMazur_odd_rank_sqDegree_explicit, DworkFamily.St.fontaineMazur_regular_of_residually_irreducible, DworkFamily.St.fontaineMazur_odd_rank_of_residually_irreducible,
    DworkFamily.St.fontaineMazur_consecutive_of_residually_irreducible, DworkFamily.St.fontaineMazur_system_of_residually_irreducible, DworkFamily.St.fontaineMazur_totallyReal_of_residually_irreducible, DworkFamily.St.fontaineMazurOddNonDvd_explicit, DworkFamily.St.fontaineMazurOddSmallPrime_explicit⟩
theorem allRanks (disc : DworkFamily.DiscHyp) : St.FontaineMazurRankGeThreeResIrred ∧ St.FontaineMazurAllRankSqDegree := ⟨DworkFamily.St.fontaineMazur_all_rank_explicit_of_disc disc, DworkFamily.St.fontaineMazur_all_rank_sqDegree_explicit_of_disc disc⟩
end DworkFamily.FontaineMazurTheorems

end
