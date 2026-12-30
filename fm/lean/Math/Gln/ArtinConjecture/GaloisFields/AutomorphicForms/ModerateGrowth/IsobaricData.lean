import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WignerLemma
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.EmptyWord
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.MultisetLemmas
set_option autoImplicit false
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.ReproducedFormModerateGrowth
open UnitaryBaseChange LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N
open UnitaryTraceFormula hiding eH
open TwistedTraceFormula.S (gelfandInvariantTrace eH)
open TwistedTraceFormula.S.CentralScalarGelfand (scZ)
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ}
theorem noRealT : IsEmpty (AutomorphicRepresentationsGL.RP E) :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
section z
open TwistedTraceFormula.S
theorem cZ (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ)
    (hs : ∀ (w : AutomorphicRepresentationsGL.CP E) (a : AutomorphicRepresentationsGL.GA E (Fin (n + 1))), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (n + 1)) ℂ => F (a * AutomorphicRepresentationsGL.jC w g))
    (hc : ∀ i (h : Bool), ∃ c : ℂ, gelfandInvariantTrace (eH (if h then -Complex.I else Complex.I) (AutomorphicRepresentationsGL.jC i)) 1 F = c • F)
    (w : AutomorphicRepresentationsGL.CP E) : ∃ c : ℂ, ∀ g, AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC w) 1 F g = c * F g := by
  obtain ⟨c1, h1⟩ := hc w true
  obtain ⟨c2, h2⟩ := hc w false
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
  have z : ∀ s : ℂ, ∀ a c, eH s (AutomorphicRepresentationsGL.jC w) a c (0 : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) = 0 := fun s a c => by
    simp [eH, C.lieD_zero_fun]
  rw [C.gelfandTrace_one (eH _ (AutomorphicRepresentationsGL.jC w)) (z _)] at h1 h2
  refine ⟨c1 + c2, fun g => ?_⟩
  have k1 := congrFun h1 g
  have k2 := congrFun h2 g
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eH, Pi.add_apply, C.lieD_eq_lD_at_one (AutomorphicRepresentationsGL.jC w), ← Finset.mul_sum,
    Finset.sum_add_distrib] at k1 k2
  rw [← C.lD_finset_sum (hs w g), ← C.lD_finset_sum (hs w g), ← Finset.smul_sum, C.sum_single] at k1 k2
  rw [C.lieD_eq_lD_at_one]
  linear_combination k1 + k2
theorem exists_splitCentre_exponent (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ)
    (hs : ∀ (w : AutomorphicRepresentationsGL.CP E) (a : AutomorphicRepresentationsGL.GA E (Fin (n + 1))), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (n + 1)) ℂ => F (a * AutomorphicRepresentationsGL.jC w g))
    (hc : ∀ i (h : Bool), ∃ c : ℂ, gelfandInvariantTrace (eH (if h then -Complex.I else Complex.I) (AutomorphicRepresentationsGL.jC i)) 1 F = c • F) :
    ∃ κ : ℂ, ∀ (t : ℝ) g, F (g * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t)) = Complex.exp (κ * t) * F g :=
  scZ noRealT F hs (cZ F hs hc)
end z
section zd
open AutomorphicCohomology AutomorphicCohomology.RegularAlgebraicTwist AutomorphicCohomology.SphericalSatakeTwist
theorem zData (hT : TwistedTraceFormula.S.EigToDat') (hD : TwistedTraceFormula.S.DataComp') (l : ArtinGalois.RCt.WeightWithModels E (n + 1))
    (J : ∀ v : Pl E, Subgroup (GLv (Fin (n + 1)) v)) (S : Finset (Pl E)) (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) (c : Pl E → ℕ → ℂ) (dg : ℕ)
    (hJ : TwistedTraceFormula.S.Lvl J) (hS : ∀ v ∉ S, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) (hH : TwistedTraceFormula.S.Hyp J F) (hU : TwistedTraceFormula.S.HUm F) (hK : TwistedTraceFormula.S.KTd dg F)
    (hA : ∀ τ, TwistedTraceFormula.S.HasGelfandEigenvalues F τ (Finset.univ.val.map fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + l.ex / 2))
    (hC : ∀ v ∉ S, ∀ k ∈ Finset.Icc 1 (n + 1), ∀ a : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), TwistedTraceFormula.S.hR v k (fun x => F (a.1, x)) a.2 = c v k * F a) :
    ArtinGalois.RCt.IsIsobaricSystem (n + 1) 2 S fun v k => c v k * (SymplecticTransfer.qv v : ℂ) ^ ((k : ℂ) * l.ex / 2) := by
  obtain ⟨e, he, hPC⟩ := TwistedTraceFormula.S.levelE E n J hJ
  let lam : (E →+* ℂ) → Multiset ℂ := fun τ =>
    Finset.univ.val.map fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + l.ex / 2
  have fin := finite_setOf_bind_inf_eq hD (n + 1) e dg lam he
  let C : Set (AutomorphicTensorProduct.Isob E) := {B | 2 ≤ Multiset.card B ∧ AutomorphicTensorProduct.rank B = n + 1 ∧ (∀ π ∈ B, TwistedTraceFormula.S.HasLevelAndKTypeDegree e dg π.f) ∧
    ∀ τ, (B.bind fun π => π.f.inf τ) = lam τ}
  have hfC : C.Finite := fin.subset fun B hB => hB.2
  let G : Pl E → AutomorphicTensorProduct.Isob E → Prop := fun v B => AutomorphicTensorProduct.SphI B v ∧
    ∀ k ∈ Finset.Icc 1 (n + 1), c v k = UnitaryTraceFormula.ev v (n + 1) k (AutomorphicTensorProduct.satI B v)
  obtain ⟨B, ⟨b1, b2, b3, b4⟩, hB⟩ := FiniteMultisetPigeonhole.pick (A := {v | v ∉ S}) G hfC fun V hV => by
    obtain ⟨B, c1, c2, c3, c4, c5, c6⟩ := hT E (n + 1) J V F lam c dg (by omega) hJ (fun v hv => hS v (hV v hv)) hH hU hK hA
      fun v hv k hk a => hC v (hV v hv) k hk a
    exact ⟨B, ⟨c1, c2, c6 e hPC, c3⟩, c4⟩
  refine ⟨tz (-((l.ex : ℂ) / 2)) B, ?_, ?_, regularAlgebraic_twAbs_of_mem_tz l.a l.anti _ b4, fun v hv => ?_⟩
  · rwa [isobaric_card_twist]
  · rwa [isobaric_rank_twist]
  · obtain ⟨s1, s2⟩ := hB v hv
    refine ⟨isobaric_spherical_twist _ s1, fun k hk => ?_⟩
    show c v k * (SymplecticTransfer.qv v : ℂ) ^ ((k : ℂ) * l.ex / 2) = _
    rw [isobaric_satake_twist _ s1, s2 k hk]
    unfold UnitaryTraceFormula.ev
    rw [FiniteMultisetPigeonhole.esymm_mul, neg_neg, ← Complex.cpow_nat_mul, mul_div_assoc]
    ring
end zd
end ArtinGaloisProofs.ReproducedFormModerateGrowth
