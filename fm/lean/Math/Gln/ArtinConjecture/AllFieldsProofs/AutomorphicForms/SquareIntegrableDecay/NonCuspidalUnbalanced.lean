import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.DecayStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.GelfandEigenvalues
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator ComplexConjugate
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsLemmas.NonCuspidalUnbalanced₂
open scoped ArtinGalois.ArchimedeanStandardDatum
open ArtinGalois.ArchimedeanStandardDatum (GiN ιN SymmetricSpaceGL₂ GeneralLinearDatum₂ fN δN loI)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel Form IsEquivariantForm Frm SqI formSmoothing heckeActionForm IsOrthogonalToCuspForms)
open AutomorphicCohomology.SphericalSatakeTwist AutomorphicCohomology.RegularAlgebraicTwist
open ArtinGaloisProofs.ReproducedFormModerateGrowth
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ}

theorem zDataB (hB : ArtinAllFieldsProofs.P3_11.EigToDatB) (hBal : ArtinAllFieldsProofs.P3_11.BalancedIsobaricSumExponent) (hD : TwistedTraceFormula.S.DataComp') (l : ArtinGalois.RCt.WeightWithModels E (n + 1))
    (J : ∀ v : Pl E, Subgroup (GLv (Fin (n + 1)) v)) (S : Finset (Pl E)) (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) (c : Pl E → ℕ → ℂ) (dg : ℕ)
    (hJ : TwistedTraceFormula.S.Lvl J) (hS : ∀ v ∉ S, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) (hH : TwistedTraceFormula.S.Hyp J F) (hU : TwistedTraceFormula.S.HUm F) (hK : TwistedTraceFormula.S.KTd dg F)
    (hA : ∀ τ, TwistedTraceFormula.S.HasGelfandEigenvalues F τ (Finset.univ.val.map fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + l.ex / 2))
    (hC : ∀ v ∉ S, ∀ k ∈ Finset.Icc 1 (n + 1), ∀ a : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), TwistedTraceFormula.S.hR v k (fun x => F (a.1, x)) a.2 = c v k * F a)
    (hDec : ArtinAllFieldsProofs.P3_11.HasUniformSplitDecay F) (w : ℝ) :
    ¬ArtinAllFieldsProofs.P3_11.IsBalancedOfWeight w (n + 1) (fun v k => c v k * (SymplecticTransfer.qv v : ℂ) ^ ((k : ℂ) * l.ex / 2)) := by
  intro hw
  obtain ⟨e, he, hPC⟩ := TwistedTraceFormula.S.levelE E n J hJ
  let lam : (E →+* ℂ) → Multiset ℂ := fun τ =>
    Finset.univ.val.map fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + l.ex / 2
  have fin := finite_setOf_bind_inf_eq hD (n + 1) e dg lam he
  let C : Set (AutomorphicTensorProduct.Isob E) := {B | AutomorphicTensorProduct.rank B = n + 1 ∧ (∀ π ∈ B, TwistedTraceFormula.S.HasLevelAndKTypeDegree e dg π.f) ∧
    (∀ τ, (B.bind fun π => π.f.inf τ) = lam τ) ∧ ¬∃ x : ℝ, ∀ π ∈ B, (π.f.twAbs x).Unitary}
  have hfC : C.Finite := fin.subset fun B h => ⟨h.1, h.2.1, h.2.2.1⟩
  let G : Pl E → AutomorphicTensorProduct.Isob E → Prop := fun v B => AutomorphicTensorProduct.SphI B v ∧
    ∀ k ∈ Finset.Icc 1 (n + 1), c v k = UnitaryTraceFormula.ev v (n + 1) k (AutomorphicTensorProduct.satI B v)
  obtain ⟨B, ⟨b2, b3, b4, b5⟩, hG⟩ := AutomorphicCohomology.FiniteMultisetPigeonhole.pick (A := {v | v ∉ S}) G hfC fun V hV => by
    obtain ⟨B, c1, c2, c3, c4, c5, c6, c7⟩ := hB E (n + 1) J V F lam c dg (by omega) hJ (fun v hv => hS v (hV v hv)) hH hU hK hA
      (fun v hv k hk a => hC v (hV v hv) k hk a) hDec
    exact ⟨B, ⟨c2, c6 e hPC, c3, c7⟩, c4⟩
  obtain ⟨x, hx⟩ := hBal E (n + 1) (tz (-((l.ex : ℂ) / 2)) B) S _ w ((isobaric_rank_twist _ _).trans b2)
    (regularAlgebraic_twAbs_of_mem_tz l.a l.anti _ b4) (fun v hv => by
      obtain ⟨s1, s2⟩ := hG v hv
      refine ⟨isobaric_spherical_twist _ s1, fun k hk => ?_⟩
      show c v k * (SymplecticTransfer.qv v : ℂ) ^ ((k : ℂ) * l.ex / 2) = _
      rw [isobaric_satake_twist _ s1, s2 k hk]
      unfold UnitaryTraceFormula.ev
      rw [AutomorphicCohomology.FiniteMultisetPigeonhole.esymm_mul, neg_neg, ← Complex.cpow_nat_mul, mul_div_assoc]
      ring) hw
  refine b5 ⟨x - l.ex / 2, fun π hπ => ?_⟩
  have h : ((π.f.twAbs (-((l.ex : ℂ) / 2))).twAbs (x : ℂ)).Unitary := hx _ (Multiset.mem_map_of_mem _ hπ)
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add] at h
  convert h using 2
  push_cast
  ring

end ArtinAllFieldsLemmas.NonCuspidalUnbalanced₂

open scoped ArtinGalois.ArchimedeanStandardDatum in
open AutomorphicCohomology.SphericalSatakeTwist ArtinGaloisProofs.ReproducedFormModerateGrowth ArtinAllFieldsLemmas.NonCuspidalUnbalanced₂ in
theorem ArtinAllFieldsProofs.P3_11.psiBOf_holds : ArtinAllFieldsProofs.P3_11.PsiBOf := by
  unfold ArtinAllFieldsProofs.P3_11.PsiBOf
  intro hZ hB hBal hT hD hW hEP hC hS E _ _ n _ _ l u L S ψ c hL hF h1 h2 hq hp hΦ hne hk
  have ho : OpenLev (AutomorphicCohomology.pulledBackGeneralLinearLevel (E := E) (n := n) L) := zLev u hL
  obtain ⟨Φ, eΦ, sΦ⟩ := id hΦ
  have hne' : ∃ p a, FormEntryFunction₂ u ψ p a ≠ 0 := by
    by_contra q
    simp only [not_exists, not_not] at q
    refine hne (funext fun x => funext fun p => ?_)
    have := q p ((ArtinGalois.ArchimedeanStandardDatum.eH E n).symm x)
    simpa [FormEntryFunction₂] using this
  obtain ⟨p, a0, ha0⟩ := hne'
  obtain ⟨hm, hs⟩ := zGrowM u ho hF hq eΦ sΦ p
  obtain ⟨dg, hdg⟩ := zKt u
  obtain ⟨hkt, hfu⟩ := hdg _ ψ hF.1 p
  have hA := hW hEP hC hS E n l u (AutomorphicCohomology.pulledBackGeneralLinearLevel L) ψ ho hF h1 h2 hq hΦ p
  have hDec : ArtinAllFieldsProofs.P3_11.HasUniformSplitDecay (FormEntryFunction₂ u ψ p) := hZ hEP hC hS E n l u L S ψ Φ hL hF hq eΦ sΦ p
  obtain ⟨J1, l1, e1, m1⟩ := hL.prod
  obtain ⟨J2, l2, m2, c2⟩ := hL.ker
  have lv := lvlMin l1 l2 m1 m2
  have hJS : ∀ v ∉ S, J1 v ⊓ J2 v = SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1)) := fun v hv => by simp only [m1 v hv, m2 v hv, inf_idem]
  refine zDataB hB hBal hD l (fun v => J1 v ⊓ J2 v) S (FormEntryFunction₂ u ψ p) c dg lv hJS ?_ hs hkt hA (fun v hv k hk' a =>
    zHk u L S ψ v k (c v k) (hk v hv k hk') p a) hDec
  refine hyp u hL (fun h hh => ?_) hF (fzCont u ho hF p) ⟨a0, ha0⟩ hm hs hfu hA hp
  have hm1 : AutomorphicCohomology.eN E n ((e0 E (n + 1)).symm h) ∈ prodGL J1 := mem_prod'.2 (fun w => by
    simp only [ContinuousMulEquiv.apply_symm_apply]
    exact (hh w).1)
  have hm2 : AutomorphicCohomology.eN E n ((e0 E (n + 1)).symm h) ∈ prodGL J2 := mem_prod'.2 (fun w => by
    simp only [ContinuousMulEquiv.apply_symm_apply]
    exact (hh w).2)
  have hmK : AutomorphicCohomology.eN E n ((e0 E (n + 1)).symm h) ∈ L.K := e1 ▸ hm1
  exact ⟨hmK, c2 ⟨_, hmK⟩ hm2⟩
