import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part09
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped NumberField Classical
open NumberField IsDedekindDomain Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity.ShimuraVarietyDatum
include hGA1 in
open UnitaryTraceFormula UnitaryBaseChange AutomorphicRepresentationsGL WeilDeligneTheory UnitarySimilitudeShimura UnitarySimilitudeShimura.HeckePolynomialTransfer in
theorem _root_.FurtherClosedImplications.Crystallinity₂.ShimuraVarietyDatum.exists_galoisRep_crystalline_split (h : GaloisRepAtSplitPlaces) : AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : Cusp k (Fin N)) (s : Pl k), UnitarySimilitudeShimura.Base k E₀ →
    UnitaryLift.Unr k → Odd N → 1 < N → Coh 0 P → SphIn P → cP s ≠ s → AutomorphicRepresentationsGL.SC (P.loc s) →
    ∃ r : Rep N (Ol p), AtS ι E₀ (ovP k p ∪ {w | ¬ (P.loc w).Sph}) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r ∧
      ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → UnitarySimilitudeShimura.SplitE E₀ w → (P.loc w).Sph → UnitarySimilitudeShimura.CrisBox (N - 1) k v.P r := by
  intro k _ _ p _ ι E₀ N P s hB hU hO h1 hCoh hSph hs hSC
  obtain ⟨un, cs, w0⟩ := hCoh
  have I : AutomorphicTensorProduct.In := (ClosedImplications.AutomorphicImplications.Top.inn hGA1)
  have hN : 0 < N := by omega
  obtain ⟨C⟩ := AutomorphyLiftingStatement.adConjExists k
  let S : Finset (Pl k) := {s, conjPlace k s}
  have hS : ∀ w ∈ S, AutomorphicRepresentationsGL.SC (P.loc w) ∧ conjPlace k w ≠ w ∧ conjPlace k w ∈ S := fun w hw => by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨hSC, hs, by simp [S]⟩
    · obtain rfl := Finset.mem_singleton.1 hw
      refine ⟨by rw [cPl_eq]; exact supercuspidal_conjugatePlace I cs hN hSC, ?_, by simp [S, cPl_cPl]⟩
      rw [cPl_cPl]; exact hs.symm
  obtain ⟨B, _, _, _, _, _, hD, ⟨A⟩⟩ := TameTaylorWilesSystems.exB k N C S hU hO h1 ⟨s, by simp [S]⟩ fun w hw => (hS w hw).2
  have soft := AutomorphicTensorProduct.ubsoft k B N C S A hU hO h1 hD
  obtain ⟨F, hF⟩ := soft.2.1
  have H : DefiniteUnitaryGroup.FrameFacts F := F.facts
  have scS : ∀ w ∈ S, AutomorphicRepresentationsGL.SC (P.loc w) := fun w hw => (hS w hw).1
  have nS : ∀ w, (P.loc w).Sph → w ∉ S := fun w hsw hw =>
    SupercuspidalBaseChange.not_sph I.glob h1 (SupercuspidalBaseChange.cuspidal_class_of_supercuspidal (scS w hw)) hsw
  obtain ⟨π', c1, c2, c3, c4⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.UB_unitaryBaseChangeDescent k B N C S A hU hO h1 hD (weightZero₃ A) P un cs w0 scS hSph
  have const := const_T H c1
  have mo := AutomorphicTensorProduct.TensorProductFromCohomology.unitary_multiplicity_one_holds k B N C S A hU hO h1 hD _ const (fun w hw => ⟨_, localJacquetLanglandsComponent_map_Tm (c3 w hw)⟩)
    (fun w hw => ⟨_, hF w hw, fixed_map_linearEquiv (c4 w hw _ (hF w hw))⟩)
  obtain ⟨r, r1, r2, r3, r4⟩ := h k E₀ B N C S _ p ι hB hU hO h1 hD const mo.1 mo.2
  refine ⟨r, ⟨r1, r2, fun w v hw hsp' => ?_⟩, fun w v hw hsp' hsph => ?_⟩
  · have hsph : (P.loc w).Sph := by
      by_contra h
      exact hw (Or.inr h)
    have hwp : (p : 𝓞 k) ∉ w.asIdeal := fun h => hw (Or.inl h)
    obtain ⟨ψ, σ, α, c, hα, e⟩ := point I hO h1 c2 hD (nS _ hsph) (split_of hsp') hsph
    have := (r4 w v ψ _ hsp' (hpoly_of_comp H (split_of hsp') ψ (comp_T c) hα)).1
      fun h => hwp ((UnitarySimilitudeShimura.Cg.nat_over v p).2 h)
    rw [← e] at this
    have hq : (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) = (SymplecticTransfer.qv w : ℂ) ^ ((N - 1) / 2) := by
      obtain ⟨m, hm⟩ := hO
      have e1 : (N - 1) / 2 = m := by omega
      have e2 : ((N : ℂ) - 1) / 2 = (m : ℂ) := by rw [hm]; push_cast; ring
      rw [e1, e2, Complex.cpow_natCast]
    have e' : NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)) =
        ((AutomorphicTensorProduct.sat (P.loc w)).map fun a => X - Polynomial.C ((SymplecticTransfer.qv w : ℂ) ^ ((N - 1) / 2) * a)).prod := by
      simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, hq]
    change HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)))
    rw [e']
    exact this
  · obtain ⟨ψ, σ, α, c, hα, e⟩ := point I hO h1 c2 hD (nS _ hsph) (split_of hsp') hsph
    exact (r4 w v ψ _ hsp' (hpoly_of_comp H (split_of hsp') ψ (comp_T c) hα)).2 ((UnitarySimilitudeShimura.Cg.nat_over v p).1 hw)
end Crystallinity.ShimuraVarietyDatum
namespace Crystallinity
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.crystallineOfSupercuspidalPlace_of_splitPlaces (h : GaloisRepAtSplitPlaces) : CrystallineOfSupercuspidalPlace := fun k _ _ p _ ι E₀ n P s hB hU hE h0 hC hS hs hSC =>
  (FurtherClosedImplications.Crystallinity₂.ShimuraVarietyDatum.exists_galoisRep_crystalline_split hGA1) h k p ι E₀ (n + 1) P s hB hU hE.add_one (by omega) hC hS hs hSC
end Crystallinity
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.locc' : ConjugatePlaceComponent := (FurtherClosedImplications.GaloisRepImplications.conjugatePlaceComponent_of_fontaineLaffaille hGA1) unitOrbitalIntegralBasics_holds
namespace SpectralExpansionConsequences
variable (s : TwistedSpectralExpansion)
include s
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.in1 : SpectralInputs := (FurtherClosedImplications.GaloisRepImplications.AscentDescent.in1 hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.key : Key := (FurtherClosedImplications.GaloisRepImplications.AscentDescent.key hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.up : Up := (FurtherClosedImplications.GaloisRepImplications.AscentDescent.up hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.down : Down := (FurtherClosedImplications.GaloisRepImplications.AscentDescent.down hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galC : GaloisRepresentationsOfCuspForms := ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.galois_dual_and_conj hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s).2
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galW : WeakGaloisRepresentationsOfCuspForms := (FurtherClosedImplications.GaloisRepImplications.AscentDescent.galW hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galoisTotallyRealSelfDual_holds₂ : GaloisTotallyRealSelfDual := (FurtherClosedImplications.GaloisRepImplications.AscentDescent.galoisTotallyRealSelfDual_holds hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.upIrr : UpIrr := (FurtherClosedImplications.GaloisRepImplications.AscentDescent.upIrr hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galoisPrincipalSeriesSplit_holds₂ : GaloisPrincipalSeriesSplit := (FurtherClosedImplications.GaloisRepImplications.AscentDescent.galoisPrincipalSeriesSplit_holds hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galDall : GaloisDefiniteAllForms := (FurtherClosedImplications.GaloisRepImplications.AscentDescent.galDall hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galWeak : GalWeak := galWeak_of ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galW hGA1) s)
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galWeakB : ConjSelfDualGaloisRep.GalWeak := galWeakB_of ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galW hGA1) s)
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galWeakTR : GaloisRepSelfDualTotallyReal := galWeakTR_of ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galoisTotallyRealSelfDual_holds₂ hGA1) s)
end SpectralExpansionConsequences
end UnitaryTraceFormula
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace Crystallinity
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.Crystallinity₂.crystalline_of_supercuspidal_place : CrystallineOfSupercuspidalPlace := (FurtherClosedImplications.Crystallinity₂.crystallineOfSupercuspidalPlace_of_splitPlaces hGA1) hCRe
end Crystallinity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
namespace ResidualFieldFrobenius
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct UnitaryTraceFormula.RamifiedTwistIsobaric
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.WeightZeroBaseChange.quadratic_base_change_weight_zero (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] (s σ η)
    (C : CycExt k k' 2 s σ η) (N : ℕ) (P : Cusp k (Fin N)) (hN : 0 < N) (rc : P.IsRegularAlgebraicConjSelfDual)
    (hv : ∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) :
    ∃ P' : Cusp k' (Fin N), P'.IsRegularAlgebraicConjSelfDual ∧ (P.Wt 0 → P'.Wt 0) ∧ ∀ w, (P.loc (AutomorphicTensorProduct.und C.le w)).Sph →
      (P'.loc w).Sph ∧ AutomorphicTensorProduct.sat (P'.loc w) = (AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und C.le w))).map (· ^ AutomorphicTensorProduct.fd C.le w) := by
  obtain ⟨v, hs, x, hx, hne⟩ := hv
  have I : AutomorphicTensorProduct.In := (ClosedImplications.AutomorphicImplications.Top.inn hGA1)
  have O : TotallyRealFunctoriality.Open := (ClosedImplications.AutomorphicImplications.T.op hGA1)
  have un : P.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} uA
  have hip := (((I.p1 k k' 2 s σ η C Nat.prime_two {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  rw [multiplicityPairing_orb (tw_ne I.glob hN hs (localCharacter_ne_unramified hx hne)) η (Multiset.map_singleton _ _)] at hip
  obtain ⟨a, rfl⟩ := exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : a.rk = N := (rank_sing a).symm.trans
    ((((I.wops k k' C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one P hN))
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} := W
  obtain ⟨a, ha⟩ := rc.1
  refine ⟨τ, ⟨⟨_, UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I Nat.prime_two hN un un' W' ha⟩, UnitarySimilitudeShimura.SupercuspidalBaseChange.conjugateSelfDual_of_weakBaseChange C I hN un' W' rc.2⟩,
    fun h0 => UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I Nat.prime_two hN un un' W' h0, fun w sw => ?_⟩
  have X := ((O.op4.op3.X2' k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} uA
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un')).1 W')
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have B := CMBaseChange.baseChange_spherical_satake_pow hy uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
    (TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) (fun π m => by
      rw [Multiset.mem_singleton.1 m]; exact sw)
  refine ⟨B.1 _ (Multiset.mem_singleton_self _), ?_⟩
  simpa [AutomorphicTensorProduct.satI] using B.2
include hGA1 in
open UnitaryTraceFormula in
theorem _root_.FurtherClosedImplications.Crystallinity₂.WeightZeroBaseChange.base_change_step_weight_zero {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] {R T : Finset ℕ}
    {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} (q : IsQuadraticStep k R T X e k' m δ η) {N : ℕ} (hN : 0 < N)
    {Pi : Cusp k (Fin N)} (hRA : Pi.IsRegularAlgebraicConjSelfDual) (hT : ∀ l ∈ T, l.Prime)
    (hcov : ∀ w : AdelicSymplecticBasics.Pl k, ¬ (Pi.loc w).Sph → ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin N)), Pi'.IsRegularAlgebraicConjSelfDual ∧ (Pi.Wt 0 → Pi'.Wt 0) ∧ ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph →
      (Pi'.loc w).Sph ∧ AutomorphicTensorProduct.sat (Pi'.loc w) = (AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und h w))).map (· ^ AutomorphicTensorProduct.fd h w) := by
  obtain ⟨s, σ, C⟩ := q.cyc
  obtain ⟨v, hmv, x, hx, hne⟩ := q.ram
  have hv : (Pi.loc v).Sph := by
    by_contra hv
    obtain ⟨l, hl, hlv⟩ := hcov v hv
    have hlm : l ≠ m := fun h => q.pr.2 (h ▸ hl)
    have cop : Nat.Coprime l m := (Nat.coprime_primes (hT l hl) q.pr.1).2 hlm
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 cop
    have h1 : (1 : 𝓞 k) ∈ v.asIdeal := by
      have h2 : (a : 𝓞 k) * (l : 𝓞 k) + (b : 𝓞 k) * (m : 𝓞 k) = 1 := by
        exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) hab
      rw [← h2]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hlv) (v.asIdeal.mul_mem_left _ hmv)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨P', h1, h0, h2⟩ := (FurtherClosedImplications.Crystallinity₂.WeightZeroBaseChange.quadratic_base_change_weight_zero hGA1) k k' s σ η C N Pi hN hRA ⟨v, hv, x, hx, hne⟩
  exact ⟨C.le, P', h1, h0, h2⟩
end ResidualFieldFrobenius
end Crystallinity
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
namespace ResidualFieldFrobenius
variable {p : ℕ} [Fact p.Prime]
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb}
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.WeightZeroBaseChange.st_step (hL : PlaceSplittingProperties) (hT : ∀ l ∈ T, l.Prime) {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k]
    [IsCMField k'] {R : Finset ℕ} {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} {Pi : Cusp k (Fin (n + 1))}
    (S : TowerStageData₂ ι n r T Q Pi) (q : IsQuadraticStep k R T X e k' m δ η) (kX : k ≤ X) (hX : ∀ g ∈ Gal X, red r g = 1) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin (n + 1))), TowerStageData₂ ι n r T Q Pi' ∧
      ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph → (Pi'.loc w).Sph := by
  obtain ⟨h, Pi', h1, h0, hbc⟩ := (FurtherClosedImplications.Crystallinity₂.WeightZeroBaseChange.base_change_step_weight_zero hGA1) q (Nat.succ_pos n) S.rc hT (S.cov hL)
  refine ⟨h, Pi', ⟨h1, h0 S.wt, rep_mono S.rep h, irr_up S.rep h kX S.irr q.dis hX, ?_, ?_⟩, fun w hw => (hbc w hw).1⟩
  · intro w v ho
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
    obtain ⟨s1, f1⟩ := S.fr _ u (hu ▸ ho)
    obtain ⟨s2, e2⟩ := hbc w s1
    refine ⟨s2, ?_⟩
    rw [e2]
    exact frob_up h S.rep.1 v u hu (hu ▸ f1)
  · intro w v hv
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
    exact (hbc w (S.sq _ u (hu.trans hv))).1
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.WeightZeroBaseChange.exists_real_quadratic_extension_splitAt (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hT : ∀ l ∈ T, l.Prime) {k E₀ : Fld} [NumberField k] [IsCMField k]
    {Pi : Cusp k (Fin (n + 1))} (S : TowerStageData₂ ι n r T Q Pi) (hG : Gd k E₀ n p) (hS : SphIn Pi) (hQ : Q.IsMaximal)
    (hp : (p : Zb) ∈ Q) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin (n + 1))) (h : k ≤ k'),
      TowerStageData₂ ι n r T Q Pi' ∧ Gd k' E₀ n p ∧ SphIn Pi' ∧ Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧
      (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) ∧ SplitAt Q k k' ∧ ∃ σ ∈ Gal k, σ ∉ Gal k' := by
  obtain ⟨X, fX, gX, hX⟩ := exY S.rep
  obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQF k).1 {p} T X fX gX hG.unr
  obtain ⟨hle, Pi', S', sp⟩ := (FurtherClosedImplications.Crystallinity₂.WeightZeroBaseChange.st_step hGA1) hL hT S q gX.1 hX
  have hsa : SplitAt Q k k' := q.at' _ (q.spl p (by simp) Fact.out Q hQ hp)
  refine ⟨k', i1, i2, Pi', hle, S', ⟨hG.iq, hG.le.trans hle, hG.two, hU, hG.spl⟩, ?_, q.deg,
    ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by
      have := q.sq
      simpa using this⟩, hsa, ?_⟩
  · exact fun w hw => sp w (hS _ ((hL.2.2.2 k k' hle w (Classical.choice ((hL.2.2.1 k').2.2.1 w))).2.2.1 hw))
  · by_contra hc
    push Not at hc
    have e := q.idx
    rw [Subgroup.relIndex_eq_one.2 hc] at e
    omega
end
end ResidualFieldFrobenius
end Crystallinity
end
end
