import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LefschetzTrace.FixedPlaceBijection
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LefschetzTrace.LogarithmicDerivative
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Constants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

theorem S_ne_of_curve_ok {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K} {a : ℕ}
    (hOK : X.IsAdmissibleCurve p a) {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
    {S : Set (HPlace (kF (K := K) p) L)} {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}
    (h : GeometricFunctionFieldClauses p l X L S rs) : S.Nonempty := by
  have h3 := hOK.2.2.2.2
  obtain ⟨v0, hv0, hv0t⟩ : ∃ v0, v0 ∈ X.S ∧ v0 ≠ ⊤ := by
    by_contra hc
    push_neg at hc
    have : {v | v ∈ X.S ∧ v ≠ ⊤} = ∅ := Set.eq_empty_of_forall_notMem fun v hv => hv.2 (hc v hv.1)
    rw [this, Set.encard_empty] at h3
    exact absurd h3 (by norm_num)
  obtain ⟨w, hw⟩ := ValuationSubringExistsOver.exists_over (Y := HE.Cl K) v0
  have hv : w.comap (algebraMap X.F (HE.Cl K)) ≠ ⊤ := by rw [hw]; exact hv0t
  refine ⟨placeUnderClosure h w hv, (h.2.2.2.2.2.1 w _ rfl).2 fun hG => hG.2 (by rw [hw]; exact hv0)⟩

theorem natCast_prime_ne_zero_constField {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] (hpl : p ≠ l) :
    (l : kF (K := K) p) ≠ 0 := by
  intro e
  have : ((l : kF (K := K) p) : HE.Cl K) = 0 := by rw [e]; rfl
  push_cast at this
  rw [CharP.cast_eq_zero_iff (HE.Cl K) p] at this
  exact hpl ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 this)

theorem lefschetz_trace_of_cocycleTraceComparison {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] (hpl : p ≠ l)
    {ka : Type} [Field ka] [Finite ka] [Algebra ka K] (hfun : IsFunField ka K) (hCmp : CocycleTraceComparison)
    {X : Cv K} {a : ℕ} (hOK : X.IsAdmissibleCurve p a)
    {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
    {S : Set (HPlace (kF (K := K) p) L)} {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}
    (hC : GeometricFunctionFieldClauses p l X L S rs) (hT : TowerTopologyClause p l X L S rs)
    {m : Type} [Fintype m] [DecidableEq m] {W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)} (hW : Rp p l X W)
    [FiniteDimensional (EllAdicAlgClosure l) (GeometricCocycles p l X W)]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    {j : O →+* EllAdicAlgClosure l} {P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)} (hj : Function.Injective j)
    (hnorm : ∀ (o : O) (c : ℕ), o ∈ Ideal.span {(l : O) ^ c} ↔ ‖j o‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c)
    (hint : ∀ g i k, ∃ o : O, (P⁻¹ * W g * P).val i k = j o)
    (hc : ∀ c : ℕ, ∃ U : Subgroup X.G, IsOpen (U : Set X.G) ∧ ∀ u ∈ U, ∀ i k, ∃ o ∈ Ideal.span {(l : O) ^ c},
      ((P⁻¹ * W u * P).val - 1) i k = j o)
    (g0 : X.G) (T : GeometricCocycles p l X W →ₗ[EllAdicAlgClosure l] GeometricCocycles p l X W) (hg0 : ∀ c ∈ HE.kSet (K := K) p, g0.1 c = c ^ p ^ a)
    (hTc : IsCocycleConjugation p l X W g0 T) {dg : X.I → ℕ} {gF : X.I → X.G} (hFz : AreDegreesAndFrobeniusElements p X a dg gF) (n : ℕ) (hn : 1 ≤ n) :
    ∑ᶠ v ∈ {v : X.I | dg v ∣ n}, (dg v : EllAdicAlgClosure l) * (W (gF v) ^ (n / dg v)).val.trace =
      ((p : EllAdicAlgClosure l) ^ a) ^ n * (LinearMap.trace (EllAdicAlgClosure l) _ ((Matrix.toLin' (W g0).val) ^ n) -
        LinearMap.trace (EllAdicAlgClosure l) _ (T ^ n)) := by
  have ha : 1 ≤ a := hOK.2.2.1
  have hdeg : ∀ c ∈ HE.kSet (K := K) p, (g0 ^ n).1 c = c ^ p ^ (a * n) := group_pow_apply_constant g0 hg0 n
  have hfrob := hC.2.2.2.2.2.2.2.2.2.1 (g0 ^ n) (a * n) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))) hdeg
  have hXo : IsOpen (X.G : Set (HE.GK K)) := by haveI := hOK.1; exact X.F.fixingSubgroup_isOpen
  have hac : IsAlgClosed (kF (K := K) p) := CcHypTwoB.isAlgClosed_closureConstants (K := K) p
  have hci : PadicSections.V.IsAlgebraicOverFiniteField (kF (K := K) p) := FrobeniusFixedConstants.isAlgebraicOverFiniteField_constantField Fact.out inferInstance
  obtain ⟨hfin, ⟨hfree, hfinZ⟩, -, ⟨W0, -, -⟩, htr⟩ := CurveTraceFormulaUnconditional.curveTraceFormula_holds (kF (K := K) p) L (HE.Cl K) l S O (m → O)
    (p ^ (a * n)) (rs (g0 ^ n)) (towerLatticeRep (hint := hint) hC hW hj) (latticeActionEquiv (hint := hint) hj (g0 ^ n)) hac hci
    hC.2.2.1 inferInstance hC.2.2.2.1 (natCast_prime_ne_zero_constField hpl) (hC.2.2.2.2.2.2.2.2.2.2 a hOK).1 (S_ne_of_curve_ok hOK hC) hfrob
    (exists_open_towerSubgroup_congruence hC hT hW hj hXo hc) (fun g g' hcj v => towerRepresentation_compat hC hW hj (g0 ^ n) g g' hcj v)
  obtain ⟨TR, hTR⟩ := (CurveTraceFormulaUnconditional.curveTraceFormula_holds (kF (K := K) p) L (HE.Cl K) l S O (m → O)
    (p ^ (a * n)) (rs (g0 ^ n)) (towerLatticeRep (hint := hint) hC hW hj) (latticeActionEquiv (hint := hint) hj (g0 ^ n)) hac hci
    hC.2.2.1 inferInstance hC.2.2.2.1 (natCast_prime_ne_zero_constField hpl) (hC.2.2.2.2.2.2.2.2.2.2 a hOK).1 (S_ne_of_curve_ok hOK hC) hfrob
    (exists_open_towerSubgroup_congruence hC hT hW hj hXo hc) (fun g g' hcj v => towerRepresentation_compat hC hW hj (g0 ^ n) g g' hcj v)).2.2.1
  haveI := hfree; haveI := hfinZ
  obtain ⟨Wp, c, hcb, hlk, hsum⟩ := fixedPlaces_parametrization hC hOK hFz g0 hg0 hn hfin W (W0 (S_ne_of_curve_ok hOK hC).some)
  have key := htr TR hTR Wp (fun x => towerElementOfGeometric hC (c x) (hcb x)) hlk
  have hcmp := hCmp p l hpl ka K hfun X a hOK L inferInstance inferInstance inferInstance S rs hC hT m W hW O j P hj hnorm
    (towerLatticeRep (hint := hint) hC hW hj) (fun g σ _ e f => towerLatticeRep_le hC hW hj g σ e f) (g0 ^ n)
    (latticeActionEquiv (hint := hint) hj (g0 ^ n)) (latticeActionEquiv_le hj (g0 ^ n)) (T ^ n) (isCocycleConjugation_pow hTc n) TR hTR
  rw [← hsum, finsum_mem_eq_finite_toFinset_sum _ hfin]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at key
  have key' := congrArg j key
  rw [map_sum] at key'
  simp only [fun x => latticeTrace_term (hint := hint) hC hW hj (c x) (g0 ^ n) (towerElementOfGeometric hC (c x) (hcb x)) (fun t => rfl)] at key'
  rw [key', map_mul, map_sub, trace_latticeActionEquiv hj (g0 ^ n), ← hcmp, map_natCast]
  congr 1
  · push_cast; rw [pow_mul]
  · congr 1
    rw [← Matrix.toLin'_pow, LinearMap.trace_eq_matrix_trace (EllAdicAlgClosure l) (Pi.basisFun (EllAdicAlgClosure l) m), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin', map_pow, Units.val_pow_eq_pow_val]

theorem traceFormulaOfLatticeComparison_holds : TraceFormulaOfLatticeComparison := by
  intro hBr2 hLat hCmp p l _ _ hpl ka K _ _ _ _ _ hfun X a hOK m _ _ W hW _ g0 T hg0 hTc
  obtain ⟨L, _, _, _, S, rs, hC, -, hT⟩ := hBr2 p l hpl ka K hfun X hOK.1 hOK.2.1
  haveI : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  haveI := hOK.1
  haveI : CompactSpace X.G := isCompact_iff_compactSpace.mp X.F.fixingSubgroup_isClosed.isCompact
  obtain ⟨O, _, _, _, _, _, j, P, hj, hnorm, hint, hc⟩ := hLat l X.G m W hW.1 hW.2.1
  obtain ⟨Λ, hmul, hLg⟩ := exists_ratio_reverseCharpoly_log_traces ((p : EllAdicAlgClosure l) ^ a) T (Matrix.toLin' (W g0).val)
  exact ⟨Λ, fun dg gF hFz => hLg _ fun n hn =>
    lefschetz_trace_of_cocycleTraceComparison hpl hfun hCmp hOK hC hT hW hj hnorm hint hc g0 T hg0 hTc hFz n hn, hmul⟩

end AffineCurveCorrespondences
end G
end PadicSections
