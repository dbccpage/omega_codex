import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.Difference
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.Algebraicity
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section U4A
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} {a : κ} {ε : ℤˣ} {E : El P b a ε} {B : Type} [NormedField B] [Algebra κ B] {Y : TiltedEllipticCover E B}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
attribute [-instance] IsTopologicalAddTorsor.regularSpace IsTopologicalAddTorsor.t0Space IsTopologicalTorsor.regularSpace IsTopologicalTorsor.t0Space PolynormableSpace.continuousSMul instNontrivialTopologyOfT0SpaceOfNontrivial Ring.HasFiniteQuotients.instFiniteQuotientIdealOfNeZero IsLocalRing.instFiniteQuotientIdealHPowNatMaximalIdealOfIsNoetherianRingOfResidueField instIsMulCommutativeSubtypeMemMinOfIsConcreteLE instIsMulCommutativeSubtypeMemMinOfIsConcreteLE_1 instInfiniteSubtypeMemSubgroupOfIsCyclicOfNontrivial instInfiniteSubtypeMemAddSubgroupOfIsAddCyclicOfNontrivial Matrix.instBorelSpaceOfCountableOfSecondCountableTopology Pi.instCharZero Pi.instExpChar Matrix.instCharZero Matrix.instExpChar Algebra.HasSeparableResidueFieldsAt.isSeparable Algebra.HasSeparableResidueFieldsAt.isSeparable_quotient UniqueFactorizationMonoid.instWfDvdMonoidOfSubsingleton Sigma.isEmpty_fibers CategoryTheory.instIsDiscreteOfSubsingletonOfIsThin CategoryTheory.instLocallySmallOfIsAccessibleCategory in
attribute [local instance 2000] Module.Free.of_divisionRing DivisionSemiring.to_moduleIsTorsionFree FiniteDimensional.finiteDimensional_submodule MeasureTheory.Measure.IsHaarMeasure.sigmaFinite MeasureTheory.Measure.IsAddHaarMeasure.sigmaFinite MeasureTheory.instSFiniteOfSigmaFinite IsTopologicalGroup.regularSpace instR1Space sigmaCompactSpace_of_locallyCompact_secondCountable TopologicalSpace.SecondCountableTopology.to_firstCountableTopology BorelSpace.opensMeasurable Subtype.borelSpace Prod.borelSpace secondCountableTopologyEither_of_right in
theorem dual_basis_comp_orthogonal (hX2 : X2) (hU0 : U0) (U : TiltedModelCover X Y) {n : Fin M.n → ℕ} {u u' : ∀ i, Fin (n i) → PtL a (M.Fb i)} {N : ℕ}
    (hD : ∀ i, IsDualBasisOfMaps a Set.univ Set.univ (u i) (u' i) N) (J : (Σ i, Fin (n i)) → CoverHom E S)
    (J' : (Σ i, Fin (n i)) → E.toSv.Z →ₗ[ℚ_[l]] S.Z) (hJ : ∀ s, IsInducedByPoint X E s.1 (u' s.1 s.2) (J s))
    (hJ' : ∀ s z m, U.mu (J' s z) m = Pi.single s.1 (pl _ (U.up s.1 (u s.1 s.2)) (Y.β z m))) (s s' : Σ i, Fin (n i)) :
    J s ∘ₗ J' s' = if s = s' then N • LinearMap.id else 0 := by
  apply LinearMap.ext
  intro z
  apply Y.be.1
  funext m
  rw [LinearMap.comp_apply, ((hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U s.1 (u' s.1 s.2)).2.2 _ (hJ s)).2 _ m, hJ']
  obtain ⟨i, c⟩ := s
  obtain ⟨i', c'⟩ := s'
  by_cases hi : i' = i
  · subst hi
    have hXt := U.xt.1 i'
    obtain ⟨-, hDb2, -⟩ := hX2 l κ (M.Fb i') B (U.L i') a ε (n i') N (u i') (u' i') (U.up i') hXt E.ok.2.1 (fun w => rfl) (hD i')
    simp only [Pi.single_eq_same]
    have h := (hDb2 c).2.2.2 c' (Y.β z m)
    simp only [Function.comp_apply] at h
    rw [h]
    by_cases hc : c = c'
    · subst hc; simp [map_nsmul]
    · have hne : (⟨i', c⟩ : Σ i, Fin (n i)) ≠ ⟨i', c'⟩ := fun h => hc (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
      simp [hc, hne]
  · have hne : (⟨i, c⟩ : Σ i, Fin (n i)) ≠ ⟨i', c'⟩ := fun h => hi (congrArg Sigma.fst h).symm
    simp only [Pi.single_eq_of_ne (Ne.symm hi) , map_zero, if_neg hne, LinearMap.zero_apply]
    simp

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nsmul_eq_sum_comp_dual_basis (hX2 : X2) (hU0 : U0) (hW1 : W1) (hN1 : N1) (U : TiltedModelCover X Y) {n : Fin M.n → ℕ} {u u' : ∀ i, Fin (n i) → PtL a (M.Fb i)} {N : ℕ}
    (hD : ∀ i, IsDualBasisOfMaps a Set.univ Set.univ (u i) (u' i) N) (J : (Σ i, Fin (n i)) → CoverHom E S)
    (J' : (Σ i, Fin (n i)) → E.toSv.Z →ₗ[ℚ_[l]] S.Z) (hJ : ∀ s, IsInducedByPoint X E s.1 (u' s.1 s.2) (J s))
    (hJ' : ∀ s z m, U.mu (J' s z) m = Pi.single s.1 (pl _ (U.up s.1 (u s.1 s.2)) (Y.β z m))) :
    ∀ j ∈ InducedHomLattice X E, N • j = ∑ s, j ∘ₗ J' s ∘ₗ J s := by
  intro j hj
  induction hj using AddSubgroup.closure_induction with
  | mem Jv hv =>
    obtain ⟨i, v, hv⟩ := hv
    apply LinearMap.ext
    intro z
    apply Y.be.1
    funext m
    have hXt := U.xt.1 i
    obtain ⟨-, -, hDb3⟩ := hX2 l κ (M.Fb i) B (U.L i) a ε (n i) N (u i) (u' i) (U.up i) hXt E.ok.2.1 (fun w => rfl) (hD i)
    have hRtv : HasCoordsIn₂ (Set.range (algebraMap (M.Fb i) (U.L i))) (U.up i v) := rt_range_im _ _ v
    have hx0 : U.mu z m i ∈ P0 B (U.L i) := partClass_mem_degreeZero hW1 hN1 U z m i
    have key : ∀ (w : S.Z), Y.β (Jv w) m = pu _ (U.up i v) (U.mu w m i) := fun w =>
      ((hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i v).2.2 Jv hv).2 w m
    have keyJ : ∀ s (w : S.Z), Y.β (J s w) m = pu _ (U.up s.1 (u' s.1 s.2)) (U.mu w m s.1) := fun s w =>
      ((hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U s.1 (u' s.1 s.2)).2.2 _ (hJ s)).2 w m
    have hA : N • pu _ (U.up i v) (U.mu z m i) =
        ∑ c, pu _ (U.up i v) (pl _ (U.up i (u i c)) (pu _ (U.up i (u' i c)) (U.mu z m i))) := by
      have h3 := hDb3 (U.up i v) hRtv (U.mu z m i) hx0
      rw [map_sub, map_nsmul, map_sum, sub_eq_zero] at h3
      exact h3
    rw [LinearMap.sum_apply, map_sum, Finset.sum_apply, LinearMap.smul_apply, map_nsmul, Pi.smul_apply, key, hA]
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun c _ => ?_
      show _ = Y.β (Jv (J' ⟨i, c⟩ (J ⟨i, c⟩ z))) m
      rw [key, hJ', keyJ]
      simp only [Pi.single_eq_same]
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun c _ => ?_
      show Y.β (Jv (J' ⟨i', c⟩ (J ⟨i', c⟩ z))) m = 0
      rw [key, hJ']
      simp only [Pi.single_eq_of_ne (Ne.symm hi'), map_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  | zero => simp
  | add j j' _ _ h1 h2 =>
    simp only [LinearMap.add_comp, Finset.sum_add_distrib]
    rw [smul_add]
    exact congrArg₂ (· + ·) h1 h2
  | neg j _ h =>
    simp only [LinearMap.neg_comp, Finset.sum_neg_distrib]
    have e : N • (-j) = -(N • j) := by
      first
        | exact nsmul_neg j N
        | exact smul_neg N j
    exact e.trans (congrArg Neg.neg h)
end U4A
end PadicSections.G.LocalCurveModels
