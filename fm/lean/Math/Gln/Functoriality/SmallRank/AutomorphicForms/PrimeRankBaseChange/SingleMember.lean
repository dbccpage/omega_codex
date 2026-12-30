import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.ConjugateSelfDuality
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.BaseChangeInduction
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.QuadraticExtensionPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedParameters
import Mathlib
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.InertPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystems
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.UnitaryDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.OneDimensionalConstituents
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TransposeSemisimple
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.NewtonIdentities
import Gln.Functoriality.SmallRank.NumberFields.Towers.QuadraticSteps
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.StrongApproximation
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.Statements.IndependentRestatements.CuspFormsGLn
import Gln.Functoriality.SmallRank.Statements.Ramanujan.SatoTate
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.DoubleCosets
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnitaryHeckeCharacter
import Gln.Functoriality.SmallRank.Statements.Ramanujan.ExactLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.SpectralPairing
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.InductionAdjunction
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.TotallyRealClosure
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SatakeForm
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.SignOfPole
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.CyclicSubspaces
import Gln.Functoriality.SmallRank.Statements.IndependentRestatements.Temperedness
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerTransfers
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModels
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ExactBaseChange
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.AuxiliaryFields
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.PairingOfInductions
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.Assembly.BaseChangeAndInduction.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LFactorPolynomial
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.ProductGroupRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.SplitPlaceComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.IntegralHeckeEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.MaximumPrinciple
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.Crystallinity
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.SplitPlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.InertPlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.DecompositionGroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.LinearlyDisjointNorms
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.WeilGroupTrace
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.SplitQuadraticField
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.LatticesAndTraceLimits
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SelfTwistNoncuspidal
import Gln.Functoriality.SmallRank.Statements.BaseChange.ArthurClozel
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.BaseChangeInduction
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace BaseChangeInfinitePlaces
theorem rank_one {k : Fld} [NumberField k] (a : CF k) : rank {a} = a.rk := by simp [rank]
theorem isobaricInner_singleton_eq_zero {k : Fld} [NumberField k] (C : Isob k) (a : CF k) (h : a ∉ C) : ipI C {a} = 0 := by
  unfold ipI
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
  exact Multiset.count_eq_zero_of_notMem fun m => h (Multiset.mem_singleton.1 m ▸ hc)
theorem ne_zero_of_rank {k : Fld} [NumberField k] {A : Isob k} (h : 0 < rank A) : A ≠ 0 := by
  rintro rfl
  simp [rank] at h
theorem one_gal (hA : TotallyRealFunctoriality.WeakInductionRealOrCM) (hB : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (adj : Adj) (ri : ResInd) (f : BcF) (it : InfinitesimalCharacterBaseChange₂) (F K : Fld) [NumberField F]
    [tF : IsTotallyReal F] [NumberField K] [tK : IsTotallyReal K] (g : GalOver F K) (a : CF F) (A' : Isob K)
    (ua : a.f.Unitary) (pr : a.rk.Prime) (nz : ∃ φ, ∃ z ∈ a.f.inf φ, z.re ≠ 0) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC g.1 {a} A') :
    A'.card = 1 := by
  have rk : rank A' = a.rk := ((f F K g.1).1 {a} A' W).trans (rank_one a)
  have ua1 : AutomorphicTensorProduct.Unit {a} := AutomorphicTensorProduct.unit_one.2 ua
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (ne_zero_of_rank (rk ▸ pr.pos))
  have ub : AutomorphicTensorProduct.Unit {b} := AutomorphicTensorProduct.unit_one.2 (uA' b hb)
  obtain ⟨C, uC, wc⟩ := hA F K g.1 (.inl tF) (.inl tK) {b} ub
  have e := adj F K g.1 {a} C A' {b} ua1 uC uA' ub W wc
  have hm : a ∈ C := by
    by_contra n
    rw [isobaricInner_singleton_eq_zero C a n] at e
    have : ipI {b} A' = A'.count b := by simp [ipI]
    rw [this] at e
    exact (Multiset.count_pos.2 hb).ne e
  obtain ⟨C0, rfl⟩ := Multiset.exists_cons_of_mem hm
  have u0 : AutomorphicTensorProduct.Unit C0 := fun π m => uC π (Multiset.mem_cons_of_mem m)
  obtain ⟨C0', u0', w0⟩ := hB F K g.1 (.inl tF) (.inl tK) C0 u0
  have ws := (f F K g.1).2.1 {a} C0 A' C0' W w0
  rw [Multiset.singleton_add] at ws
  have us : AutomorphicTensorProduct.Unit (A' + C0') := fun π m => (Multiset.mem_add.1 m).elim (uA' π) (u0' π)
  have al := ri F K g _ {b} _ ub uC us wc ws
  have hr : ∀ ρ ∈ A', ρ.rk = b.rk := fun ρ m => by
    obtain ⟨b', hb', e⟩ := al ρ (Multiset.mem_add.2 (.inl m))
    rwa [Multiset.mem_singleton.1 hb'] at e
  have cr : A'.card * b.rk = a.rk := by
    rw [← rk, rank, Multiset.map_congr rfl hr, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]
  rcases (Nat.dvd_prime pr).1 (Dvd.intro_left _ cr) with h1 | h1
  · exfalso
    obtain ⟨φ, z, hz, hn⟩ := nz
    obtain ⟨φ', e'⟩ := BaseChangeAndInduction.InductionSelfDuality.exists_ext g.1 φ
    have t := it.1 F K g.1 {a} A' ua1 uA' W φ'
    rw [e', isobaricInfinitesimalCharacter, isobaricInfinitesimalCharacter, Multiset.singleton_bind] at t
    obtain ⟨ρ, hρ, m⟩ := Multiset.mem_bind.1 (t ▸ hz)
    exact hn (it.2 K ρ (uA' ρ hρ) ((hr ρ hρ).trans h1) φ' z m)
  · rw [h1] at cr
    exact Nat.eq_of_mul_eq_mul_right pr.pos (cr.trans (one_mul _).symm)
theorem up (hB : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (f : BcF) (K L : Fld) [NumberField K] [tK : IsTotallyReal K] [NumberField L] [tL : IsTotallyReal L]
    (h : K ≤ L) (A : Isob K) (u : AutomorphicTensorProduct.Unit A) : ∃ A' : Isob L, AutomorphicTensorProduct.Unit A' ∧ WBC h A A' ∧ A.card ≤ A'.card := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, fun _ m => absurd m (Multiset.notMem_zero _), .of_forall fun w => by simp [satI], by simp⟩
  | cons ρ s ih =>
    obtain ⟨s', us, ws, cs⟩ := ih fun π m => u π (Multiset.mem_cons_of_mem m)
    have uρ : AutomorphicTensorProduct.Unit {ρ} := AutomorphicTensorProduct.unit_one.2 (u ρ (Multiset.mem_cons_self _ _))
    obtain ⟨B, uB, wB⟩ := hB K L h (.inl tK) (.inl tL) {ρ} uρ
    have rB : rank B = ρ.rk := ((f K L h).1 _ _ wB).trans (rank_one ρ)
    have nB : 0 < B.card := Multiset.card_pos.2 (ne_zero_of_rank (rB ▸ ρ.2))
    have w := (f K L h).2.1 {ρ} s B s' wB ws
    rw [Multiset.singleton_add] at w
    refine ⟨B + s', fun π m => (Multiset.mem_add.1 m).elim (uB π) (us π), w, ?_⟩
    rw [Multiset.card_cons, Multiset.card_add]
    omega
end BaseChangeInfinitePlaces
open BaseChangeInfinitePlaces
theorem oneOf : OneOf := by
  intro _ hA hB adj ri cl f it F K _ tF _ tK h a A' ua pr nz uA' W
  obtain ⟨L, nL, tL, hl, g⟩ := cl F K h
  obtain ⟨A'', u'', w'', c⟩ := up hB f K L hl A' uA'
  have e := one_gal hA hB adj ri f it F L g a A'' ua pr nz u'' ((f F K h).2.2.2 L hl {a} A' A'' W w'')
  have rk : rank A' = a.rk := ((f F K h).1 {a} A' W).trans (BaseChangeInfinitePlaces.rank_one a)
  have p := Multiset.card_pos.2 (ne_zero_of_rank (rk ▸ pr.pos))
  omega
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
theorem tB0 (S : SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (hd : TotallyRealFunctoriality.IsobaricUnitaryDecomposition) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (hb : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hx : TotallyRealFunctoriality.X2) (hi : TotallyRealFunctoriality.ReRes)
    (f : BcF) (o : One) : ExactCuspidalBaseChange := by
  intro F K _ tF _ tK h π pr nz
  have u1 : AutomorphicTensorProduct.Unit {TotallyRealFunctoriality.ofUnitaryCusp π} := AutomorphicTensorProduct.unit_one.2 π.2.2
  obtain ⟨A', uA', W⟩ := hb F K h (.inl tF) (.inl tK) {TotallyRealFunctoriality.ofUnitaryCusp π} u1
  obtain ⟨ρ, rfl⟩ := Multiset.card_eq_one.1 (o F K h (TotallyRealFunctoriality.ofUnitaryCusp π) A' π.2.2 pr nz uA' W)
  have uρ : ρ.f.Unitary := uA' ρ (Multiset.mem_singleton_self _)
  have res := (hx F K h (.inl tF) (.inl tK) {TotallyRealFunctoriality.ofUnitaryCusp π} {ρ} u1 uA').1 W
  obtain ⟨r1, r2⟩ := hi F K h {TotallyRealFunctoriality.ofUnitaryCusp π} {ρ} (.inl tK) u1 uA' W
  let π' : UC K := ⟨ρ.1, ρ.2, uρ⟩
  have eo : TotallyRealFunctoriality.ofUnitaryCusp π' = ρ := rfl
  refine ⟨π', ?_, eo ▸ W, fun v w ow => ?_, fun v w e => ?_, fun v w e => ?_⟩
  · have := (f F K h).1 _ _ W
    simpa [rank, TotallyRealFunctoriality.ofUnitaryCusp] using this
  · have t := TotallyRealFunctoriality.x2.par_res S T hs hr h _ _ u1 uA' res ow
    rw [show LocalLanglandsCorrespondence.parI (ptV F v) {TotallyRealFunctoriality.ofUnitaryCusp π} = π.1.2.par (ptV F v) by rw [LocalLanglandsCorrespondence.parI, Multiset.singleton_bind]; rfl,
      show LocalLanglandsCorrespondence.parI (ptV K w) {ρ} = ρ.f.par (ptV K w) by rw [LocalLanglandsCorrespondence.parI, Multiset.singleton_bind]] at t
    exact t
  · exact (TotallyRealFunctoriality.x2.realParameter_singleton π' w).symm.trans ((r1 v w e).trans (TotallyRealFunctoriality.x2.realParameter_singleton π v))
  · have t := (r2 v w e).trans (congrArg _ (TotallyRealFunctoriality.x2.realParameter_singleton π v))
    rw [TotallyRealFunctoriality.coI, Multiset.singleton_bind] at t
    exact t
end CyclicBaseChange
end
end
section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.V.CuspidalRepresentationMembership
open SymplecticTransfer LocalHarmonicAnalysis EisensteinContinuation.N
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)}
theorem mem_o {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {P : Set E} {x : E}
    (h : ∀ w ∈ P, ⟪w, x⟫_ℂ = 0) : x ∈ (Submodule.span ℂ P)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem w hw => exact h w hw
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
theorem orth_ci {R : UnitaryContinuousRep H} (P : Set R.E) (hP : ∀ g, ∀ w ∈ P, R.ρ g w ∈ P) : R.IsClosedInvariant (Submodule.span ℂ P)ᗮ :=
  ⟨Submodule.isClosed_orthogonal _, fun g x hx => mem_o fun w hw => by
    have h1 := (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span (hP g⁻¹ w hw))
    have e := (R.ρ g).inner_map_map (R.ρ g⁻¹ w) x
    rw [← R.mul, mul_inv_cancel, R.one] at e
    exact e.trans h1⟩
theorem integral_mul_conj_ne_zero (hD : IsFundamentalDomain Γ D μ) {A : H → ℂ} (hA : A ∈ C2 Γ 𝒩 μ D) (A0 : A ≠ 0) :
    ∫ g in D, A g * starRingEnd ℂ (A g) ∂μ ≠ 0 := by
  have hT := cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD
  let a : C2S Γ μ D 𝒩 := ⟨A, hA⟩
  intro e
  have e1 : ⟪jH hT a, jH hT a⟫_ℂ = 0 := by
    rw [inner_hilbertEmbedding]
    refine .trans (integral_congr_ae ?_) e
    filter_upwards [jH_ae_eq_restrict hT a] with y hy
    rw [hy]
  exact A0 (congrArg Subtype.val (hilbertEmbedding_injective hT hD ((inner_self_eq_zero.1 e1).trans (map_zero _).symm)))
theorem key (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) (hf : μ D < ⊤)
    (hs : Smoother Γ 𝒩 μ D) {σ : Submodule ℂ (H → ℂ)} {A : H → ℂ} (hA : A ∈ C2 Γ 𝒩 μ D) (A0 : A ≠ 0)
    (cl : ∀ σ', CuspRep Γ 𝒩 μ D σ' → σ' ≠ σ → ∀ ψ ∈ σ', ∫ g in D, A g * starRingEnd ℂ (ψ g) ∂μ = 0) : A ∈ σ := by
  have hT := cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD
  let a : C2S Γ μ D 𝒩 := ⟨A, hA⟩
  let P : Set (lTwoClosureRep hT hD).E := {w | ∃ σ', CuspRep Γ 𝒩 μ D σ' ∧ σ' ≠ σ ∧ ∃ ψ : C2S Γ μ D 𝒩, ψ.1 ∈ σ' ∧ w = jH hT ψ}
  have hP : ∀ g, ∀ w ∈ P, (lTwoClosureRep hT hD).ρ g w ∈ P := by
    rintro g _ ⟨σ', h1, h2, ψ, m, rfl⟩
    exact ⟨σ', h1, h2, rtL hT g ψ, h1.1.2.1 g _ m, π0_j hT hD g ψ⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = (Submodule.span ℂ P)ᗮ := ⟨_, rfl⟩
  have hS : (lTwoClosureRep hT hD).IsClosedInvariant S := hSd ▸ orth_ci P hP
  have aS : jH hT a ∈ S := hSd ▸ mem_o (by
    rintro _ ⟨σ', h1, h2, ψ, m, rfl⟩
    rw [inner_hilbertEmbedding]
    refine .trans (integral_congr_ae ?_) (cl σ' h1 h2 ψ.1 m)
    filter_upwards [jH_ae_eq_restrict hT ψ] with y hy
    rw [hy])
  have uniq : ∀ V, (lTwoClosureRep hT hD).IrrSub V → V ≤ S → back hT V = σ := by
    intro V hV le
    have hc := back_cusp hT hD hΓ hV
    by_contra ne
    refine hc.2.1 (eq_bot_iff.2 fun φ hφ => ?_)
    have m := back_le hT V hφ
    have w := (mem_back hT ⟨φ, m⟩).1 hφ
    have l := le w
    rw [hSd] at l
    have z : ⟪jH hT ⟨φ, m⟩, jH hT ⟨φ, m⟩⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).1 l _ (Submodule.subset_span ⟨_, hc, ne, ⟨φ, m⟩, hφ, rfl⟩)
    exact congrArg Subtype.val (hilbertEmbedding_injective hT hD ((inner_self_eq_zero.1 z).trans (map_zero _).symm))
  have S0 : S ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨_, aS, fun e =>
    A0 (congrArg Subtype.val (hilbertEmbedding_injective hT hD (e.trans (map_zero _).symm)))⟩
  obtain ⟨V, le, hV, -⟩ := exists_cusp hT hD hΓ hf hs hS S0
  have hσV := uniq V hV le
  have := hV.1.hop
  obtain ⟨y, hy, z, hz, e⟩ := V.exists_add_mem_mem_orthogonal (jH hT a)
  have zS : z ∈ S := by
    have : z = jH hT a - y := by rw [e]; abel
    rw [this]; exact S.sub_mem aS (le hy)
  have z0 : z = 0 := by
    by_contra z0
    have c : (lTwoClosureRep hT hD).IsClosedInvariant (S ⊓ Vᗮ) := ⟨hS.1.inter hV.1.orth.1, fun g x hx => ⟨hS.2 g x hx.1, hV.1.orth.2 g x hx.2⟩⟩
    obtain ⟨V', le', hV', -⟩ := exists_cusp hT hD hΓ hf hs c ((Submodule.ne_bot_iff _).2 ⟨z, ⟨zS, hz⟩, z0⟩)
    have eV : V' = V := calc
      V' = fwd hT (back hT V') := (fwd_back hT hD hΓ hV'.1).symm
      _ = fwd hT (back hT V) := by rw [uniq V' hV' (le'.trans inf_le_left), hσV]
      _ = V := fwd_back hT hD hΓ hV.1
    have l2 : V' ≤ Vᗮ := le'.trans inf_le_right
    rw [eV] at l2
    exact hV.2.1 (eq_bot_iff.2 ((le_inf le_rfl l2).trans V.inf_orthogonal_eq_bot.le))
  have aV : jH hT a ∈ V := by rw [e, z0, add_zero]; exact hy
  rw [← hσV]
  exact (mem_back hT a).2 aV
end CyclicBaseChange.V.CuspidalRepresentationMembership
end
end
section
namespace TotallyRealModularity
theorem seedOf : SeedOf := Se.seed_of RamanujanSelberg.parU
end TotallyRealModularity
end
section
open Filter Topology
noncomputable section
namespace TotallyRealModularity.LocalEulerFactors
def eu (c : Multiset ℂ) (x : ℂ) : ℂ := ((c.map fun a => 1 - a * x).prod)⁻¹
theorem eulerFactor_add (c c' : Multiset ℂ) (x : ℂ) : eu (c + c') x = eu c x * eu c' x := by
  simp only [eu, Multiset.map_add, Multiset.prod_add, mul_inv]
theorem one_fac {z : ℂ} {x : ℝ} (hz : ‖z‖ ≤ x) (hx : x ≤ 1 / 2) :
    ∃ r, ‖(1 - z)⁻¹‖ = Real.exp r ∧ |r - z.re| ≤ x ^ 2 := by
  have z0 := norm_nonneg z
  have ne : 1 - z ≠ 0 := fun e => by
    have : z = 1 := by linear_combination -e
    rw [this, norm_one] at hz; linarith
  refine ⟨-Real.log ‖1 - z‖, by rw [Real.exp_neg, Real.exp_log (norm_pos_iff.2 ne), norm_inv], ?_⟩
  have h := Complex.norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
  have h2 := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, Complex.log_re, norm_neg, Complex.neg_re, ← sub_eq_add_neg] at h2
  rw [show -Real.log ‖1 - z‖ - z.re = -(Real.log ‖1 - z‖ - -z.re) by ring, abs_neg]
  refine h2.trans ?_
  have h3 : (1 - ‖z‖)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
  have h4 : ‖z‖ ^ 2 ≤ x ^ 2 := by gcongr
  nlinarith [sq_nonneg ‖z‖]
theorem loc_fac (c : Multiset ℂ) (hc : ∀ a ∈ c, ‖a‖ ≤ 1) {x : ℝ} (x0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (∃ r, ‖eu c x‖ = Real.exp r ∧ |r - c.sum.re * x| ≤ c.card * x ^ 2) ∧ |c.sum.re| ≤ c.card := by
  induction c using Multiset.induction_on with
  | empty => exact ⟨⟨0, by simp [eu], by simp⟩, by simp⟩
  | cons a c ih =>
    obtain ⟨⟨r, e, b⟩, b2⟩ := ih fun b hb => hc b (Multiset.mem_cons_of_mem hb)
    have ha := hc a (Multiset.mem_cons_self _ _)
    obtain ⟨r', e', b'⟩ := one_fac (z := a * x) (x := x)
      (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg x0]; nlinarith) hx
    have ha2 := (Complex.abs_re_le_norm a).trans ha
    rw [Complex.re_mul_ofReal] at b'
    rw [Multiset.sum_cons, Complex.add_re, Multiset.card_cons]
    push_cast
    rw [abs_le] at b b' b2 ha2
    refine ⟨⟨r' + r, ?_, abs_le.2 ⟨by linarith [b.1, b'.1], by linarith [b.2, b'.2]⟩⟩,
      abs_le.2 ⟨by linarith [b2.1, ha2.1], by linarith [b2.2, ha2.2]⟩⟩
    rw [Real.exp_add, ← e, ← e', ← norm_mul, eu, eu, Multiset.map_cons, Multiset.prod_cons, mul_inv]
theorem loc_cmp {c c' : Multiset ℂ} {n : ℕ} (hc : c.card ≤ n ∧ ∀ a ∈ c, ‖a‖ ≤ 1) (hc' : c'.card ≤ n ∧ ∀ a ∈ c', ‖a‖ ≤ 1)
    {x d : ℝ} (x0 : 0 ≤ x) (hx : x ≤ 1 / 2) (h2 : x ^ 2 ≤ d) (h : c.sum = c'.sum ∨ x ≤ d) :
    ‖eu c x‖ ≤ Real.exp (4 * n * d) * ‖eu c' x‖ := by
  obtain ⟨⟨r, e, b⟩, b2⟩ := loc_fac c hc.2 x0 hx
  obtain ⟨⟨r', e', b'⟩, b2'⟩ := loc_fac c' hc'.2 x0 hx
  rw [e, e', ← Real.exp_add, Real.exp_le_exp]
  have n1 : (c.card : ℝ) ≤ n := by exact_mod_cast hc.1
  have n2 : (c'.card : ℝ) ≤ n := by exact_mod_cast hc'.1
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have s0 := sq_nonneg x
  have d0 : 0 ≤ d := s0.trans h2
  have m1 : (c.card : ℝ) * x ^ 2 ≤ n * d := by gcongr
  have m2 : (c'.card : ℝ) * x ^ 2 ≤ n * d := by gcongr
  have m3 : (c.sum.re - c'.sum.re) * x ≤ 2 * n * d := by
    rcases h with h | h
    · rw [h, sub_self, zero_mul]; positivity
    · have : c.sum.re - c'.sum.re ≤ 2 * n := by linarith [(abs_le.1 b2).2, (abs_le.1 b2').1]
      calc _ ≤ 2 * n * x := by gcongr
        _ ≤ _ := by gcongr
  linarith [(abs_le.1 b).2, (abs_le.1 b').1]
variable {ι : Type}
def Ord (q : ι → ℝ) (c : ι → Multiset ℂ) (m : ℕ) : Prop := ∃ h : ℂ → ℂ, ContinuousAt h 1 ∧ h 1 ≠ 0 ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun v => eu (c v) ((q v : ℂ) ^ (-s))) (h s / (s - 1) ^ m)
theorem Ord.zero (q : ι → ℝ) : Ord q (fun _ => 0) 0 :=
  ⟨fun _ => 1, continuousAt_const, one_ne_zero, fun s _ => by simp [eu]⟩
theorem Ord.add {q : ι → ℝ} {c c' m m'} (a : Ord q c m) (b : Ord q c' m') : Ord q (fun v => c v + c' v) (m + m') := by
  obtain ⟨h, h1, h2, h3⟩ := a
  obtain ⟨g, g1, g2, g3⟩ := b
  refine ⟨fun s => h s * g s, h1.mul g1, mul_ne_zero h2 g2, fun s hs => ?_⟩
  simp only [eulerFactor_add]
  rw [pow_add, ← div_mul_div_comm]
  exact (h3 s hs).mul (g3 s hs)
theorem prod_cmp {z e : ι → ℂ} {Z L : ℂ} {d : ι → ℝ} (hz : HasProd z Z) (he : HasProd e L) (sd : Summable d)
    (d0 : ∀ i, 0 ≤ d i) (h : ∀ i, ‖z i‖ ≤ Real.exp (d i) * ‖e i‖) : ‖Z‖ ≤ Real.exp (∑' i, d i) * ‖L‖ := by
  refine le_of_tendsto_of_tendsto' (Tendsto.norm hz) ((Tendsto.norm he).const_mul _) fun F => ?_
  rw [norm_prod, norm_prod]
  calc _ ≤ ∏ i ∈ F, Real.exp (d i) * ‖e i‖ := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h i
    _ = Real.exp (∑ i ∈ F, d i) * ∏ i ∈ F, ‖e i‖ := by rw [Finset.prod_mul_distrib, Real.exp_sum]
    _ ≤ _ := by
      have := sd.sum_le_tsum F fun i _ => d0 i
      gcongr
theorem ord_le {q d : ι → ℝ} {c c' : ι → Multiset ℂ} {n m m' : ℕ} (q2 : ∀ v, 2 ≤ q v) (sd : Summable d)
    (hc : ∀ v, (c v).card ≤ n ∧ ∀ a ∈ c v, ‖a‖ ≤ 1) (hc' : ∀ v, (c' v).card ≤ n ∧ ∀ a ∈ c' v, ‖a‖ ≤ 1)
    (h2 : ∀ v, (q v)⁻¹ ^ 2 ≤ d v) (h : ∀ v, (c v).sum = (c' v).sum ∨ (q v)⁻¹ ≤ d v)
    (a : Ord q c m) (b : Ord q c' m') : m ≤ m' := by
  obtain ⟨f, f1, f2, f3⟩ := a
  obtain ⟨g, g1, -, g3⟩ := b
  by_contra lt
  obtain ⟨j, rfl⟩ : ∃ j, m = m' + (j + 1) := ⟨m - m' - 1, by omega⟩
  set C := Real.exp (∑' v, 4 * n * d v)
  have key : ∀ s : ℝ, 1 < s → ‖f s‖ ≤ C * ‖g s * ((s : ℂ) - 1) ^ (j + 1)‖ := fun s hs => by
    have hs' : 1 < (s : ℂ).re := by simpa using hs
    have H := prod_cmp (d := fun v => 4 * n * d v) (f3 s hs') (g3 s hs') (sd.mul_left _)
      (fun v => by have := (sq_nonneg _).trans (h2 v); positivity) fun v => by
        have q0 : 0 < q v := by linarith [q2 v]
        have x0 : 0 ≤ q v ^ (-s) := by positivity
        have x1 : q v ^ (-s) ≤ (q v)⁻¹ := by
          rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le (by linarith [q2 v]) (by linarith)
        have x2 : (q v)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos (q2 v)
        rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow q0.le]
        exact loc_cmp (hc v) (hc' v) x0 (x1.trans x2) (le_trans (by gcongr) (h2 v)) ((h v).imp id x1.trans)
    have ne : 0 < ‖(s : ℂ) - 1‖ := norm_pos_iff.2 fun e => by
      have := congrArg Complex.re e; simp at this; linarith
    rw [norm_div, norm_div, norm_pow, norm_pow, div_le_iff₀ (by positivity)] at H
    refine H.trans_eq ?_
    rw [norm_mul, norm_pow, pow_add _ m']; simp only [C]; field_simp
  have hι : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝 1) :=
    (Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds
  have T : Tendsto (fun s : ℝ => C * ‖g s * ((s : ℂ) - 1) ^ (j + 1)‖) (𝓝[>] 1) (𝓝 (C * ‖g 1 * ((1 : ℂ) - 1) ^ (j + 1)‖)) :=
    ((g1.tendsto.comp hι).mul ((hι.sub_const 1).pow _)).norm.const_mul C
  have := le_of_tendsto_of_tendsto (f1.tendsto.comp hι).norm T (eventually_nhdsWithin_of_forall key)
  simp at this
  exact f2 this
end TotallyRealModularity.LocalEulerFactors
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.LocalEulerFactors
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.UnitaryConverseAssembly (placeResidueChar₂)
variable {k : Fld} [NumberField k]
theorem ev_notMem {δ : Zb} (h : δ ≠ 0) : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, δ ∉ (ptV k v).P := by
  obtain ⟨r, r0, hr⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) δ).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h)
  have fin := Ideal.finite_factors (I := Ideal.span {(r : 𝓞 k)}) (by simpa using r0)
  refine fin.subset fun v hv => Ideal.dvd_span_singleton.2 ?_
  have m : (r : Zb) ∈ (ptV k v).P := Ideal.mem_of_dvd _ hr (not_not.1 hv)
  rw [← show _ = v.asIdeal from (ptV k v).ov, Ideal.under_def, Ideal.mem_comap, map_intCast]
  exact m
theorem ex_int {v : AutomorphicTensorProduct.Pl k} (e : Nat.card (𝓞 k ⧸ v.asIdeal) = placeResidueChar₂ v) (θ : 𝓞 k) : ∃ m : ℕ, θ - m ∈ v.asIdeal := by
  have : Fact (placeResidueChar₂ v).Prime := ⟨UnitaryConverseTheorem.UnitaryConverseAssembly.residueChar_prime₂ v⟩
  let _ := Ideal.Quotient.field v.asIdeal
  have := UnitaryConverseTheorem.UnitaryConverseAssembly.fin_res v
  have inj : Function.Injective (ZMod.castHom (dvd_refl (placeResidueChar₂ v)) (𝓞 k ⧸ v.asIdeal)) := (ZMod.castHom _ _).injective
  obtain ⟨m, hm⟩ := (inj.bijective_of_nat_card_le (by rw [e, Nat.card_zmod])).2 (Ideal.Quotient.mk v.asIdeal θ)
  exact ⟨m.val, by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hm, map_natCast, ZMod.castHom_apply, ZMod.natCast_val, sub_self]⟩
theorem orb_fin (t : Zb) : (Set.range fun g : G => g • t).Finite := by
  refine Set.Finite.of_finite_image (f := fun y : Zb => (y : Qb)) ?_ fun a _ b _ e => RingOfIntegers.ext e
  refine ((minpoly ℚ (t : Qb)).rootSet_finite Qb).subset ?_
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
  show Polynomial.aeval (g (t : Qb)) _ = 0
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
theorem ev_fix (θ : 𝓞 k) : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, Nat.card (𝓞 k ⧸ v.asIdeal) = placeResidueChar₂ v →
    ∀ g ∈ Dec (ptV k v).P, g • algebraMap (𝓞 k) Zb θ = algebraMap (𝓞 k) Zb θ := by
  set t := algebraMap (𝓞 k) Zb θ
  have H : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, ∀ y ∈ Set.range fun g : G => g • t, y ≠ t → y - t ∉ (ptV k v).P :=
    (eventually_all_finite (orb_fin t)).2 fun y _ => by
      by_cases h : y = t
      · exact .of_forall fun _ n => (n h).elim
      · exact (ev_notMem (sub_ne_zero.2 h)).mono fun _ a _ => a
  refine H.mono fun v hv e g hg => by_contra fun n => hv _ ⟨g, rfl⟩ n ?_
  obtain ⟨m, hm⟩ := ex_int e θ
  rw [← show _ = v.asIdeal from (ptV k v).ov, Ideal.under_def, Ideal.mem_comap, map_sub, map_natCast] at hm
  have h2 : g • (t - m) ∈ g • (ptV k v).P := Ideal.smul_mem_pointwise_smul _ _ _ hm
  rw [mem_Dec.1 hg, smul_sub, show g • (m : Zb) = m from map_natCast (MulSemiringAction.toRingHom G Zb g) m] at h2
  have h3 := Ideal.sub_mem _ h2 (show t - m ∈ _ from hm)
  rwa [sub_sub_sub_cancel_right] at h3
theorem ev_dec : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, Nat.card (𝓞 k ⧸ v.asIdeal) = placeResidueChar₂ v → Dec (ptV k v).P ≤ Gal k := by
  refine (eventually_all.2 fun i => ev_fix (RingOfIntegers.basis k i)).mono fun v hv e g hg => mem_Gal.2 fun x hx => ?_
  have : (g : Qb →ₐ[ℚ] Qb).toLinearMap.comp k.val.toLinearMap = k.val.toLinearMap := (integralBasis k).ext fun i => by
    rw [integralBasis_apply]
    exact congrArg (fun y : Zb => (y : Qb)) (hv i e g hg)
  exact LinearMap.congr_fun this ⟨x, hx⟩
theorem eventually_or_of_almostAllDegreeOnePlaces {Q : AutomorphicTensorProduct.Pl k → Prop} (h : AlmostAllDegreeOnePlaces k fun P hP => Q (PolarisedDeformation.pt k P hP).v) :
    ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, Q v ∨ (SymplecticTransfer.qv v)⁻¹ ≤ (placeResidueChar₂ v : ℝ) ^ (-(2 : ℝ)) := by
  obtain ⟨B, hB⟩ := h
  filter_upwards [ev_dec (k := k), (LB.PrimesOverFinset₂ k B).eventually_cofinite_notMem] with v h1 h2
  obtain ⟨f, hf, e⟩ := UnitaryConverseTheorem.UnitaryConverseAssembly.card_eq v
  have p1 : (1 : ℝ) < placeResidueChar₂ v := by exact_mod_cast (UnitaryConverseTheorem.UnitaryConverseAssembly.residueChar_prime₂ v).one_lt
  rcases Nat.lt_or_ge f 2 with h | h
  · obtain rfl : f = 1 := by omega
    have : Q _ := hB _ (ptV k v).max (LB.not_mem_badPlaces_iff.1 h2) (h1 (by rw [e, pow_one]))
    rw [show (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max).v = v from HeightOneSpectrum.ext (ptV k v).ov] at this
    exact .inl this
  · right
    rw [Real.rpow_neg (by linarith), Real.rpow_two, SymplecticTransfer.residueCard_eq_card_quotient₂, e, Nat.cast_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ p1.le h)
theorem sat_ex (a : CF k) {v : AutomorphicTensorProduct.Pl k} (s : (a.f.loc v).Sph) : ∃ α, HeckeM (a.f.loc v) α ∧ sat (a.f.loc v) = ms α := by
  obtain ⟨α, h⟩ := RankinSelbergTheory.hecke_ex (LocalCoefficients.locF_holds k _ a.f v).1.1 s
  exact Classical.epsilon_spec (p := fun t => ∃ α, HeckeM (a.f.loc v) α ∧ t = ms α) ⟨_, α, h, rfl⟩
def rt (S : Finset (AutomorphicTensorProduct.Pl k)) (X Y : Isob k) (v : {v // v ∉ S}) : Multiset ℂ :=
  tens (satI X v.1) ((satI Y v.1).map (·⁻¹))
theorem ord_one (hP : RankinSelbergTheory.Part) (S : Finset (AutomorphicTensorProduct.Pl k)) (a b : CF k) (ua : a.f.Unitary) (ub : b.f.Unitary)
    (sa : ∀ v ∉ S, (a.f.loc v).Sph) (sb : ∀ v ∉ S, (b.f.loc v).Sph) :
    Ord (fun v : {v // v ∉ S} => SymplecticTransfer.qv v.1) (rt S {a} {b}) (if a = b then 1 else 0) := by
  choose! α h1 h2 using fun v hv => sat_ex a (sa v hv)
  choose! β g1 g2 using fun v hv => sat_ex b (sb v hv)
  obtain ⟨γ, c1, c2⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual (π := b.f) (S := S) g1
  obtain ⟨h, a1, a2, a3⟩ := UnitarityOfLifts.partOrd hP a.f (UnitarityOfLifts.D b).f S α γ a.2 b.2 ua ub.dual h1 c1 ((1 : ℝ) : ℂ) (by simp)
  rw [UnitarityOfLifts.poleOrder_one] at a3
  simp only [UnitarityOfLifts.isobaricDual_singleton_iff, UnitarityOfLifts.D_inj, Complex.ofReal_one] at a1 a2 a3
  refine ⟨h, a1, a2, fun s hs => ?_⟩
  convert a3 s hs using 2 with v
  rw [← UnitarityOfLifts.eval_tens, c2 _ v.2, UnitarityOfLifts.eval_eulerPoly, eu, rt]
  simp [satI, h2 _ v.2, g2 _ v.2, ms, Function.comp_def]
theorem ord_pair (hP : RankinSelbergTheory.Part) (S : Finset (AutomorphicTensorProduct.Pl k)) (X Y : Isob k) (uX : AutomorphicTensorProduct.Unit X) (uY : AutomorphicTensorProduct.Unit Y)
    (sX : ∀ v ∉ S, SphI X v) (sY : ∀ v ∉ S, SphI Y v) :
    Ord (fun v : {v // v ∉ S} => SymplecticTransfer.qv v.1) (rt S X Y) (ipI X Y) := by
  induction X using Multiset.induction_on with
  | empty => convert Ord.zero _ using 2 <;> simp [rt, satI, tens, ipI]
  | cons a X ih =>
    have ma := Multiset.mem_cons_self a X
    have A : Ord (fun v : {v // v ∉ S} => SymplecticTransfer.qv v.1) (rt S {a} Y) (Y.count a) := by
      clear ih
      induction Y using Multiset.induction_on with
      | empty => convert Ord.zero _ using 2 <;> simp [rt, satI, tens]
      | cons b Y ih =>
        have mb := Multiset.mem_cons_self b Y
        convert (ih (fun c m => uY c (Multiset.mem_cons_of_mem m)) fun v hv c m => sY v hv c
          (Multiset.mem_cons_of_mem m)).add (ord_one hP S a b (uX a ma) (uY b mb) (fun v hv => sX v hv a ma)
            fun v hv => sY v hv b mb) using 2
        · simp [rt, satI, tens, Multiset.bind_add, add_comm]
        · rw [Multiset.count_cons]
    convert A.add (ih (fun c m => uX c (Multiset.mem_cons_of_mem m)) fun v hv c m => sX v hv c
      (Multiset.mem_cons_of_mem m)) using 2
    · simp [rt, satI, tens]
    · simp [ipI]
theorem card_sat {X : Isob k} {v : AutomorphicTensorProduct.Pl k} (s : SphI X v) : (satI X v).card = rank X := by
  rw [satI, Multiset.card_bind, rank]
  congr 1
  refine Multiset.map_congr rfl fun a m => ?_
  obtain ⟨α, -, e⟩ := sat_ex a (s a m)
  simp [e]
theorem card_roots_and_norm_le_one {S : Finset (AutomorphicTensorProduct.Pl k)} {X Y : Isob k} {v : {v // v ∉ S}} (x : CMBaseChange.Tp X v.1) (y : CMBaseChange.Tp Y v.1) :
    (rt S X Y v).card = rank X * rank Y ∧ ∀ a ∈ rt S X Y v, ‖a‖ ≤ 1 := by
  refine ⟨by simp [rt, tens, Multiset.card_bind, card_sat x.1, card_sat y.1], fun a m => ?_⟩
  simp only [rt, tens, Multiset.mem_bind, Multiset.mem_map] at m
  obtain ⟨s, hs, _, ⟨t, ht, rfl⟩, rfl⟩ := m
  simp [x.2 s hs, y.2 t ht]
theorem isobaricInner_le_of_trace_eq (hP : RankinSelbergTheory.Part) {X X' Y : Isob k} (uX : AutomorphicTensorProduct.Unit X) (uX' : AutomorphicTensorProduct.Unit X') (uY : AutomorphicTensorProduct.Unit Y) (tX : CMBaseChange.IsTemperedAlmostEverywhere₃ X)
    (tX' : CMBaseChange.IsTemperedAlmostEverywhere₃ X') (tY : CMBaseChange.IsTemperedAlmostEverywhere₃ Y) (h : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, (satI X v).sum = (satI X' v).sum ∨
      (SymplecticTransfer.qv v)⁻¹ ≤ (placeResidueChar₂ v : ℝ) ^ (-(2 : ℝ))) : ipI X Y ≤ ipI X' Y := by
  obtain ⟨S, H⟩ : ∃ S : Finset (AutomorphicTensorProduct.Pl k), ∀ v ∉ S, ((CMBaseChange.Tp X v ∧ CMBaseChange.Tp X' v) ∧ CMBaseChange.Tp Y v) ∧
      ((satI X v).sum = (satI X' v).sum ∨ (SymplecticTransfer.qv v)⁻¹ ≤ (placeResidueChar₂ v : ℝ) ^ (-(2 : ℝ))) := by
    have fin := eventually_cofinite.1 (((tX.and tX').and tY).and h)
    exact ⟨fin.toFinset, fun v hv => not_not.1 (mt fin.mem_toFinset.2 hv)⟩
  have p0 : ∀ v : AutomorphicTensorProduct.Pl k, (2 : ℝ) ≤ placeResidueChar₂ v := fun v => by exact_mod_cast (UnitaryConverseTheorem.UnitaryConverseAssembly.residueChar_prime₂ v).two_le
  refine ord_le (q := fun v : {v // v ∉ S} => SymplecticTransfer.qv v.1) (c := rt S X Y) (c' := rt S X' Y) (n := (rank X + rank X') * rank Y)
    (d := fun v => (placeResidueChar₂ v.1 : ℝ) ^ (-(2 : ℝ)))
    (fun v => (p0 v.1).trans (UnitaryConverseTheorem.UnitaryConverseAssembly.residueChar_le_qv _)) ((UnitaryConverseTheorem.UnitaryConverseAssembly.summable_residueChar_rpow_neg (E := k) one_lt_two).subtype {v | v ∉ S}) (fun v => ?_) (fun v => ?_)
    (fun v => ?_) (fun v => (H _ v.2).2.imp (fun e => ?_) id)
    (ord_pair hP _ X Y uX uY (fun v hv => (H v hv).1.1.1.1) fun v hv => (H v hv).1.2.1)
    (ord_pair hP _ X' Y uX' uY (fun v hv => (H v hv).1.1.2.1) fun v hv => (H v hv).1.2.1)
  · have := card_roots_and_norm_le_one (H _ v.2).1.1.1 (H _ v.2).1.2
    exact ⟨this.1.trans_le (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)), this.2⟩
  · have := card_roots_and_norm_le_one (H _ v.2).1.1.2 (H _ v.2).1.2
    exact ⟨this.1.trans_le (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), this.2⟩
  · have := p0 v.1
    have := UnitaryConverseTheorem.UnitaryConverseAssembly.residueChar_le_qv v.1
    rw [Real.rpow_neg (by linarith), Real.rpow_two, ← inv_pow]
    gcongr
    exact inv_nonneg.2 (by linarith)
  · simp only [rt, tens, Multiset.sum_bind, Multiset.map_map, Function.comp_def, Multiset.sum_map_mul_left,
      Multiset.sum_map_mul_right, Multiset.map_id', e]
end TotallyRealModularity.LocalEulerFactors
namespace TotallyRealModularity
theorem trEq (h : RankinSelbergTheory.Part) : TrEq := by
  intro k _ A B uA uB tA tB hs
  have e := LocalEulerFactors.eventually_or_of_almostAllDegreeOnePlaces (Q := fun v => (AutomorphicTensorProduct.satI A v).sum = (AutomorphicTensorProduct.satI B v).sum) hs
  have e' := e.mono fun _ a => a.imp Eq.symm id
  exact BaseChangeAndInduction.UnitarityOfLifts.eq_of_isobaricInner A B
    (by rw [BaseChangeAndInduction.UnitarityOfLifts.isobaricInner_symm A B]; exact le_antisymm (LocalEulerFactors.isobaricInner_le_of_trace_eq h uA uB uA tA tB tA e) (LocalEulerFactors.isobaricInner_le_of_trace_eq h uB uA uA tB tA tA e'))
    (le_antisymm (LocalEulerFactors.isobaricInner_le_of_trace_eq h uB uA uB tB tA tB e') (LocalEulerFactors.isobaricInner_le_of_trace_eq h uA uB uB tA tB tB e))
end TotallyRealModularity
end
end
section
open NumberField Filter Matrix
open scoped Classical
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace QuaternionJacquetLanglands
theorem bd_of (B : WeightTwoTotallyRealBaseChangeCuspidal) (gj : QuaternionToGL2Transfer) (ji : GL2ToQuaternionTransfer) : QuaternionBaseChange := by
  intro F K _ _ _ _ h Q Q' hF σ hσ hn
  obtain ⟨π, hπ⟩ := gj F Q hF σ hσ hn
  obtain ⟨π', hπ', hR, -⟩ := B F K h π hπ.1
  have hK : 1 < Module.finrank ℚ K := lt_of_lt_of_le hF (IntermediateField.finrank_le_of_le_right h)
  obtain ⟨σ', c', n', j'⟩ := ji K Q' hK π' hπ'
  exact ⟨σ', π, π', c', n', hπ, j', hR⟩
namespace TransferUniquenessTwist
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {v : Pl F}
theorem c01 : (0 : Fin 2) ⋖ 1 := ⟨by decide, fun c h1 h2 => by fin_cases c <;> simp at h1 h2⟩
theorem ng (ρ : Rp (GLv (Fin 2) v)) (ψ : AddChar (Fv F v) Circle) (hψ : ψ ≠ 1)
    (hf : ∀ u : GLv (Fin 2) v, u.val.det = 1 → ∀ y, ρ.π u y = y) : ¬ AutomorphicRepresentationsGL.Generic ρ ψ := by
  rintro ⟨W, ⟨Λ, hΛ, y0, rfl⟩, hW⟩
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 1 := by
    by_contra! c
    exact hψ (DFunLike.ext _ _ fun a => by rw [c a, AddChar.one_apply])
  let u : GLv (Fin 2) v := ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  have hu : SymplecticTransfer.UniT u := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [u]
  have hs : SymplecticTransfer.supA u.val = x := by
    have n00 : ¬ (0 : Fin 2) ⋖ 0 := fun h => lt_irrefl _ h.lt
    have n10 : ¬ (1 : Fin 2) ⋖ 0 := fun h => absurd h.lt (by decide)
    have n11 : ¬ (1 : Fin 2) ⋖ 1 := fun h => lt_irrefl _ h.lt
    simp only [SymplecticTransfer.supA, Fin.sum_univ_two]
    rw [if_neg n00, if_pos c01, if_neg n10, if_neg n11]
    simp [u]
  have hd : u.val.det = 1 := by simp [u, Matrix.det_fin_two]
  have z : ∀ y, Λ y = 0 := fun y => by
    have e := hΛ u hu y
    rw [hf u hd y, hs] at e
    have : ((ψ x : ℂ) - 1) * Λ y = 0 := by rw [sub_mul, ← e]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (Circle.ext (by simpa using sub_eq_zero.1 h)) hx
    · exact h
  exact hW (funext fun g => z _)
theorem det_localEmbedding_eq_one₂ [IsTotallyReal F] (h : GLv (Fin 2) v) (hd : h.val.det = 1) : (localToFiniteAdelicGL2 v h).val.det = 1 := by
  have e := QuaternionJacquetLanglands.OneDimensionalForms.det_localEmbeddingGL2 v h
  have e2 : GeneralLinearGroup.det h = 1 := Units.ext hd
  rw [e2] at e
  have e3 := congrArg Units.val e
  refine e3.trans (AutomorphicRepresentationsGL.ext_ev fun w => ?_)
  show AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd v 1 (1 : Fv F v)) = AutomorphicRepresentationsGL.ev w 1
  by_cases hw : w = v
  · subst hw; simp [AutomorphicRepresentationsGL.ev_update_self]
  · simp [AutomorphicRepresentationsGL.ev_update_ne hw]
theorem not_oneDim_of_jacquetLanglandsTransfer [IsTotallyReal F] (gl : BaseChangeAndInduction.Glob) {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} {π : Cusp F (Fin 2)} (hJ : IsJacquetLanglandsTransfer σ π) : ¬ FactorsThroughDet σ := by
  intro hO
  obtain ⟨v⟩ : Nonempty (Pl F) := inferInstance
  obtain ⟨-, G, P, -⟩ := gl F 2 π v two_pos
  obtain ⟨gd, j, j0, j1, j2⟩ := hJ.2 v
  have inj : LinearMap.ker j = ⊥ := by
    refine (gd.2.2 (LinearMap.ker j) fun g ξ hξ => ?_).resolve_right fun e => j0 (LinearMap.ker_eq_top.1 e)
    rw [LinearMap.mem_ker] at hξ ⊢
    rw [j2, hξ]
    rfl
  refine ng (π.loc v) (AutomorphicTensorProduct.ψv v) P.2 (fun u hu y => ?_) G
  apply LinearMap.ker_eq_bot.1 inj
  rw [j2, hO _ (j1 y) _ (det_localEmbedding_eq_one₂ u hu)]
theorem iso_of_class_eq {x : WeilDeligneTheory.Pt} {ρ ρ' : Rp (GLv (Fin 2) x.v)} (e : LocalHarmonicAnalysis.LinkedSegments.cl ρ = LocalHarmonicAnalysis.LinkedSegments.cl ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  obtain ⟨f, hf⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 e
  exact AutomorphicRepresentationsGL.ZelevinskyClassification.tr (AutomorphicRepresentationsGL.ZelevinskyClassification.sy (AutomorphicRepresentationsGL.ZelevinskyClassification.reidx_perm_iso f _)) hf
end TransferUniquenessTwist
theorem jacquetLanglands_twist_of_inputs (gl : BaseChangeAndInduction.Glob) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gj : QuaternionToGL2Transfer) (m1 : M1) (one : One) (gd : QuaternionFixedVectorGlobalization) : JacquetLanglandsUniqueTwist := by
  intro F _ _ Q hF σ π hσ hJ
  have hn : ¬ FactorsThroughDet σ := TransferUniquenessTwist.not_oneDim_of_jacquetLanglandsTransfer gl hJ
  have L : ∀ (τ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)) (hτ : Const Q.Γ τ) (π₁ π₂ : Cusp F (Fin 2)) v, Loc τ v (π₁.loc v) →
      Loc τ v (π₂.loc v) → AutomorphicRepresentationsGL.IsIsomorphicRep (π₁.loc v) (π₂.loc v) := fun τ hτ π₁ π₂ v a b =>
    (((gd F Q τ hτ).2.1 v _ a).2.2.2.1 _).1 b |>.2
  refine ⟨hn, fun π' hJ' => UnitaryBaseChange.UQ.strong_multiplicity_one₂ sm two_pos hJ'.1.1 hJ.1.1 (Eventually.of_forall fun v =>
    Or.inl (L σ hσ π' π v (hJ'.2 v) (hJ.2 v))), fun σ' hσ' hJ' => (m1 F Q hF σ σ' hσ hσ' hn
      (Eventually.of_forall fun v => ⟨π.loc v, hJ.2 v, hJ'.2 v⟩)).symm, fun μ hμ => ?_⟩
  obtain ⟨c1, o1, l1⟩ := ((one F Q).2.2 σ hσ).2.2 μ hμ
  obtain ⟨π₁, hJ₁⟩ := gj F Q hF (tw μ σ) c1 fun h => hn (o1.1 h)
  have uh := BaseChangeAndInduction.QuadraticCharacterInduction.isUnitaryHeckeCharacter_of_isOfFinOrder ((one F Q).1 μ hμ).1
  obtain ⟨v0⟩ : Nonempty (Pl F) := inferInstance
  have ut := ((gl F 2 π v0 two_pos).2.2.2.2.2.2.2.1 μ).2 uh hJ.1.1
  have e : π.tw μ = π₁ := UnitaryBaseChange.UQ.strong_multiplicity_one₂ sm two_pos ut hJ₁.1.1 (Eventually.of_forall fun v => Or.inl ?_)
  · rw [e]; exact hJ₁
  have a := l1 v _ (hJ.2 v)
  have b : AutomorphicRepresentationsGL.IsIsomorphicRep _ (π₁.loc v) := (((gd F Q _ c1).2.1 v _ a).2.2.2.1 _).1 (hJ₁.2 v) |>.2
  have c : AutomorphicTensorProduct.localComponentClass (π.tw μ) v = LocalHarmonicAnalysis.LinkedSegments.cl (AutomorphicRepresentationsGL.twC (π.loc v) ((μ.loc v).comp GeneralLinearGroup.det)) :=
    ((gl F 2 π v two_pos).2.2.2.2.2.2.2.1 μ).1.trans (BaseChangeAndInduction.tw_cl _ _)
  exact UnitaryBaseChange.UQ.repIso_trans₅ (TransferUniquenessTwist.iso_of_class_eq c) b
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField Classical Matrix
open NumberField IsDedekindDomain Filter Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement
open UnitarySimilitudeShimura (SplitE Far qw KOs)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A
variable {l : ℕ} [Fact l.Prime]

lemma hp_prod (ι : Ql l ≃+* ℂ) (q : ℕ) (t : ℕ → Ol l) (v : Fin 2 → ℂ) (h0 : t 0 = 1)
    (h1 : ι (t 1) = v 0 + v 1) (h2 : (q : ℂ) * ι (t 2) = v 0 * v 1) :
    UnitarySimilitudeShimura.hpoly 2 q (fun i => ι (t i)) = ∏ a, (X - Polynomial.C (v a)) := by
  simp only [UnitarySimilitudeShimura.hpoly, Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_two, h0, h1]
  simp only [← C_mul_X_pow_eq_monomial]
  have e : (Polynomial.C (v 0) * Polynomial.C (v 1) : ℂ[X]) = Polynomial.C ((q : ℂ) * ι (t 2)) := by
    rw [h2, Polynomial.C_mul]
  norm_num
  simp only [Polynomial.C_mul, map_natCast] at *
  linear_combination -e

lemma mem_cPl {K : Fld} [NumberField K] [IsCMField K] {s : Pl K} {p : ℕ} (h : (p : 𝓞 K) ∈ s.asIdeal) :
    (p : 𝓞 K) ∈ (conjPlace K s).asIdeal := by
  show (IsCMField.ringOfIntegersComplexConj K) (p : 𝓞 K) ∈ s.asIdeal
  rwa [map_natCast]

section
variable {K E₀ : Fld} [NumberField K] [IsCMField K] (R : Finset (Pl K))

def sub : Pl K × ℕ → MvPolynomial {p : Pl K × Fin 2 // p.1 ∉ R ∧ SplitE E₀ p.1} (Ol l) := fun p =>
  if h : p.1 ∉ R ∧ SplitE E₀ p.1 then
    if p.2 = 0 then 1 else if p.2 = 1 then MvPolynomial.X ⟨(p.1, 0), h⟩ else MvPolynomial.X ⟨(p.1, 1), h⟩
  else 0

def ex (a : Pl K × Fin 2 → Ol l) : Pl K × ℕ → Ol l := fun p =>
  MvPolynomial.eval (fun q : {p : Pl K × Fin 2 // p.1 ∉ R ∧ SplitE E₀ p.1} => a q.1) (sub (E₀ := E₀) R p)

variable {R} {a : Pl K × Fin 2 → Ol l} {w : Pl K}

lemma ex0 (hw : w ∉ R) (hs : SplitE E₀ w) : ex (E₀ := E₀) R a (w, 0) = 1 := by
  simp [ex, sub, hw, hs]
lemma ex1 (hw : w ∉ R) (hs : SplitE E₀ w) : ex (E₀ := E₀) R a (w, 1) = a (w, 0) := by
  simp [ex, sub, hw, hs]
lemma ex2 (hw : w ∉ R) (hs : SplitE E₀ w) : ex (E₀ := E₀) R a (w, 2) = a (w, 1) := by
  simp [ex, sub, hw, hs]

lemma ex_eval (Q : MvPolynomial (Pl K × ℕ) (Ol l)) : MvPolynomial.eval (ex (E₀ := E₀) R a) Q =
    MvPolynomial.eval (fun q : {p : Pl K × Fin 2 // p.1 ∉ R ∧ SplitE E₀ p.1} => a q.1)
      (MvPolynomial.bind₁ (sub (E₀ := E₀) R) Q) :=
  (MvPolynomial.eval₂Hom_bind₁ _ _ _ _).symm
end

lemma hp_ex (d : CMQuaternionData) (ι : Ql l ≃+* ℂ) {R : Finset (Pl d.K)} {β : Pl d.K → Fin 2 → ℂ}
    {c : Pl d.K × Fin 2 → Ol l} (h : Vals d ι R β c) {w : Pl d.K} (hw : w ∉ R) (hs : SplitE d.E₀ w) :
    UnitarySimilitudeShimura.hpoly 2 (qw w) (fun i => ι (ex (E₀ := d.E₀) R c (w, i))) = ∏ a, (X - Polynomial.C (β w a)) :=
  hp_prod ι _ _ _ (ex0 hw hs) (by rw [ex1 hw hs]; exact (h w hw hs).1)
    (by rw [ex2 hw hs]; exact (h w hw hs).2)

theorem gu0 : UnitarySimilitudeShimura.Lim → AllAdelicUnitaryGroupFacts → SatakeRatioForcesDetOneInvariance → EigenvalueIntegrality₂ → SupercuspidalCongruence₂ → GaloisRepSupercuspidalPlace → EigenformGaloisRepresentation := by
  intro _ kit gl it fs g1 d l _ ι U f α hE hD ⟨s, hs, hls⟩
  have K := kit d
  have hfin := Filter.eventually_cofinite.1 (K.good U hE.oc)
  obtain ⟨i, hi, -⟩ := K.inc s (UnitarySimilitudeShimura.Cg.splitE_ne hs)
  set R : Finset (Pl d.K) := hfin.toFinset ∪ {s, conjPlace d.K s} with hR
  have hO : Out d U R := fun w hw i' hsw hi' => by
    by_contra hn
    exact hw (Finset.mem_union_left _ (hfin.mem_toFinset.2 fun h => hn (h i' (UnitarySimilitudeShimura.Cg.splitE_ne hsw) hi')))
  obtain ⟨a, hV, M, fM, hM⟩ := it d l ι U f α R K hE hO
  have hfs := fun m => fs d l ι U f α R a s i m K hE hO hV hs hi hls (by simp [hR]) (by simp [hR])
  choose U' J fJ x g β hO' hC hj using hfs
  have hC' : ∀ m, ∃ b : J m → Pl d.K × Fin 2 → Ol l, (∀ j, Vals d ι R (β m j) (b j)) ∧
      ∀ Q : MvPolynomial {p : Pl d.K × Fin 2 // p.1 ∉ R ∧ SplitE d.E₀ p.1} (Ol l),
        (∀ j, MvPolynomial.eval (fun p => b j p.1) Q = 0) →
        (l : Ol l) ^ m ∣ MvPolynomial.eval (fun p => a p.1) Q := hC
  choose b hbV hbQ using hC'
  have hr : ∀ m j, ∃ r : Rep 2 (Ol l), d.IsAttachedAtGoodPlaces ι (U' m) (β m j) (Far {s}) r := fun m j => by
    obtain ⟨c1, c2, c3, c4, σ, c5, c6, c7⟩ := hj m j
    obtain ⟨r, h, -⟩ := g1 d l ι (x m j) s i σ (U' m) (g m j) (β m j) c1 hs hi c5 c6 c7 c2 c3
      (gl d _ _ _ K c3 c4)
    exact ⟨r, h⟩
  choose r hr using hr
  let Good : Pl d.K → Ideal Zb → Prop := fun w P => w ∉ R ∧ SplitE d.E₀ w ∧ Far {s} w ∧ (l : Zb) ∉ P
  have hd : (Gal d.K : Set G) ⊆ closure {g | ∃ (w : Pl d.K) (v : UnitarySimilitudeShimura.Over d.K w) (φ : G), Good w v.P ∧
      IsFrob d.K v.P φ ∧ g = φ⁻¹} := by
    obtain ⟨B', hB'⟩ := UnitarySimilitudeShimura.Cg.good_of d.base {s} (by simp) R l
    refine (UnitarySimilitudeShimura.Cg.dense_set (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) B').trans (closure_mono ?_)
    rintro g ⟨P, hP, o, dec, φ, hφ, rfl⟩
    exact ⟨_, ⟨P, hP, rfl⟩, φ, hB' P hP o dec, hφ, rfl⟩
  have hf : ∀ m j (w : Pl d.K) (v : UnitarySimilitudeShimura.Over d.K w), Good w v.P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι d.K v.P (r m j)
      (UnitarySimilitudeShimura.hpoly 2 (qw w) fun i => ι (ex (E₀ := d.E₀) R (b m j) (w, i))) := by
    rintro m j w v ⟨x1, x2, x3, x4⟩
    obtain ⟨i', hi', -⟩ := K.inc w (UnitarySimilitudeShimura.Cg.splitE_ne x2)
    rw [hp_ex d ι (hbV m j) x1 x2]
    exact (hr m j).2.2 w i' v x2 (hO' m w x1 i' x2 hi') x3 x4
  have hc : ∀ m Q, (∀ j, MvPolynomial.eval (ex (E₀ := d.E₀) R (b m j)) Q = 0) →
      (l : Ol l) ^ m ∣ MvPolynomial.eval (ex (E₀ := d.E₀) R a) Q := fun m Q hQ => by
    rw [ex_eval]
    exact hbQ m _ fun j => by rw [← ex_eval]; exact hQ j
  obtain ⟨E', fE, hE'⟩ := UnitarySimilitudeShimura.Cg.fin_E ι M fM
  have hEE : ∀ (w : Pl d.K) (v : UnitarySimilitudeShimura.Over d.K w), Good w v.P →
      ((ex (E₀ := d.E₀) R a (w, 1) : Ol l) : Ql l) ∈ E' := by
    rintro w v ⟨x1, x2, -, -⟩
    rw [ex1 x1 x2]
    exact hE' _ (hM w x1 x2 0)
  have := fJ
  obtain ⟨Rr, h1, h2, -, h4⟩ := UnitarySimilitudeShimura.Cg.lim_app (N := 2) ι (by norm_num) Good (ex (E₀ := d.E₀) R a) J
    (fun m j => ex (E₀ := d.E₀) R (b m j)) r hd (fun m j => (hr m j).1) hf hc E' fE hEE
  refine ⟨Rr, h1, h2, fun w i' v hsw hAt _ hl => ?_⟩
  have hlw : (l : 𝓞 d.K) ∉ w.asIdeal := fun h => hl ((UnitarySimilitudeShimura.Cg.nat_over v l).1 h)
  have hw : w ∉ R := fun hmem => by
    rcases Finset.mem_union.1 hmem with h | h
    · refine hfin.mem_toFinset.1 h fun i'' _ hi'' => ?_
      obtain ⟨i0, -, -, -, -, u, -⟩ := K.inc w (UnitarySimilitudeShimura.Cg.splitE_ne hsw)
      rw [u i'' hi'', ← u i' hAt.1]
      exact hAt
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact hlw hls
      · rw [Finset.mem_singleton.1 h] at hlw
        exact hlw (mem_cPl hls)
  have far : Far {s} w := ⟨s, by simp, fun p hp hpw hps => by
    rw [UnitarySimilitudeShimura.FromSplitPrimes.prime_uniq hp Fact.out hps hls] at hpw
    exact hlw hpw⟩
  have := h4 w v ⟨hw, hsw, far, hl⟩
  rwa [hp_ex d ι hV hw hsw] at this
end HilbertGaloisRepresentation.A
end
end
section
open scoped Classical NumberField
open IsDedekindDomain NumberField Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement Filter
open AutomorphicComparison (Rp GLv)
open QuaternionJacquetLanglands (U2 FormsOfLevel₃ FormsOfOpenLevel Has IsIsotypic₂ IsSplitPlaceEmbedding pw IntegralUnitaryLevel LocalUnitarySubgroup Const Pair FactorsThroughDet Res IsSplitPlaceComponent)
open UnitarySimilitudeShimura (GLw KOs HeckeIndicator₂ EigV hk qw hpoly SplitE subgroupFixedVectors Over)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.SplitPlaceHeckeParameters
open HilbertGaloisRepresentation.A
variable {d : CMQuaternionData} {l : ℕ} [Fact l.Prime] {σ : Submodule ℂ (QuaternionJacquetLanglands.FiniteAdelicGL2 d.F → ℂ)} {χ : AutomorphicRepresentationsGL.Hecke d.K}

theorem spl {w : Pl d.K} (h : SplitE d.E₀ w) : conjPlace d.K w ≠ w := fun e => by
  obtain ⟨x, h1, -, h2⟩ := h
  rw [e] at h2
  exact h2 h1

theorem pc (hR : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) (c : Const d.Q.Γ σ) (p : Pair σ χ) : d.IsIsotypicPiece (Res d.C σ χ) := by
  obtain ⟨-, -, -, -, hSF, -, hst, -, hsp, -⟩ := hR d.F d.K d.C d.Q (UnitaryGroupElements.coe d) d.two σ χ c p
  refine ⟨hSF, hst, fun w i hw hi => ?_⟩
  obtain ⟨⟨τ, hτ⟩, H⟩ := hsp w hw
  obtain ⟨g, h1, h2⟩ := H τ i hτ hi
  exact ⟨τ, g, h1, h2⟩

def IsSplitHeckeParameter (x : Submodule ℂ (d.Γ → ℂ)) (α : Pl d.K → Fin 2 → ℂ) : Prop := ∀ w i, conjPlace d.K w ≠ w → IsSplitPlaceEmbedding d.C w i →
  ∀ f ∈ x, f ∈ subgroupFixedVectors (KOs w 2) (d.ρ i) → EigV w 2 (d.ρ i) f (α w)

theorem par_ex (kit : AdelicUnitaryGroupFacts d) {x : Submodule ℂ (d.Γ → ℂ)} (hx : d.IsIsotypicPiece x) : ∃ α, IsSplitHeckeParameter x α := by
  have : ∀ w : Pl d.K, ∃ a : Fin 2 → ℂ, ∀ i, conjPlace d.K w ≠ w → IsSplitPlaceEmbedding d.C w i → ∀ f ∈ x,
      f ∈ subgroupFixedVectors (KOs w 2) (d.ρ i) → EigV w 2 (d.ρ i) f a := fun w => by
    by_cases hw : conjPlace d.K w ≠ w
    · obtain ⟨i, hi, -, -, -, u, -⟩ := kit.inc w hw
      obtain ⟨a, ha⟩ := kit.scal x w i hx hw hi
      exact ⟨a, fun i' _ hi' f hf hf' => by obtain rfl := u i' hi'; exact ha f hf hf'⟩
    · exact ⟨0, fun _ h => absurd h hw⟩
  choose α hα using this
  exact ⟨α, fun w i => hα w i⟩

variable {x : Submodule ℂ (d.Γ → ℂ)} {α : Pl d.K → Fin 2 → ℂ} {U U' : Subgroup d.Γ} {f f' : d.Γ → ℂ}

theorem fix_of {w : Pl d.K} {i : GLw w 2 →* d.Γ} (h : f ∈ FormsOfLevel₃ d.Δ ℂ U) (hA : d.At U i (KOs w 2)) :
    f ∈ subgroupFixedVectors (KOs w 2) (d.ρ i) :=
  (Representation.mem_invariants _ f).2 fun k => funext fun y => h.2 _ (hA.2.2 k.1 k.2) y

theorem eigenvector_of_isSplitHeckeParameter (hα : IsSplitHeckeParameter x α) (oc : d.IsOpenCompactLevel U) (hf : f ∈ FormsOfLevel₃ d.Δ ℂ U) (hx : f ∈ x) (h0 : f ≠ 0) : d.IsHeckeEigenform U f α :=
  ⟨oc, hf, h0, fun w i hs hA => hα w i (spl hs) hA.1 f hx (fix_of hf hA)⟩

theorem s_ex (hl : d.SplitsInQuadraticField l) : ∃ s : Pl d.K, SplitE d.E₀ s ∧ (l : 𝓞 d.K) ∈ s.asIdeal := by
  obtain ⟨P, hP, h⟩ := TotallyRealFunctoriality.V4.ex_P (Fact.out : l.Prime)
  refine ⟨d.placeUnder₈ P hP, UnitarySimilitudeShimura.FromSplitPrimes.split_of_dec d.base.iq d.base.le hP (hl P hP h), ?_⟩
  rw [CMQuaternionData.placeUnder₈, ← (PolarisedDeformation.pt d.K P hP).ov]
  exact CharactersWithLocalConditions.nat_mem_under _ P _ |>.2 h

theorem iso_of (kit : AdelicUnitaryGroupFacts d) {ι : Ql l ≃+* ℂ} (oc : d.IsOpenCompactLevel U) (oc' : d.IsOpenCompactLevel U') {r r' : Rep 2 (Ol l)}
    (A : d.IsAttachedAtGoodPlaces ι U α (fun _ => True) r) (A' : d.IsAttachedAtGoodPlaces ι U' α (fun _ => True) r') : Iso (Gal d.K) (gen r) (gen r') := by
  have e := (kit.good U oc).and (kit.good U' oc')
  rw [Filter.Eventually, Filter.mem_cofinite] at e
  refine UnitarySimilitudeShimura.E.eIso d.K d.E₀ 2 l ι r r' d.base A.1 A'.1 A.2.1 A'.2.1 ⟨e.toFinset, fun w hw hs v hl => ?_⟩
  obtain ⟨g1, g2⟩ := not_not.1 fun h => hw (e.mem_toFinset.2 h)
  obtain ⟨i, hi, -⟩ := kit.inc w (spl hs)
  exact ⟨_, A.2.2 w i v hs (g1 i (spl hs) hi) trivial hl, A'.2.2 w i v hs (g2 i (spl hs) hi) trivial hl⟩

theorem hs_eq {P : Ideal Zb} {hP : P.IsMaximal} {τ : Rp (GLv (Fin 2) (d.placeUnder₈ P hP))} {a : Fin 2 → ℂ}
    (h : Finset.univ.val.map a = (AutomorphicTensorProduct.sat τ).map fun z : ℂ => ((√(qw (d.placeUnder₈ P hP)) : ℝ) : ℂ) * z) :
    ∏ i, (X - C (a i)) = d.hs τ := by
  have q : GaloisComparison.qq d.K P = qw (d.placeUnder₈ P hP) :=
    congrArg (fun I : Ideal (𝓞 d.K) => Nat.card (𝓞 d.K ⧸ I)) (PolarisedDeformation.pt d.K P hP).ov
  have e : ∏ i, (X - C (a i)) = ((Finset.univ.val.map a).map fun t => X - C t).prod := by
    rw [Multiset.map_map]; rfl
  rw [e, h, Multiset.map_map, CMQuaternionData.hs, q]
  rfl

theorem frob_at (hR : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) (kit : AdelicUnitaryGroupFacts d) (hnd : NotDet) (gu : EigenformGaloisRepresentation) (ES : EigSat) (c : Const d.Q.Γ σ)
    (p : Pair σ χ) (nd : ¬ FactorsThroughDet σ) (hl : d.SplitsInQuadraticField l) (ι : Ql l ≃+* ℂ) (hα : IsSplitHeckeParameter (Res d.C σ χ) α) (oc₀ : d.IsOpenCompactLevel U')
    {r₀ : Rep 2 (Ol l)} (A₀ : d.IsAttachedAtGoodPlaces ι U' α (fun _ => True) r₀) {P : Ideal Zb} {hP : P.IsMaximal} (hlP : (l : Zb) ∉ P)
    (hD : Dec P ≤ Gal d.E₀) {τ} (hτ : IsSplitPlaceComponent d.F σ χ (d.placeUnder₈ P hP) τ) (hs : τ.Sph) : PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι d.K P r₀ (d.hs τ) := by
  have hS : SplitE d.E₀ (d.placeUnder₈ P hP) := UnitarySimilitudeShimura.FromSplitPrimes.split_of_dec d.base.iq d.base.le hP hD
  have hw := spl hS
  obtain ⟨i, hi, c1, c2, hc, -⟩ := kit.inc _ hw
  obtain ⟨-, -, -, -, hSF, -, -, -, hsp, -⟩ := hR d.F d.K d.C d.Q (UnitaryGroupElements.coe d) d.two σ χ c p
  obtain ⟨good, ⟨j, j0, jm, je⟩, -⟩ := (hsp _ hw).2 τ i hτ hi
  obtain ⟨y, y0, hy⟩ := hs
  have f0 : j y ≠ 0 := fun e => by
    rcases good.2.2 (LinearMap.ker j) (fun g z hz => by
      rw [LinearMap.mem_ker] at hz ⊢
      rw [je, hz]; rfl) with h | h
    · exact y0 ((Submodule.mem_bot ℂ).1 (h ▸ LinearMap.mem_ker.2 e))
    · exact j0 (LinearMap.ker_eq_top.1 h)
  have fx : ∀ k ∈ KOs _ 2, ∀ x, j y (x * i k) = j y x := fun k hk x => by
    have := je k y
    rw [hy k (by rwa [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq] at hk)] at this
    exact (congrFun this x).symm
  obtain ⟨U₁, oc₁, hf₁⟩ := kit.lev _ (hSF (jm y))
  have oc := lvl_isOpenCompact hc hi kit c1 c2 oc₁
  have hf := lvl_sk hc hi hf₁ fx
  have hA := lvl_at hc hi (U₁ := U₁)
  obtain ⟨r, A⟩ := gu d l ι _ _ α (eigenvector_of_isSplitHeckeParameter hα oc hf (jm y) f0) (hnd d σ χ c p nd _ (jm y) f0) (s_ex hl)
  have E := hα _ i hw hi _ (jm y) (fix_of hf hA)
  obtain ⟨-, ems⟩ := ES d.K _ (d.Γ → ℂ) (d.ρ i) τ _ _ good f0
    (Submodule.subset_span ⟨j, fun g z => je g z, y, rfl⟩) E
  have F := A.2.2 _ i ⟨P, hP, (PolarisedDeformation.pt d.K P hP).ov.symm⟩ hS hA trivial hlP
  rw [hs_eq ems] at F
  exact PolarisedDeformation.hu.frobeniusPolynomial_of_iso₂ (iso_of kit oc oc₀ A A₀) F

theorem conjSelfDual₂ (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) (kit : AdelicUnitaryGroupFacts d) (hα : IsSplitHeckeParameter x α) (oc : d.IsOpenCompactLevel U) (hf : f ∈ FormsOfLevel₃ d.Δ ℂ U) (hx : f ∈ x) (f0 : f ≠ 0)
    {ι : Ql l ≃+* ℂ} {r : Rep 2 (Ol l)} (A : d.IsAttachedAtGoodPlaces ι U α (fun _ => True) r) : UnitarySimilitudeShimura.IsConjugateSelfDual d.K r := by
  have e := kit.good U oc
  rw [Filter.Eventually, Filter.mem_cofinite] at e
  refine UnitarySimilitudeShimura.conjSelfDualOfFrobeniusPoly_of_EIso UnitarySimilitudeShimura.E.eIso d.K d.E₀ 2 l ι r d.base A.1 A.2.1
    ⟨e.toFinset ∪ e.toFinset.image (conjPlace d.K), fun w hw hs => ⟨∏ a, (X - C (α w a)), ?_⟩⟩
  have hw1 : w ∉ e.toFinset := fun h => hw (Finset.mem_union_left _ h)
  have hw2 : conjPlace d.K w ∉ e.toFinset := fun h => hw (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨_, h, cPl_cPl w⟩))
  have g1 := not_not.1 fun h => hw1 (e.mem_toFinset.2 h)
  have g2 := not_not.1 fun h => hw2 (e.mem_toFinset.2 h)
  have hn := spl hs
  have hs' : SplitE d.E₀ (conjPlace d.K w) := UnitarySimilitudeShimura.E.splitE_c d.base.iq hs
  have hn' := spl hs'
  obtain ⟨i, hi, -⟩ := kit.inc w hn
  obtain ⟨i', hi', -⟩ := kit.inc _ hn'
  have hA := g1 i hn hi
  have hA' := g2 i' hn' hi'
  have dm := dual_U hS hn hi hi' f0 (hα w i hn hi f hx (fix_of hf hA)) (hα _ i' hn' hi' f hx (fix_of hf hA'))
  refine ⟨fun v hl => A.2.2 w i v hs hA trivial hl, fun v hl => ?_⟩
  have F := A.2.2 _ i' v hs' hA' trivial hl
  have p : ∀ c : Fin 2 → ℂ, ∏ i, (X - C (c i)) = ((Finset.univ.val.map c).map fun t => X - C t).prod :=
    fun c => by rw [Multiset.map_map]; rfl
  have e2 : ∏ a, (X - C (α (conjPlace d.K w) a)) = UnitarySimilitudeShimura.dualHeckePolynomial 2 (qw w) (∏ a, (X - C (α w a))) := by
    rw [UnitarySimilitudeShimura.dualHeckePolynomial, p (α w), Polynomial.roots_multiset_prod_X_sub_C, p, dm, Multiset.map_map, Multiset.map_map]
    simp
  rwa [e2] at F

theorem plus : AutomorphicRepresentationsGL.Plus d.F d.K := by
  refine ⟨inferInstance, .inr d.cm, fun a => ⟨fun h => ⟨d.le h, fun φ => AutomorphicRepresentationsGL.La.real_of d.tr h φ⟩, fun ⟨ha, hr⟩ => ?_⟩⟩
  obtain ⟨c, φ, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have e : c a = a := φ.injective (by rw [hc, hr])
  obtain ⟨b, hb⟩ := UnitaryGroupElements.fix_F (d := d) ⟨a, ha⟩ (Subtype.ext ((AutomorphicRepresentationsGL.La.cc_eq ⟨φ, hc⟩ ⟨a, ha⟩).trans e))
  have : (b : Qb) = a := congrArg Subtype.val hb
  exact this ▸ b.2

theorem pol {r : Rep 2 (Ol l)} (ir : IsRep (Gal d.K) r) (hc : UnitarySimilitudeShimura.IsConjugateSelfDual d.K r) : PolarisedDeformation.Pol d.F d.K (eps l) (gen r) := by
  intro s hs hn g hg
  obtain ⟨c, cx⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have h := plus (d := d)
  have cc : c * c = 1 := AutomorphicRepresentationsGL.La.complexConjugation_sq cx
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right cc
  have m : s * c ∈ Gal d.K := AutomorphicRepresentationsGL.La.P.two h cx hs hn
  have cg : c * g * c⁻¹ ∈ Gal d.K := AutomorphicRepresentationsGL.La.P.nml h (AutomorphicRepresentationsGL.La.P.cx h cx) hg
  have e : s * g * s⁻¹ = (s * c) * (c * g * c⁻¹) * (s * c)⁻¹ := by
    have : (s * c) * (c * g * c) * (c * s⁻¹) = s * (c * c) * g * (c * c) * s⁻¹ := by simp only [mul_assoc]
    rw [_root_.mul_inv_rev, ci, this, cc]
    simp
  have H := UnitarySimilitudeShimura.FromSplitPrimes.hom_gen ir.1
  have t : (gen r (s * g * s⁻¹)).val.trace = (gen r (c * g * c⁻¹)).val.trace := by
    rw [e, H _ (mul_mem m cg) _ (inv_mem m), H _ m _ cg, UnitarySimilitudeShimura.SemisimpleMatrixFamilies.gen_inv ir m, Units.val_mul, Units.val_mul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [t]
  exact UnitarySimilitudeShimura.Cg.trace_conj_of_conjugateSelfDual ir hc cx hg
end HilbertGaloisRepresentation.SplitPlaceHeckeParameters
namespace HilbertGaloisRepresentation.A
theorem eigSat : EigSat := SplitPlaceHeckeParameters.eigSat

theorem g0 : QuaternionJacquetLanglands.RestrictionToUnitaryGroup → AllAdelicUnitaryGroupFacts → NotDet → EigenformGaloisRepresentation → EigSat → AeS → QuaternionJacquetLanglands.UnitaryGroupLatticeProperties → G0 :=
  fun hR K hnd gu ES _ hS d l _ ι σ χ c p nd hl => by
    have kit := K d
    obtain ⟨α, hα⟩ := SplitPlaceHeckeParameters.par_ex kit (SplitPlaceHeckeParameters.pc hR c p)
    obtain ⟨-, -, -, -, hSF, hne, -⟩ := hR d.F d.K d.C d.Q (UnitaryGroupElements.coe d) d.two σ χ c p
    obtain ⟨f, hf, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨U, oc, hfU⟩ := kit.lev f (hSF hf)
    obtain ⟨r, A⟩ := gu d l ι U f α (SplitPlaceHeckeParameters.eigenvector_of_isSplitHeckeParameter hα oc hfU hf f0) (hnd d σ χ c p nd f hf f0) (SplitPlaceHeckeParameters.s_ex hl)
    exact ⟨r, ⟨A.1, A.2.1, fun P hP hlP hD τ hτ hs => SplitPlaceHeckeParameters.frob_at hR kit hnd gu ES c p nd hl ι hα oc A hlP hD hτ hs⟩,
      SplitPlaceHeckeParameters.pol A.1 (SplitPlaceHeckeParameters.conjSelfDual₂ hS kit hα oc hfU hf f0 A)⟩
end HilbertGaloisRepresentation.A
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
namespace PartialLFunctionPoleOrder
variable {K : Type} [Field K] [NumberField K]
theorem sat_uniq (f : Form K) {v : Pl K} {a b : Multiset ℂ} (h : Sat v f.φ a) (h' : Sat v f.φ b) : a = b := by
  obtain ⟨π, -, s, -⟩ := RamanujanSelberg.dnF K f
  rw [← (s v a h).2, (s v b h').2]
theorem norm_sq_satake_lt (π : UC K) (v : Pl K) (hs : sph π v) : ∀ z ∈ sat π v, ‖z‖ ^ 2 < q v := by
  have ae : ∀ᶠ v in cofinite, sph π v :=
    (LocalHarmonicAnalysis.flathAll K π.1.1 π.1.2).unr.mono fun v hv => hv _ (satakeLocalComponentProperties_holds K π.1.1 π.1.2 v).2.1
  have hT := Filter.eventually_cofinite.1 ae
  let α' : Pl K → Fin π.1.1 → ℂ := fun w =>
    if h : sph π w then ((satakeLocalComponentProperties_holds K _ π.1.2 w).2.2.1.1 h).choose else 0
  have sα : RankinSelbergTheory.Sat π.1.2 hT.toFinset α' := fun w hw => by
    have h : sph π w := by simpa using hw
    simp only [α', dif_pos h]
    exact ((satakeLocalComponentProperties_holds K _ π.1.2 w).2.2.1.1 h).choose_spec
  have hv : v ∉ hT.toFinset := by simpa using hs
  have e : sat π v = ms (α' v) := (satakeLocalComponentProperties_holds K _ π.1.2 v).2.2.2 _ (sα v hv)
  intro z hz
  rw [e] at hz
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
  exact (RankinSelbergTheory.Main.js K _ π.1.2 _ α' π.2.1 π.2.2 sα).1 v hv i
theorem sat_lt (f : Form K) {v : Pl K} {a : Multiset ℂ} (h : Sat v f.φ a) : ∀ z ∈ a, ‖z‖ ^ 2 < q v := by
  obtain ⟨π, -, s, -⟩ := RamanujanSelberg.dnF K f
  rw [← (s v a h).2]
  exact norm_sq_satake_lt π v (s v a h).1
end PartialLFunctionPoleOrder
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg CuspFormTheorems
namespace UnitaryStrongMultiplicityOne
variable {F : Type} [Field F] [NumberField F]
theorem neBot : (cofinite : Filter (RamanujanSelberg.Pl F)).NeBot := by
  have : Infinite (AdelicSymplecticBasics.Pl F) := inferInstance
  have : Infinite (RamanujanSelberg.Pl F) := this
  infer_instance
theorem strong_multiplicity_one_unitaryCusp (π π' : AutomorphicRepresentationsGL.UC F) (hn : π.1.1 = π'.1.1)
    (h : ∀ᶠ v in cofinite, RamanujanSelberg.sat π v = RamanujanSelberg.sat π' v) : π = π' := by
  obtain ⟨⟨n, p⟩, n0, u⟩ := π
  obtain ⟨⟨m, p'⟩, n0', u'⟩ := π'
  obtain rfl : n = m := hn
  change ∀ᶠ v in cofinite, satR p v = satR p' v at h
  obtain ⟨e, k⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one F 1 1 (fun _ => n) (fun _ => n) (fun _ => p) (fun _ => p') (fun _ => n0) (fun _ => n0) rfl (by
    filter_upwards [h, (LocalHarmonicAnalysis.flathAll F n p).unr, (LocalHarmonicAnalysis.flathAll F n p').unr] with v e a b
    obtain ⟨-, l, s, t⟩ := satakeLocalComponentProperties_holds F n p v
    obtain ⟨-, l', s', t'⟩ := satakeLocalComponentProperties_holds F n p' v
    obtain ⟨α, q⟩ := s.1 (a _ l)
    obtain ⟨α', q'⟩ := s'.1 (b _ l')
    exact ⟨fun _ => α, fun _ => α', fun _ => q, fun _ => q', by simp only [← t α q, ← t' α' q', e]⟩)
  obtain ⟨_, w⟩ := k 0
  obtain rfl : p = p' := LocalHarmonicAnalysis.multiplicityOne₄ F n _ _ w
  rfl
end UnitaryStrongMultiplicityOne
theorem inf_same {F : Type} [Field F] [NumberField F] {f g f' : Form F} {τ : F →+* ℂ} {l l' : Multiset ℂ}
    (h : Same f g) (hl : HasInfinitesimalCharacter τ g.φ l) (h' : Same f f') (hl' : HasInfinitesimalCharacter τ f'.φ l') : l = l' := by
  have := UnitaryStrongMultiplicityOne.neBot (F := F)
  obtain ⟨π₀, -, s₀, -⟩ := dnF F f
  obtain ⟨π₁, n₁, s₁, i₁, -⟩ := dnF F g
  obtain ⟨π₂, n₂, s₂, i₂, -⟩ := dnF F f'
  have e : ∀ᶠ v in cofinite, RamanujanSelberg.sat π₁ v = RamanujanSelberg.sat π₂ v ∧ ∃ a : Multiset ℂ, a.card = g.n ∧ a.card = f'.n := by
    filter_upwards [h, h'] with v ⟨a, p, q⟩ ⟨a', p', q'⟩
    have : a = a' := (s₀ v a p).2.symm.trans (s₀ v a' p').2
    subst this
    exact ⟨(s₁ v a q).2.trans (s₂ v a q').2.symm, a, q.1, q'.1⟩
  obtain ⟨v, -, a, c, c'⟩ := e.exists
  have hn : π₁.1.1 = π₂.1.1 := by rw [n₁, n₂, ← c, c']
  have := UnitaryStrongMultiplicityOne.strong_multiplicity_one_unitaryCusp π₁ π₂ hn (e.mono fun _ x => x.1)
  subst this
  rw [← i₁ τ l hl, ← i₂ τ l' hl']
theorem ex_full {F : Type} [Field F] [NumberField F] (f : Form F) : ∃ (π : AutomorphicRepresentationsGL.UC F) (f' : Form F), f'.n = f.n ∧
    (∀ v a, Sat v f.φ a → Sat v f'.φ a) ∧ ∀ τ, HasInfinitesimalCharacter τ f'.φ (RamanujanSelberg.inf π τ) := by
  obtain ⟨π, n, s, -⟩ := dnF F f
  obtain ⟨f', n', s', i'⟩ := up F π
  exact ⟨π, f', n'.trans n, fun v a h => by
    obtain ⟨p, e⟩ := s v a h
    rw [← e]; exact s' v p, i'⟩
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace HeckeCentralCharacter
open RamanujanSelberg
section mat
variable {A B : Type} [CommRing A] [CommRing B]
theorem val_scalarDiagonal_two (u : Aˣ) : (blockScalarDiagonal 2 u : GL (Fin 2) A).val = diagonal fun _ => (u : A) := by
  show (diagonal fun a : Fin 2 => if a.val < 2 then (u : A) else 1) = _
  congr 1
  funext a
  simp [a.isLt]
theorem dia_two_mul_comm (u : Aˣ) (g : GL (Fin 2) A) : blockScalarDiagonal 2 u * g = g * blockScalarDiagonal 2 u := by
  apply Units.ext
  have e : (diagonal fun _ : Fin 2 => (u : A)) = (u : A) • (1 : Matrix (Fin 2) (Fin 2) A) := by
    ext a b
    by_cases h : a = b <;> simp [h]
  simp only [Units.val_mul, val_scalarDiagonal_two, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
theorem c_mul (ι : A →ₙ+* B) (u : Aˣ) : (1 + ι ((u : A) - 1)) * (1 + ι (((u⁻¹ : Aˣ) : A) - 1)) = 1 := by
  have e : ((u : A) - 1) + (((u⁻¹ : Aˣ) : A) - 1) + ((u : A) - 1) * (((u⁻¹ : Aˣ) : A) - 1) = 0 := by
    have : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := u.mul_inv
    linear_combination this
  have := congrArg ι e
  rw [map_add, map_add, map_mul, map_zero] at this
  linear_combination this
theorem exists_emb_scalarDiagonal_two_eq (ι : A →ₙ+* B) (u : Aˣ) : ∃ z : Bˣ, emb ι (blockScalarDiagonal 2 u : GL (Fin 2) A) = blockScalarDiagonal 2 z := by
  refine ⟨⟨1 + ι ((u : A) - 1), 1 + ι (((u⁻¹ : Aˣ) : A) - 1), c_mul ι u, by rw [mul_comm]; exact c_mul ι u⟩, ?_⟩
  apply Units.ext
  rw [val_scalarDiagonal_two]
  show 1 + ((blockScalarDiagonal 2 u : GL (Fin 2) A).val - 1).map ι = _
  rw [val_scalarDiagonal_two]
  ext a b
  by_cases h : a = b <;> simp [h]
end mat
variable {F : Type} [Field F] [NumberField F]
theorem q_nonneg (v : Pl F) : 0 ≤ q v := Nat.cast_nonneg _
theorem fin_q (x : ℝ) : {v : Pl F | q v ≤ x}.Finite := by
  have hi : Function.Injective fun v : Pl F => v.asIdeal := fun a b h => HeightOneSpectrum.ext h
  refine ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊x⌋₊).preimage hi.injOn).subset fun v hv => ?_
  exact Nat.le_floor hv
theorem card_top : Tendsto (fun x : ℝ => ({v : Pl F | q v ≤ x}.ncard : ℝ)) atTop atTop := by
  have : Infinite (AdelicSymplecticBasics.Pl F) := inferInstance
  have : Infinite (Pl F) := this
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge b
  obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq (Pl F) N
  filter_upwards [eventually_ge_atTop (∑ v ∈ t, q v)] with x hx
  have sub : (t : Set (Pl F)) ⊆ {v | q v ≤ x} := fun v hv =>
    (Finset.single_le_sum (f := q) (fun w _ => q_nonneg w) hv).trans hx
  have := Set.ncard_le_ncard sub (fin_q x)
  rw [Set.ncard_coe_finset, ht] at this
  exact hN.trans (by exact_mod_cast this)
theorem count_le {Q Q' : Pl F → Prop} {B : Set (Pl F)} (hB : B.Finite) (h : ∀ v, v ∉ B → Q v → Q' v) (x : ℝ) :
    ({v | q v ≤ x ∧ Q v}.ncard : ℝ) ≤ {v | q v ≤ x ∧ Q' v}.ncard + B.ncard := by
  have sub : {v | q v ≤ x ∧ Q v} ⊆ {v | q v ≤ x ∧ Q' v} ∪ B := fun v hv => by
    by_cases b : v ∈ B
    · exact Or.inr b
    · exact Or.inl ⟨hv.1, h v b hv.2⟩
  have f1 : {v | q v ≤ x ∧ Q' v}.Finite := (fin_q x).subset fun v hv => hv.1
  have := (Set.ncard_le_ncard sub (f1.union hB)).trans (Set.ncard_union_le _ _)
  exact_mod_cast this
theorem dens_tr {P P' : Pl F → Prop} {d : ℝ} (h : HasNaturalDensityOfPlaces P' d) (e : ∀ᶠ v in cofinite, P v ↔ P' v) :
    CuspFormTheorems.Density {v | P v} d := by
  have hB : {v | ¬ (P v ↔ P' v)}.Finite := e
  have hz : Tendsto (fun x : ℝ => ({v | q v ≤ x ∧ P v}.ncard : ℝ) / {v : Pl F | q v ≤ x}.ncard -
      ({v | q v ≤ x ∧ P' v}.ncard : ℝ) / {v : Pl F | q v ≤ x}.ncard) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun x => ?_) ((tendsto_const_nhds (x := ({v | ¬ (P v ↔ P' v)}.ncard : ℝ))).div_atTop (card_top (F := F)))
    have a := count_le (Q := P) (Q' := P') hB (fun v b p => (not_not.1 b).1 p) x
    have b := count_le (Q := P') (Q' := P) hB (fun v b p => (not_not.1 b).2 p) x
    rw [← sub_div, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (Nat.cast_nonneg _)
  have h' : Tendsto (fun X : ℝ => ({v | q v ≤ X ∧ P' v}.ncard : ℝ) / {v : Pl F | q v ≤ X}.ncard) atTop (𝓝 d) := h
  have t := h'.add hz
  rw [add_zero] at t
  unfold CuspFormTheorems.Density
  refine t.congr fun x => ?_
  have es : {v ∈ {v | P v} | q v ≤ x} = {v | q v ≤ x ∧ P v} := by
    ext v
    simp [and_comm]
  rw [es]
  ring
theorem sat_const (η : Form F) (e : η.n = 1) (c : ∀ g h, η.φ g = η.φ h) (v : Pl F) : Sat v η.φ {1} := by
  obtain ⟨n, p, φ, u⟩ := η
  obtain rfl : n = 1 := e
  change ∀ g h : G F 1, φ g = φ h at c
  show Sat v φ {1}
  refine ⟨rfl, fun k _ g => c _ _, fun ϖ _ i hi g => ?_⟩
  rw [CuspFormWellDefinedness.hecke1 v _ φ (fun k _ g => c _ _) g, c _ g]
  interval_cases i <;> simp [Multiset.esymm, Multiset.powersetCard_one]
theorem hecke_cen (v : Pl F) (t : GL (Fin 2) (v.adicCompletion F)) (ht : ∀ k, k * t = t * k) (φ : G F 2 → ℂ)
    (h : ∀ k ∈ KO v 2, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g) (g : G F 2) : hecke v t φ g = φ (g * finitePlaceEmbedding v t) := by
  have ho : MulAction.orbit (KO v 2) (t : _ ⧸ KO v 2) = {(t : _ ⧸ KO v 2)} := by
    ext y
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * t : GL (Fin 2) _) : _ ⧸ KO v 2) = t
      rw [ht, QuotientGroup.eq]
      simp
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  unfold hecke
  rw [ho, finsum_mem_singleton]
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (KO v 2) t
  rw [hk, map_mul, ← mul_assoc]
  exact h _ k.2 _
theorem sat_cen (f : Form F) (hn : f.n = 2) (hc : ∀ z g, f.φ (blockScalarDiagonal f.n z * g) = f.φ g) {v : Pl F} {α β : ℂ}
    (hs : Sat v f.φ {α, β}) : α * β = 1 := by
  obtain ⟨n, p, φ, u⟩ := f
  obtain rfl : n = 2 := hn
  change Sat v φ {α, β} at hs
  change ∀ z g, φ (blockScalarDiagonal 2 z * g) = φ g at hc
  obtain ⟨g, hg⟩ := Function.ne_iff.1 u.ne
  have H := hs.2.2 (SymplecticTransfer.unif v) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif 2 le_rfl g
  rw [hecke_cen v _ (fun k => (dia_two_mul_comm _ k).symm) φ hs.2.1 g] at H
  have ez : ∃ z, finitePlaceEmbedding v (blockScalarDiagonal 2 (SymplecticTransfer.unif v) : GL (Fin 2) (v.adicCompletion F)) = blockScalarDiagonal 2 z := exists_emb_scalarDiagonal_two_eq _ _
  obtain ⟨z, e⟩ := ez
  rw [e, ← dia_two_mul_comm, hc] at H
  have e2 : ({α, β} : Multiset ℂ).esymm 2 = α * β := by
    simp [Multiset.esymm, Multiset.insert_eq_cons, Multiset.powersetCard_cons, Multiset.powersetCard_one]
  rw [e2] at H
  simp only [Nat.sub_self, mul_zero, pow_zero, one_mul] at H
  have : (1 - α * β) * φ g = 0 := by linear_combination H
  have hg' : φ g ≠ 0 := hg
  have := (mul_eq_zero.1 this).resolve_right hg'
  linear_combination -this
end HeckeCentralCharacter
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
theorem cuspFormTheorem_of_satoTate_of_symExact (h : SatoTateGL2) (hE : SymExact) : CuspFormTheorems.T8 := by
  rintro F _ _ hF f hn he hD ⟨τ₀, s₀, t₀, hst, hi⟩
  obtain ⟨π, f', n', s', i'⟩ := ex_full f
  have S : CuspFormTheorems.Same f f' := he.mono fun v ⟨a, h⟩ => ⟨a, h, s' v a h⟩
  have back : ∀ᶠ v in cofinite, ∀ a, Sat v f'.φ a → Sat v f.φ a := by
    obtain ⟨π', -, u, -⟩ := dnF F f'
    filter_upwards [he] with v ⟨a, ha⟩ b hb
    have : a = b := (u v a (s' v a ha)).2.symm.trans (u v b hb).2
    exact this ▸ ha
  have n2 : f'.n = 2 := n'.trans hn
  have inf' : ∀ τ s t, CuspFormTheorems.InfOf f τ {s, t} → HasInfinitesimalCharacter τ f'.φ {s, t} := by
    rintro τ s t ⟨g, Sg, Ig⟩
    rw [inf_same Sg Ig S (i' τ)]
    exact i' τ
  have nD : ¬ Dihedral f' := by
    rintro ⟨η, e1, e2, e3⟩
    refine hD ⟨η, e1, ?_, ?_⟩
    · by_contra c
      push_neg at c
      exact e2 (.of_forall fun v => HeckeCentralCharacter.sat_const η e1 c v)
    · filter_upwards [e3, back] with v ⟨a, c, p, r, t⟩ bk
      exact ⟨a, c, bk a p, r, t.symm⟩
  obtain ⟨sc, sa, sf⟩ := h F hF f' n2 (he.mono fun v ⟨a, h⟩ => ⟨a, s' v a h⟩) nD ⟨τ₀, s₀, t₀, inf' _ _ _ hi, hst⟩
  refine ⟨fun k => ?_, fun a b h0 h1 h2 => ?_, fun hc a b h0 h1 h2 => ?_⟩
  · obtain ⟨g, gn, gs, gi⟩ := hE F hF f' n2 sc k
    exact ⟨g, gn, fun v α β p => gs v α β (s' v _ p), fun τ s t p => gi τ s t (inf' τ s t p)⟩
  · have e : (∫ t in a..b, √(4 - t ^ 2) / Real.pi) = ∫ t in a..b, 1 / Real.pi * √(4 - t ^ 2) := by
      congr 1
      funext t
      ring
    rw [e]
    refine HeckeCentralCharacter.dens_tr (sa a b h0 h1 h2) (back.mono fun v bk => ⟨?_, ?_⟩)
    · rintro ⟨α, β, p, r⟩
      exact ⟨α, β, s' v _ p, r⟩
    · rintro ⟨α, β, p, r⟩
      exact ⟨α, β, bk _ p, r⟩
  · have c1 : CenOrd f' 1 := ⟨one_pos, fun j => ⟨fun _ => one_dvd j, fun _ => by
      filter_upwards [he] with v ⟨a', ha⟩
      obtain ⟨α, β, rfl⟩ := Multiset.card_eq_two.1 (ha.1.trans hn)
      exact ⟨α, β, s' v _ ha, by rw [HeckeCentralCharacter.sat_cen f hn hc ha, one_pow]⟩⟩⟩
    have e : (∫ t in a..b, √(4 - t ^ 2) / (2 * Real.pi)) =
        ((1 : ℕ) : ℝ)⁻¹ * ∫ t in a..b, 1 / (2 * Real.pi) * √(4 - t ^ 2) := by
      rw [Nat.cast_one, inv_one, one_mul]
      congr 1
      funext t
      ring
    rw [e]
    refine HeckeCentralCharacter.dens_tr (sf 1 c1 1 (by simp) a b h0 h1 h2) (back.mono fun v bk => ⟨?_, ?_⟩)
    · rintro ⟨α, β, p, t, ht, r⟩
      exact ⟨α, β, s' v _ p, by rw [HeckeCentralCharacter.sat_cen f hn hc p]; simp, t, ht, by rw [r, one_mul]⟩
    · rintro ⟨α, β, p, -, t, ht, r⟩
      exact ⟨α, β, bk _ p, t, ht, by rw [r, one_mul]⟩
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg
namespace CuspidalRepresentationMembership
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open CuspFormSpectralPairing SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath UnitaryTraceComparison.CuspidalHeckePairing GT.Spa
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem claim (π : Cusp K (Fin n)) (ψ : G K n → ℂ) (e : G K n ≃ₜ* GK K n) (hn : 0 < n) (hU : π.Unitary) (he : IsAdelicModelComparison e)
    (hs : ∀ᶠ v in cofinite, Sat v ψ (satR π v)) (hφ : Cb fun g => ψ (e.symm g)) {s : ℂ} (s0 : s.re = 0)
    (hc : ∀ (t : ℝ) g, ψ (e.symm (scA (aI t) * g)) = Complex.exp (s * t) * ψ (e.symm g))
    {μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))} {D} (hμ : μ.IsHaarMeasure) (hD : IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ)
    (cL : MemLp (res1 fun g => ψ (e.symm g)) 2 (μ.restrict D))
    {σ' : Submodule ℂ (AutomorphicRepresentationsGL.G1 K (Fin n) → ℂ)} (hσ : CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D σ') {ψ₀} (m : ψ₀ ∈ σ')
    (ne : ∫ g in D, (res1 fun g => ψ (e.symm g)) g * conj (ψ₀ g) ∂μ ≠ 0) : σ'.map (CuspFormSpectralPairing.upS s) = π.1 := by
  obtain ⟨-, hjF, -, -, -, -⟩ := isoB K n e he
  obtain ⟨φ, hφd⟩ : ∃ φ : GK K n → ℂ, φ = fun g => ψ (e.symm g) := ⟨_, rfl⟩
  rw [← hφd] at hφ cL ne
  have hc' : (fun g => φ (e g)) = ψ := funext fun g => by rw [hφd]; exact congrArg ψ (e.symm_apply_apply g)
  have cen := centralExponent_map_twistedExtension (K := K) hn s σ'
  have hσ' : CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D ((σ'.map (CuspFormSpectralPairing.upS s)).map res1) := (map_restrict_map_twistedExtension s σ').symm ▸ hσ
  let π' : Cusp K (Fin n) := ⟨σ'.map (CuspFormSpectralPairing.upS s), ⟨s, cen⟩, μ, D, hμ, hD, hσ'⟩
  have hPr : PairsWithCuspidal φ π' μ D := ⟨hμ, hD, hσ', s, s0, cen, fun f hf t g => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
    simp only [Pi.smul_apply, smul_eq_mul, hφd, hc]; ring⟩
  obtain ⟨ψ₁, h₁, hne⟩ : ∃ ψ₁ ∈ π'.fin, ipK μ D φ ψ₁ ≠ 0 :=
    fin_ne (K := K) π' cen hμ hD hσ' cL (ψ₀ := CuspFormSpectralPairing.upS s ψ₀) ⟨_, m, rfl⟩ (by rw [CuspFormSpectralPairing.restrict_twistedExtension]; exact ne)
  have hL : ∀ u a, Sat u ψ a → satR π' u = a := by
    obtain ⟨B, hS, hB⟩ := spec2 K n _ π' μ D hn hφ hPr
    have hex : ∃ φ ∈ π'.fin, B _ φ ≠ 0 := ⟨ψ₁, h₁, by rw [hB ψ₁ h₁.1]; exact hne⟩
    refine fun u a ha => ((linkedFormLocalComparison_holds hkL satakeLocalComponentProperties_holds K n ψ π' u ⟨fun v hv => ?_, fun τ l hI => ?_⟩).1 a ha).2
    · have key : ∀ k g, φ (e g * finitePlaceEmbeddingGL v k) = ψ (g * finitePlaceEmbedding v k) := fun k g => by
        rw [← hjF v k, ← map_mul]; exact congrFun hc' _
      have hset : {k | rt (finitePlaceEmbeddingGL v k) φ = φ} = {k | ∀ g, ψ (g * finitePlaceEmbedding v k) = ψ g} := by
        ext k
        constructor
        · intro h g
          exact (key k g).symm.trans ((congrFun h (e g)).trans (congrFun hc' g))
        · intro h
          funext x
          obtain ⟨g, rfl⟩ := e.surjective x
          exact (key k g).trans ((h g).trans (congrFun hc' g).symm)
      obtain ⟨y, hy, hA⟩ := finV K n _ π' B v hS hex (by rw [hset]; exact hv)
      refine ⟨y, hy, fun ι _ c g h => hA ι c g ?_⟩
      funext x
      obtain ⟨x, rfl⟩ := e.surjective x
      rw [Finset.sum_apply, Pi.zero_apply, ← h x]
      exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (key (g i) x)
    · obtain ⟨𝕜, _, j, hj, hi⟩ := FunctionRepresentationPassage.exists_infA_iff_infAt π' (jAll K n π') τ
      have hIA : HasInfCharProductModel τ φ l := (infE isoB K n e _ τ l he).1 (by rw [hc']; exact hI)
      exact (pairedInfCharTransfer_holds capCalc weak smFam smT K n _ π' B 𝕜 j l (π'.inf τ) hS hex hj ((hi _ _).1 hIA)
        fun ψ hψ => (hi _ _).1 (fin_inf K n π' ψ hψ τ)).symm
  have u := CyclicBaseChange.UnitaryStrongMultiplicityOne.strong_multiplicity_one_unitaryCusp (F := K) ⟨⟨n, π'⟩, hn, s, s0, cen⟩ ⟨⟨n, π⟩, hn, hU⟩ rfl (by
    filter_upwards [hs] with u h
    exact hL u _ h)
  have u2 := (Sigma.mk.inj_iff.1 (congrArg Subtype.val u)).2
  exact congrArg Subtype.val (eq_of_heq u2)
end CuspidalRepresentationMembership
end RamanujanSelberg
end
end
section
namespace CyclicBaseChange
namespace T
theorem op : TotallyRealFunctoriality.Open := LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh
theorem reRes : TotallyRealFunctoriality.ReRes := TotallyRealFunctoriality.real_place_restriction op.op4.op3.mb ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms op.aiW op.op4.op3.reI'
theorem inf : InfinitesimalCharacterBaseChange₂ := infinitesimalCharacterBaseChange_holds op.core.gl reRes
theorem one : One := oneOf BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ op.aiW op.bcW (adj op.core.gl BaseChangeAndInduction.Main.poleX) (resInd op.core.gl) totallyRealGaloisClosure_holds (bcF op.core.gl) inf
end T
open T
theorem tb0 : ExactCuspidalBaseChange := tB0 op.op4.op3.supercuspidalCorrespondenceExists_holds op.op4.op3.recT TotallyRealFunctoriality.dict op.op4.op3.op2.smF op.op4.op3.recS op.bcW op.op4.op3.X2' reRes
  (bcF op.core.gl) one
theorem automorphic_half_thmB0 : PrimeRankAutomorphicBaseChange := primeRankAutomorphicBaseChange_holds op.core.gl (bcF op.core.gl) inf tb0
theorem cuspBC : BaseChangeCuspidalPrimeRank := cuspidalBaseChangeConclusion_holds RamanujanSelberg.tr RamanujanSelberg.mod RamanujanSelberg.dnF RamanujanSelberg.up (brC RamanujanSelberg.parU RamanujanSelberg.parS RamanujanSelberg.unramifiedParameterRestriction_holds tb0)
end CyclicBaseChange
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg CuspFormTheorems
namespace UnitaryStrongMultiplicityOne
theorem zero_of (n : ℕ) {x : ℝ} {z : ℂ} (h : z.re = 0) (e : ∃ m : ℤ, z + x = ((n : ℂ) - 1) / 2 + m) : z = 0 := by
  obtain ⟨m, e⟩ := e
  have i := congrArg Complex.im e
  have : ((n : ℂ) - 1) / 2 = (((n : ℝ) - 1) / 2 : ℝ) := by push_cast; rfl
  rw [this] at i
  simp only [Complex.add_im, Complex.ofReal_im, Complex.intCast_im, add_zero] at i
  exact Complex.ext h i
theorem ex_re {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {f f' : Form F} (π : AutomorphicRepresentationsGL.UC F)
    (hn : f'.n = f.n) (h2 : 2 ≤ f.n) (hs : Same f f') (hi : ∀ τ, HasInfinitesimalCharacter τ f'.φ (RamanujanSelberg.inf π τ)) (ha : Alg f) (hr : Reg f) :
    ∃ τ l, HasInfinitesimalCharacter τ f'.φ l ∧ ∃ z ∈ l, z.re ≠ 0 := by
  obtain ⟨x, hx⟩ := ha
  let τ : F →+* ℂ := (Classical.arbitrary (InfinitePlace F)).embedding
  obtain ⟨l₀, ⟨g₀, S₀, I₀⟩, c⟩ := hx τ
  obtain ⟨l₁, ⟨g₁, S₁, I₁⟩, d⟩ := hr τ
  obtain rfl := inf_same S₀ I₀ hs (hi τ)
  obtain rfl := inf_same S₁ I₁ hs (hi τ)
  have hw : (InfinitePlace.mk τ).IsReal := IsTotallyReal.isReal _
  have cd : (RamanujanSelberg.inf π τ).card = f'.n := ((hi τ).1 (InfinitePlace.Completion.ringEquivRealOfIsReal hw)).1
  have : 1 < (RamanujanSelberg.inf π τ).toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup d, cd, hn]; omega
  obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.1 this
  rw [Multiset.mem_toFinset] at ha hb
  refine ⟨τ, _, hi τ, ?_⟩
  by_contra! k
  exact ne ((zero_of f.n (k a ha) (c a ha)).trans (zero_of f.n (k b hb) (c b hb)).symm)
end UnitaryStrongMultiplicityOne
theorem cuspForm_theorem_six_holds : CuspFormTheorems.T6 := by
  intro F K _ _ _ _ _ hF hK f hp he ha hr
  have : IsTotallyReal F := hF
  have : IsTotallyReal K := hK
  obtain ⟨π, f', n', s', i'⟩ := ex_full f
  have S : Same f f' := he.mono fun v ⟨a, h⟩ => ⟨a, h, s' v a h⟩
  obtain ⟨g, gn, gs, gi⟩ := cuspBC F K f' (n' ▸ hp) (UnitaryStrongMultiplicityOne.ex_re π n' hp.two_le S i' ha hr)
  refine ⟨g, gn.trans n', fun w a h => gs w a (s' _ a h), ?_⟩
  rintro τ l ⟨g₀, S₀, I₀⟩
  exact gi τ l (by rw [inf_same S₀ I₀ S (i' _)]; exact i' _)
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
namespace PartialLFunctionPoleOrder
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
open RamanujanSelberg.CuspFormVectorClauses in
theorem sum_ramification_inertia_places (v : Pl F) : ∑ w ∈ (finite_setOf_under_eq₂ (K := K) v).toFinset,
    w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = Module.finrank F K := by
  have := v.isMaximal
  let _ : Fintype (v.asIdeal.primesOver (𝓞 K)) := (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).fintype
  let _ := (finite_setOf_under_eq₂ (K := K) v).fintype
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal,
    Finset.sum_subtype (p := (· ∈ {w : P K | w.under (𝓞 F) = v})) _ (fun _ => Set.Finite.mem_toFinset _)]
  refine Fintype.sum_equiv (ovE v) _ _ fun w => ?_
  rfl
theorem f_pos (w : Pl K) : 0 < w.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos _ _
theorem e_pos (w : Pl K) : 0 < w.asIdeal.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos _ _
theorem one_le_ramificationIdx_mul_inertiaDeg (w : Pl K) : 1 ≤ w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) :=
  Nat.mul_pos (e_pos w) (f_pos w)
theorem sum_le (hK : Module.finrank F K = 2) {v : Pl F} (T : Finset (Pl K)) (h : ∀ w ∈ T, w.under (𝓞 F) = v) :
    ∑ w ∈ T, w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) ≤ 2 := by
  rw [← hK, ← sum_ramification_inertia_places v]
  exact Finset.sum_le_sum_of_subset (fun w hw => by simpa using h w hw)
theorem f_one (hK : Module.finrank F K = 2) {v : Pl F} {w w' : Pl K} (n : w ≠ w') (h : w.under (𝓞 F) = v)
    (h' : w'.under (𝓞 F) = v) : w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
  have s := sum_le hK (v := v) {w, w'} (by simp [h, h'])
  rw [Finset.sum_pair n] at s
  have a := one_le_ramificationIdx_mul_inertiaDeg (F := F) w'
  have b := Nat.le_mul_of_pos_left (w.asIdeal.inertiaDeg (𝓞 F)) (e_pos (F := F) w)
  have c := f_pos (F := F) w
  omega
theorem three (hK : Module.finrank F K = 2) {v : Pl F} {x y z : Pl K} (hx : x.under (𝓞 F) = v) (hy : y.under (𝓞 F) = v)
    (hz : z.under (𝓞 F) = v) (n : x ≠ y) : z = x ∨ z = y := by
  by_contra c
  push Not at c
  have s := sum_le hK (v := v) {z, x, y} (by simp [hx, hy, hz])
  rw [Finset.sum_insert (by simp [c.1, c.2]), Finset.sum_pair n] at s
  have a := one_le_ramificationIdx_mul_inertiaDeg (F := F) x
  have b := one_le_ramificationIdx_mul_inertiaDeg (F := F) y
  have d := one_le_ramificationIdx_mul_inertiaDeg (F := F) z
  omega
theorem q_pow {v : Pl F} {w : Pl K} (h : w.under (𝓞 F) = v) : q w = q v ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨(congrArg (·.asIdeal) h).symm⟩
  have e := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 F) v.asIdeal w.asIdeal
  unfold q
  rw [← e]; push_cast; rfl
theorem mem_w2 {a : Multiset ℂ} {z : ℂ} (h : z ∈ CuspFormTheorems.wedge2 a) : ∃ x ∈ a, ∃ y ∈ a, z = x * y := by
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 h
  obtain ⟨l, c⟩ := Multiset.mem_powersetCard.1 ht
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 c
  exact ⟨x, Multiset.mem_of_le l (by simp), y, Multiset.mem_of_le l (by simp), by simp⟩
theorem mem_s2 {a : Multiset ℂ} {z : ℂ} (h : z ∈ CuspFormTheorems.sym2 a) : ∃ x ∈ a, ∃ y ∈ a, z = x * y := by
  rcases Multiset.mem_add.1 h with h | h
  · exact mem_w2 h
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 h
    exact ⟨x, hx, x, hx, sq x⟩
theorem mul_lt {x y Q : ℝ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) (h : x ^ 2 < Q) (h' : y ^ 2 < Q) : x * y < Q := by
  nlinarith [sq_nonneg (x - y)]
theorem mul_X {x X Q : ℝ} (hx : x < Q) (hQ : 0 < Q) (hX : 0 ≤ X) (h : X ≤ Q⁻¹) : x * X < 1 := by
  have e : Q * Q⁻¹ = 1 := mul_inv_cancel₀ hQ.ne'
  have iq : 0 < Q⁻¹ := inv_pos.2 hQ
  by_cases x0 : x ≤ 0
  · nlinarith
  · have h1 : x * X ≤ x * Q⁻¹ := mul_le_mul_of_nonneg_left h (not_le.1 x0).le
    have h2 : x * Q⁻¹ < Q * Q⁻¹ := mul_lt_mul_of_pos_right hx iq
    linarith
theorem fac_ne (hK : Module.finrank F K = 2) {ε : ℂ} (hε : ‖ε‖ = 1) {f : Form K} {v : Pl F} {E : ℂ → ℂ}
    (h : CuspFormTheorems.AsaiFac ε f v E) : Differentiable ℂ E ∧ ∀ X : ℂ, ‖X‖ ≤ (q v)⁻¹ → E X ≠ 0 := by
  have q0 := q_pos v
  rcases h with ⟨w, w', a, b, n, hw, hw', s, s', rfl⟩ | ⟨w, a, hw, hf, s, rfl⟩
  · refine ⟨eul_diff _, fun X hX => eul_ne fun z hz => ?_⟩
    obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    have e1 : q w = q v := by rw [q_pow hw, f_one hK n hw hw', pow_one]
    have e2 : q w' = q v := by rw [q_pow hw', f_one hK n.symm hw' hw, pow_one]
    have l1 := sat_lt f s x hx
    have l2 := sat_lt f s' y hy
    rw [e1] at l1; rw [e2] at l2
    rw [norm_mul, norm_mul]
    exact mul_X (mul_lt (norm_nonneg _) (norm_nonneg _) l1 l2) q0 (norm_nonneg _) hX
  · have e1 : q w = q v ^ 2 := by rw [q_pow hw, hf]
    have q1 := q_gt v
    refine ⟨((eul_diff _).comp ((differentiable_const _).mul differentiable_id)).mul
      ((eul_diff _).comp (differentiable_id.pow 2)), fun X hX => mul_ne_zero (eul_ne fun z hz => ?_) (eul_ne fun z hz => ?_)⟩
    · have l1 := sat_lt f s z hz
      rw [e1] at l1
      have l2 : ‖z‖ < q v := lt_of_pow_lt_pow_left₀ 2 q0.le l1
      rw [norm_mul, norm_mul, hε, one_mul]
      exact mul_X l2 q0 (norm_nonneg _) hX
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_w2 hz
      have l1 := sat_lt f s x hx
      have l2 := sat_lt f s y hy
      rw [e1] at l1 l2
      rw [norm_mul, norm_mul, norm_pow]
      have : ‖X‖ ^ 2 ≤ (q v ^ 2)⁻¹ := by
        rw [← inv_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hX 2
      exact mul_X (mul_lt (norm_nonneg _) (norm_nonneg _) l1 l2) (by positivity) (by positivity) this
theorem pairs_comm (a b : Multiset ℂ) : pairs (· * ·) a b = pairs (· * ·) b a := by
  unfold pairs
  rw [Multiset.bind_map_comm]
  simp only [mul_comm]
theorem fac_sat (hK : Module.finrank F K = 2) {ε : ℂ} {f : Form K} {v : Pl F} {E : ℂ → ℂ}
    (h : CuspFormTheorems.AsaiFac ε f v E) {u : Pl K} (hu : u.under (𝓞 F) = v) : ∃ a, Sat u f.φ a := by
  rcases h with ⟨w, w', a, b, n, hw, hw', s, s', rfl⟩ | ⟨w, a, hw, hf, s, rfl⟩
  · rcases three hK hw hw' hu n with rfl | rfl
    exacts [⟨_, s⟩, ⟨_, s'⟩]
  · by_cases e : u = w
    · subst e; exact ⟨_, s⟩
    · have := f_one hK (Ne.symm e) hw hu
      omega
theorem fac_asai (hK : Module.finrank F K = 2) {ε : ℂ} {f : Form K} {v : Pl F} {E : ℂ → ℂ} {b : Pl K → Multiset ℂ}
    (hb : ∀ w a, Sat w f.φ a → b w = a) (h : CuspFormTheorems.AsaiFac ε f v E) : E = asaiLocalFactor ε b v := by
  rcases h with ⟨w, w', a, a', n, hw, hw', s, s', rfl⟩ | ⟨w, a, hw, hf, s, rfl⟩
  · have hh : ∃ p : Pl K × Pl K, p.1 ≠ p.2 ∧ p.1.under (𝓞 F) = v ∧ p.2.under (𝓞 F) = v := ⟨(w, w'), n, hw, hw'⟩
    funext X
    simp only [asaiLocalFactor, dif_pos hh]
    obtain ⟨n', h1, h2⟩ := hh.choose_spec
    have e : pairs (· * ·) (b hh.choose.1) (b hh.choose.2) = a.bind fun z => a'.map (z * ·) := by
      rcases three hK hw hw' h1 n with e1 | e1 <;> rcases three hK hw hw' h2 n with e2 | e2
      · exact absurd (e1.trans e2.symm) n'
      · rw [e1, e2, hb _ _ s, hb _ _ s']; rfl
      · rw [e1, e2, hb _ _ s, hb _ _ s', pairs_comm]; rfl
      · exact absurd (e1.trans e2.symm) n'
    rw [e]; rfl
  · have uq : ∀ u : Pl K, u.under (𝓞 F) = v → u = w := fun u hu => by
      by_contra c
      have := f_one hK (Ne.symm c) hw hu
      omega
    have hh : ¬ ∃ p : Pl K × Pl K, p.1 ≠ p.2 ∧ p.1.under (𝓞 F) = v ∧ p.2.under (𝓞 F) = v := fun ⟨p, n, a, b⟩ =>
      n ((uq _ a).trans (uq _ b).symm)
    have es : {u : Pl K | u.under (𝓞 F) = v} = {w} := Set.ext fun u =>
      ⟨fun h => uq u h, fun h => by rw [Set.mem_singleton_iff.1 h]; exact hw⟩
    funext X
    simp only [asaiLocalFactor, dif_neg hh, es, finprod_mem_singleton, hb _ _ s]
    rfl
end PartialLFunctionPoleOrder
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
namespace PartialLFunctionPoleOrder
section
variable {F : Type} [Field F] [NumberField F]
def wE (a : Pl F → Multiset ℂ) (c : Pl F → ℂ) (v : Pl F) (X : ℂ) : ℂ := CuspFormTheorems.eul (CuspFormTheorems.wedge2 (a v)) (c v * X)
def sE (a : Pl F → Multiset ℂ) (c : Pl F → ℂ) (v : Pl F) (X : ℂ) : ℂ := CuspFormTheorems.eul (CuspFormTheorems.sym2 (a v)) (c v * X)
theorem nz_t {m : Multiset ℂ} {c X : ℂ} {Q : ℝ} (hm : ∀ z ∈ m, ‖z‖ = 1) (hc : ‖c‖ ^ 2 < Q) (hQ : 1 < Q) (hX : ‖X‖ ≤ Q⁻¹) :
    CuspFormTheorems.eul m (c * X) ≠ 0 := eul_ne fun z hz => by
  rw [norm_mul, norm_mul, hm z hz, one_mul]
  have : ‖c‖ < Q := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg c]
  exact mul_X this (by linarith) (norm_nonneg _) hX
theorem ord_of {T : Finset (Pl F)} {E : Pl F → ℂ → ℂ} {L : ℂ → ℂ} (hm : MeromorphicOn L Set.univ)
    (hd : ∀ v ∈ T, Differentiable ℂ (E v)) (hz : ∀ v ∈ T, ∀ s : ℂ, 1 ≤ s.re → E v (((q v : ℝ) : ℂ) ^ (-s)) ≠ 0)
    {s : ℂ} (hs : 1 ≤ s.re) : meromorphicOrderAt (bk T E L) s = meromorphicOrderAt L s :=
  meromorphicOrderAt_mul_eulerFactors (hm s trivial) hd fun v h => hz v h s hs
theorem self_iff {f χ : Form F} {a : Pl F → Multiset ℂ} {c : Pl F → ℂ} (hn : χ.n = 1)
    (hs : ∀ᶠ v in cofinite, Sat v f.φ (a v) ∧ Sat v χ.φ {c v}) :
    CuspFormTheorems.SelfDual f χ ↔ ∀ᶠ v in cofinite, (a v).map (c v * ·) = (a v).map fun z => (q v : ℂ) ^ (((0 : ℝ) : ℂ) * I) / z := by
  have e : ∀ (v : Pl F) (z : ℂ), (q v : ℂ) ^ (((0 : ℝ) : ℂ) * I) / z = z⁻¹ := by intro v z; simp
  simp only [e]
  constructor
  · rintro ⟨-, ev⟩
    filter_upwards [ev, hs] with v ⟨a', c', s1, s2, e'⟩ ⟨t1, t2⟩
    have h1 : a' = a v := sat_uniq f s1 t1
    have h3 : c' = c v := Multiset.singleton_inj.1 (sat_uniq χ s2 t2)
    rw [h1, h3] at e'
    exact e'.symm
  · intro ev
    refine ⟨hn, ?_⟩
    filter_upwards [ev, hs] with v e' ⟨t1, t2⟩
    exact ⟨_, _, t1, t2, e'.symm⟩
end
section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
def cjE (σ : K ≃ₐ[F] K) : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv (σ : K ≃+* K)
def cj (σ : K ≃ₐ[F] K) (w : Pl K) : Pl K :=
  ⟨w.asIdeal.comap (cjE σ), Ideal.comap_isPrime _ _, fun h => w.ne_bot (by
    rw [eq_bot_iff]
    intro y hy
    have m : (cjE σ).symm y ∈ w.asIdeal.comap (cjE σ) := by
      show cjE σ ((cjE σ).symm y) ∈ w.asIdeal
      rw [RingEquiv.apply_symm_apply]; exact hy
    rw [h] at m
    exact Ideal.mem_bot.2 ((map_eq_zero_iff _ (cjE σ).symm.injective).1 (Ideal.mem_bot.1 m)))⟩
theorem mem_conjPlace_asIdeal₂ {σ : K ≃ₐ[F] K} {w : Pl K} {x : 𝓞 K} : x ∈ (cj σ w).asIdeal ↔ cjE σ x ∈ w.asIdeal := Iff.rfl
theorem eq_cj_of_mem_iff {σ : K ≃ₐ[F] K} {w w' : Pl K} (h : ∀ x, x ∈ w'.asIdeal ↔ cjE σ x ∈ w.asIdeal) : w' = cj σ w :=
  HeightOneSpectrum.ext (Ideal.ext fun x => (h x).trans mem_conjPlace_asIdeal₂.symm)
theorem conjPlace_injective₂ (σ : K ≃ₐ[F] K) : Function.Injective (cj σ) := fun w w' h =>
  HeightOneSpectrum.ext (Ideal.ext fun y => by
    have a : y ∈ w.asIdeal ↔ (cjE σ).symm y ∈ (cj σ w).asIdeal := by rw [mem_conjPlace_asIdeal₂, RingEquiv.apply_symm_apply]
    have b : y ∈ w'.asIdeal ↔ (cjE σ).symm y ∈ (cj σ w').asIdeal := by rw [mem_conjPlace_asIdeal₂, RingEquiv.apply_symm_apply]
    rw [a, b, h])
theorem conjInteger_eq_mapRingHom (σ : K ≃ₐ[F] K) (x : 𝓞 K) : cjE σ x = RingOfIntegers.mapRingHom (σ : K →+* K) x := rfl
theorem conjInteger_eq_smul (σ : K ≃ₐ[F] K) (x : 𝓞 K) : cjE σ x = σ • x := rfl
theorem conj_iff {σ : K ≃ₐ[F] K} {f : Form K} {b : Pl K → Multiset ℂ} (Hb : ∀ᶠ w in cofinite, Sat w f.φ (b w)) :
    CuspFormTheorems.ConjDual σ f ↔ ∀ᶠ w : Pl K in cofinite, ∀ w' : Pl K,
      (∀ x, x ∈ w'.asIdeal ↔ RingOfIntegers.mapRingHom (σ : K →+* K) x ∈ w.asIdeal) →
      b w' = (b w).map fun z => (q w : ℂ) ^ (((0 : ℝ) : ℂ) * I) / z := by
  have e : ∀ (w : Pl K) (z : ℂ), (q w : ℂ) ^ (((0 : ℝ) : ℂ) * I) / z = z⁻¹ := by intro w z; simp
  simp only [e]
  have Hc : ∀ᶠ w in cofinite, Sat (cj σ w) f.φ (b (cj σ w)) := (conjPlace_injective₂ σ).tendsto_cofinite.eventually Hb
  constructor
  · intro ev
    filter_upwards [ev, Hb, Hc] with w ⟨w0, a, p0, s1, s2⟩ hw hc w' p
    have e0 : w0 = cj σ w := eq_cj_of_mem_iff fun x => by rw [conjInteger_eq_smul]; exact p0 x
    have e1 : w' = cj σ w := eq_cj_of_mem_iff fun x => by rw [conjInteger_eq_mapRingHom]; exact p x
    subst e1
    rw [e0] at s2
    rw [sat_uniq f hw s1]
    exact sat_uniq f hc s2
  · intro ev
    filter_upwards [ev, Hb, Hc] with w d hw hc
    refine ⟨cj σ w, b w, fun x => by rw [← conjInteger_eq_smul]; exact mem_conjPlace_asIdeal₂, hw, ?_⟩
    have := d (cj σ w) (fun x => by rw [← conjInteger_eq_mapRingHom]; exact mem_conjPlace_asIdeal₂)
    rw [this] at hc
    exact hc
end
theorem le0 {p : Prop} {o : WithTop ℤ} (h : o = 0 ∨ (p ∧ o = ((-1 : ℤ) : WithTop ℤ))) : o ≤ 0 := by
  rcases h with h | ⟨-, h⟩
  · exact h.le
  · rw [h]; exact WithTop.coe_le_coe.2 (by norm_num : (-1 : ℤ) ≤ 0)
end PartialLFunctionPoleOrder
open PartialLFunctionPoleOrder
def T11' : Prop := ∀ (F : Type) [Field F] [NumberField F], CuspFormTheorems.IsTotallyRealOrCM₃ F → ∀ (f χ : Form F) (S : Finset (Pl F))
  (a : Pl F → Multiset ℂ) (c : Pl F → ℂ), χ.n = 1 → (∀ v ∉ S, Sat v f.φ (a v) ∧ Sat v χ.φ {c v}) → f.IsTemperedAtAlmostAllPlaces →
  ∃ L L', CuspFormTheorems.Cont S (fun v X => CuspFormTheorems.eul (CuspFormTheorems.wedge2 (a v)) (c v * X)) L ∧
    CuspFormTheorems.Cont S (fun v X => CuspFormTheorems.eul (CuspFormTheorems.sym2 (a v)) (c v * X)) L' ∧
    (∀ s : ℂ, 1 < s.re → meromorphicOrderAt L s = 0 ∧ meromorphicOrderAt L' s = 0) ∧
    CuspFormTheorems.PoleAtOne (CuspFormTheorems.SelfDual f χ) L L'
theorem cuspFormTheorem_of_sign_of_tempered (h : OrthogonalSymplecticDichotomy) (t : ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, f.IsTemperedAtAlmostAllPlaces → f.Tempered) : T11' := by
  intro F _ _ tr f χ S a c hn hs te
  have bd := (t F tr f te).2.2.2.1
  have ev : ∀ᶠ v in cofinite, Sat v f.φ (a v) ∧ Sat v χ.φ {c v} :=
    Filter.eventually_cofinite.2 (S.finite_toSet.subset fun v hv => by
      by_contra hS; exact hv (hs v hS))
  have hae : ∀ᶠ v in cofinite, Sat v f.φ (a v) ∧ Sat v χ.φ {c v} ∧ ∀ z ∈ a v, ‖z‖ = 1 :=
    ev.mono fun v p => ⟨p.1, p.2, bd v _ p.1⟩
  obtain ⟨S', ⟨L, L', e1, e2, sh⟩, hS⟩ := ((h F tr f χ a c hn hae).and (eventually_ge_atTop S)).exists
  have e2' : Euler (fun v X => inverseEulerFactor (CuspFormTheorems.sym2 (a v)) (c v * X)) S' 1 L' := by simpa only [sym2_eq] using e2
  have dE : ∀ (b : Multiset ℂ) (c : ℂ), Differentiable ℂ fun X => CuspFormTheorems.eul b (c * X) := fun b c =>
    (eul_diff b).comp ((differentiable_const _).mul differentiable_id)
  have dW : ∀ v ∈ S' \ S, Differentiable ℂ (wE a c v) := fun v _ => dE _ _
  have dS : ∀ v ∈ S' \ S, Differentiable ℂ (sE a c v) := fun v _ => dE _ _
  have n1 : ∀ v ∉ S, ∀ x ∈ a v, ∀ y ∈ a v, ‖x * y‖ = 1 := fun v hv x hx y hy => by
    rw [norm_mul, bd v _ (hs v hv).1 x hx, bd v _ (hs v hv).1 y hy, one_mul]
  have cl : ∀ v ∉ S, ‖c v‖ ^ 2 < q v := fun v hv => sat_lt χ (hs v hv).2 _ (by simp)
  have zW : ∀ v ∈ S' \ S, ∀ s : ℂ, 1 ≤ s.re → wE a c v (((q v : ℝ) : ℂ) ^ (-s)) ≠ 0 := fun v hv s h1 => by
    have hv' := (Finset.mem_sdiff.1 hv).2
    refine nz_t (fun z hz => ?_) (cl v hv') (q_gt v) (norm_X v h1)
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_w2 hz
    exact n1 v hv' x hx y hy
  have zS : ∀ v ∈ S' \ S, ∀ s : ℂ, 1 ≤ s.re → sE a c v (((q v : ℝ) : ℂ) ^ (-s)) ≠ 0 := fun v hv s h1 => by
    have hv' := (Finset.mem_sdiff.1 hv).2
    refine nz_t (fun z hz => ?_) (cl v hv') (q_gt v) (norm_X v h1)
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_s2 hz
    exact n1 v hv' x hx y hy
  refine ⟨bk (S' \ S) (wE a c) L, bk (S' \ S) (sE a c) L', continuation_mul_eulerFactors hS (E := wE a c) e1 sh.1.1 dW,
    continuation_mul_eulerFactors hS (E := sE a c) e2' sh.2.1.1 dS, fun s h1 => ⟨?_, ?_⟩,
    pole_of sh (self_iff hn ev) (ord_of sh.1.1 dW zW (by simp)) (ord_of sh.2.1.1 dS zS (by simp))⟩
  · rw [ord_of sh.1.1 dW zW h1.le]
    exact (sh.1.2 s h1.le).resolve_right fun p => absurd p.1 h1.ne'
  · rw [ord_of sh.2.1.1 dS zS h1.le]
    exact (sh.2.1.2 s h1.le).resolve_right fun p => absurd p.1 h1.ne'
theorem restated_asai_pole (h : AsaiPole) : CuspFormTheorems.QuadraticExtensionOfCMTheorem := by
  intro F K _ _ _ _ _ hcm hK σ hσ f S E E' hs
  have := hcm
  have nS : ∀ᶠ v : Pl F in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  have sw : ∀ᶠ w : Pl K in cofinite, ∃ a, Sat w f.φ a :=
    (RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_under₆ nS).mono fun w hw => fac_sat hK (hs _ hw).1 rfl
  let b : Pl K → Multiset ℂ := fun w => if h : ∃ a, Sat w f.φ a then h.choose else 0
  have bs : ∀ w a, Sat w f.φ a → Sat w f.φ (b w) := fun w a p => by
    have h : ∃ a, Sat w f.φ a := ⟨a, p⟩
    simp only [b, dif_pos h]
    exact h.choose_spec
  have hb : ∀ w a, Sat w f.φ a → b w = a := fun w a p => sat_uniq f (bs w a p) p
  have Hb : ∀ᶠ w in cofinite, Sat w f.φ (b w) := sw.mono fun w ⟨a, p⟩ => bs w a p
  obtain ⟨S', ⟨L, L', x, e1, e2, -, sh⟩, hS⟩ := ((h F K σ hK hσ f b Hb).and (eventually_ge_atTop S)).exists
  have out : ∀ v ∉ S', v ∉ S := fun v hv c => hv (hS c)
  have e1' : Euler E S' x L := fun s hs' => by
    have : (fun v : {v // v ∉ S'} => (E v.1 ((q v.1 : ℂ) ^ (-s)))⁻¹) =
        fun v => (asaiLocalFactor 1 b v.1 ((q v.1 : ℂ) ^ (-s)))⁻¹ :=
      funext fun v => by rw [fac_asai hK hb (hs v.1 (out _ v.2)).1]
    rw [this]; exact e1 s hs'
  have e2' : Euler E' S' x L' := fun s hs' => by
    have : (fun v : {v // v ∉ S'} => (E' v.1 ((q v.1 : ℂ) ^ (-s)))⁻¹) =
        fun v => (asaiLocalFactor (-1) b v.1 ((q v.1 : ℂ) ^ (-s)))⁻¹ :=
      funext fun v => by rw [fac_asai hK hb (hs v.1 (out _ v.2)).2]
    rw [this]; exact e2 s hs'
  have dE : ∀ v ∈ S' \ S, Differentiable ℂ (E v) := fun v hv =>
    (fac_ne hK (by simp) (hs v (Finset.mem_sdiff.1 hv).2).1).1
  have dE' : ∀ v ∈ S' \ S, Differentiable ℂ (E' v) := fun v hv =>
    (fac_ne hK (by simp) (hs v (Finset.mem_sdiff.1 hv).2).2).1
  have zE : ∀ v ∈ S' \ S, ∀ s : ℂ, 1 ≤ s.re → E v (((q v : ℝ) : ℂ) ^ (-s)) ≠ 0 := fun v hv s h1 =>
    (fac_ne hK (by simp) (hs v (Finset.mem_sdiff.1 hv).2).1).2 _ (norm_X v h1)
  have zE' : ∀ v ∈ S' \ S, ∀ s : ℂ, 1 ≤ s.re → E' v (((q v : ℝ) : ℂ) ^ (-s)) ≠ 0 := fun v hv s h1 =>
    (fac_ne hK (by simp) (hs v (Finset.mem_sdiff.1 hv).2).2).2 _ (norm_X v h1)
  refine ⟨bk (S' \ S) E L, bk (S' \ S) E' L', continuation_mul_eulerFactors hS e1' sh.1.1 dE, continuation_mul_eulerFactors hS e2' sh.2.1.1 dE',
    fun s h1 => ⟨?_, ?_⟩, pole_of sh (conj_iff Hb) (ord_of sh.1.1 dE zE (by simp)) (ord_of sh.2.1.1 dE' zE' (by simp))⟩
  · rw [ord_of sh.1.1 dE zE h1]
    exact le0 (sh.1.2 s h1)
  · rw [ord_of sh.2.1.1 dE' zE' h1]
    exact le0 (sh.2.1.2 s h1)
end CyclicBaseChange
end
end
section
open NumberField MeasureTheory Matrix Filter
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath UnitaryTraceComparison.CuspidalHeckePairing GT.Spa
theorem V.mem : V.Mem := fun K _ _ n π ψ e hn hU he hψ hs => by
  have hφ : RamanujanSelberg.Cb (fun g => ψ (e.symm g)) := RamanujanSelberg.isoC RamanujanSelberg.isoB K n e _ he (by
    have : (fun g => (fun g => ψ (e.symm g)) (e g)) = ψ := funext fun g => congrArg ψ (e.symm_apply_apply g)
    rw [this]; exact hψ)
  obtain ⟨s, s0, hc⟩ := RamanujanSelberg.CuspFormSpectralPairing.cen_s hφ
  obtain ⟨-, μ, D, hμ, hD, hπ⟩ := π.2
  have : μ.IsHaarMeasure := hμ
  obtain ⟨hf, sm⟩ := reductionTheoryStatement_numberField K n μ D hμ hD
  have := WhittakerFunctionals.right_of_lattice μ hD hf
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  obtain ⟨φ, hφd⟩ : ∃ φ : RamanujanSelberg.GK K n → ℂ, φ = fun g => ψ (e.symm g) := ⟨_, rfl⟩
  have c1 : Continuous (res1 φ) := (hφd ▸ hφ).cont.comp continuous_subtype_val
  have cL : MemLp (res1 φ) 2 (μ.restrict D) := by
    obtain ⟨C, hC⟩ := (hφd ▸ hφ : RamanujanSelberg.Cb φ).bdd
    exact MemLp.of_bound c1.aestronglyMeasurable C (.of_forall fun g => hC g.1)
  have cA : res1 φ ∈ SymplecticTransfer.C2 (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D := ⟨c1, fun γ hγ g => by
    obtain ⟨γ', e'⟩ := hγ
    show φ (γ.1 * g.1) = φ g.1
    rw [show γ.1 = rationalToAdelicGL₄ K _ γ' from e'.symm]; exact (hφd ▸ hφ : RamanujanSelberg.Cb φ).inv _ _, cL, (hφd ▸ hφ : RamanujanSelberg.Cb φ).cusp⟩
  have up : φ = RamanujanSelberg.CuspFormSpectralPairing.upS s (res1 φ) := funext fun g => by
    rw [RamanujanSelberg.CuspFormSpectralPairing.twistedExtension_apply]
    have := hc (AutomorphicRepresentationsGL.tG g) (AutomorphicRepresentationsGL.pj g).1
    rw [AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj] at this
    rw [hφd]; exact this
  have h0 : res1 φ ≠ 0 := fun e' => (hφd ▸ hφ : RamanujanSelberg.Cb φ).ne (by
    rw [up, e', map_zero])
  have cl := fun (σ' : Submodule ℂ (AutomorphicRepresentationsGL.G1 K (Fin n) → ℂ)) (hσ : CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D σ') ψ₀ (m : ψ₀ ∈ σ') ne =>
    RamanujanSelberg.CuspidalRepresentationMembership.claim π ψ e hn hU he hs hφ s0 hc hμ hD (hφd ▸ cL) hσ m (hφd ▸ ne)
  have mem : res1 φ ∈ π.1.map res1 := V.CuspidalRepresentationMembership.key hD Γ1_fin hf sm cA h0 fun σ' hσ nσ ψ₀ m => by
    by_contra ne
    exact nσ (by rw [← cl σ' hσ ψ₀ m ne, RamanujanSelberg.CuspFormSpectralPairing.map_restrict_map_twistedExtension])
  have e₂ := cl _ hπ (res1 φ) mem (V.CuspidalRepresentationMembership.integral_mul_conj_ne_zero hD cA h0)
  show (fun g => ψ (e.symm g)) ∈ π.1
  rw [← hφd, up, ← e₂]
  exact ⟨_, mem, rfl⟩
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.InertEulerFactor
open RamanujanSelberg
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
theorem sat_uniq {F : Type} [Field F] [NumberField F] (f : Form F) {v : Pl F} {a b : Multiset ℂ} (ha : Sat v f.φ a) (hb : Sat v f.φ b) :
    a = b := by
  obtain ⟨π, -, s, -⟩ := dnF F f
  exact (s v a ha).2.symm.trans (s v b hb).2
theorem e_ae : ∀ᶠ w : Pl K' in cofinite, w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  filter_upwards [(Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 K) (B := 𝓞 K'))).compl_mem_cofinite] with w hw
  exact Ideal.ramificationIdx_eq_one_iff.2 (not_dvd_differentIdeal_iff.1 hw)
theorem nth_stable {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : ζ ^ n = 1) (z : ℂ) :
    (nthRoots n z).map (ζ * ·) = nthRoots n z := by
  have ζ0 : ζ ≠ 0 := fun h => by simp [h, hn.ne'] at hζ
  by_cases hz : z = 0
  · subst hz
    simp [nthRoots, Multiset.map_nsmul]
  · have nd := (Complex.isPrimitiveRoot_exp n hn.ne').nthRoots_nodup hz
    refine Multiset.Nodup.ext (nd.map (mul_right_injective₀ ζ0)) nd |>.2 fun a => ?_
    rw [Multiset.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [mem_nthRoots hn] at hb ⊢
      rw [mul_pow, hζ, one_mul, hb]
    · intro ha
      rw [mem_nthRoots hn] at ha
      refine ⟨ζ⁻¹ * a, ?_, by field_simp⟩
      rw [mem_nthRoots hn, mul_pow, inv_pow, hζ, inv_one, one_mul, ha]
theorem bind_stable {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : ζ ^ n = 1) (M : Multiset ℂ) :
    (M.bind (nthRoots n)).map (ζ * ·) = M.bind (nthRoots n) := by
  rw [Multiset.map_bind]
  exact Multiset.bind_congr fun z _ => nth_stable hn hζ z
section gal
variable [IsGalois K K']
instance instSMulCommClassAlgEquivRingOfIntegers : SMulCommClass (K' ≃ₐ[K] K') (𝓞 K) (𝓞 K') where
  smul_comm σ r x := by
    apply RingOfIntegers.ext
    change σ (((r • x : 𝓞 K')) : K') = ((r • (σ • x) : 𝓞 K') : K')
    rw [Algebra.smul_def, Algebra.smul_def]
    change σ (algebraMap K K' r * (x : K')) = algebraMap K K' r * σ (x : K')
    rw [map_mul, AlgEquiv.commutes]
def Fr (w : Pl K') (σ : K' ≃ₐ[K] K') : Prop := ∀ x : 𝓞 K', σ • x - x ^ Ideal.absNorm (w.under (𝓞 K)).asIdeal ∈ w.asIdeal
theorem fr_iff (w : Pl K') (σ : K' ≃ₐ[K] K') : Fr w σ ↔ IsArithFrobAt (𝓞 K) σ w.asIdeal := by
  have e : Ideal.absNorm (w.under (𝓞 K)).asIdeal = Nat.card (𝓞 K ⧸ w.asIdeal.under (𝓞 K)) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  unfold Fr
  rw [e]
  exact Iff.rfl
theorem frob_ex (w : Pl K') : ∃ σ : K' ≃ₐ[K] K', Fr w σ := by
  have := w.isPrime
  obtain ⟨σ, h⟩ := IsArithFrobAt.exists_of_isInvariant (R := 𝓞 K) (G := K' ≃ₐ[K] K') w.asIdeal
  exact ⟨σ, (fr_iff w σ).2 h⟩
theorem frob_ne_one (w : Pl K') (σ : K' ≃ₐ[K] K') (hσ : Fr w σ) (hf : w.asIdeal.inertiaDeg (𝓞 K) ≠ 1) : σ ≠ 1 := by
  rintro rfl
  have hM := w.isMaximal
  let _ : Field (𝓞 K' ⧸ w.asIdeal) := Ideal.Quotient.field _
  set q := Ideal.absNorm (w.under (𝓞 K)).asIdeal with hq
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have hN := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 K) (w.under (𝓞 K)).asIdeal w.asIdeal
  have q1 : 1 < q := by
    have h0 : q ≠ 0 := by
      rw [hq, Ne, Ideal.absNorm_eq_zero_iff]; exact (w.under (𝓞 K)).ne_bot
    have h1 : q ≠ 1 := by
      rw [hq, Ne, Ideal.absNorm_eq_one_iff]; exact (w.under (𝓞 K)).isPrime.ne_top
    omega
  have hc : Nat.card (𝓞 K' ⧸ w.asIdeal) = q ^ w.asIdeal.inertiaDeg (𝓞 K) := by
    rw [hq, hN, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hfin : Finite (𝓞 K' ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  let _ := Fintype.ofFinite (𝓞 K' ⧸ w.asIdeal)
  have hr : ∀ y : 𝓞 K' ⧸ w.asIdeal, y ^ q = y := fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have := hσ x
    rw [one_smul] at this
    have e := Ideal.Quotient.eq_zero_iff_mem.2 this
    rw [map_sub, map_pow, sub_eq_zero] at e
    exact e.symm
  have hl := Polynomial.card_le_degree_of_subset_roots (p := (X ^ q - X : (𝓞 K' ⧸ w.asIdeal)[X])) (Z := Finset.univ) (fun y _ => by
    rw [mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ q1)]
    simp [IsRoot, hr y])
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ q1, Finset.card_univ, ← Nat.card_eq_fintype_card, hc] at hl
  have f0 : 0 < w.asIdeal.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos _ _
  have : q ^ 2 ≤ q ^ w.asIdeal.inertiaDeg (𝓞 K) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith
theorem gen (hp : (Module.finrank K K').Prime) {σ : K' ≃ₐ[K] K'} (h1 : σ ≠ 1) : Subgroup.zpowers σ = ⊤ := by
  have := Fact.mk hp
  exact zpowers_eq_top_of_prime_card (IsGalois.card_aut_eq_finrank K K') h1
theorem place_one (hp : (Module.finrank K K').Prime) (w : Pl K') (σ : K' ≃ₐ[K] K') (hσ : Fr w σ) (h1 : σ ≠ 1) (w' : Pl K')
    (hu : w'.under (𝓞 K) = w.under (𝓞 K)) : w' = w := by
  have := w.isPrime
  have := w'.isPrime
  have hs : σ ∈ MulAction.stabilizer (K' ≃ₐ[K] K') w.asIdeal := ((fr_iff w σ).1 hσ).mem_stabilizer
  have hall : ∀ g : K' ≃ₐ[K] K', g • w.asIdeal = w.asIdeal := fun g => by
    have hg : g ∈ Subgroup.zpowers σ := by rw [gen hp h1]; trivial
    exact (Subgroup.zpowers_le.2 hs) hg
  obtain ⟨g, e⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 K') (K' ≃ₐ[K] K') w.asIdeal w'.asIdeal
    (by simpa using congrArg (·.asIdeal) hu.symm)
  exact HeightOneSpectrum.ext (by rw [e, hall])
theorem place_inert (hp : (Module.finrank K K').Prime) (w : Pl K') (σ : K' ≃ₐ[K] K') (hσ : Fr w σ) (h1 : σ ≠ 1)
    (he : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    {w' : Pl K' | w'.under (𝓞 K) = w.under (𝓞 K)} = {w} ∧ w.asIdeal.inertiaDeg (𝓞 K) = Module.finrank K K' := by
  have es : {w' : Pl K' | w'.under (𝓞 K) = w.under (𝓞 K)} = {w} := by
    ext w'
    exact ⟨fun h => place_one hp w σ hσ h1 w' h, fun h => by rw [Set.mem_singleton_iff.1 h]; rfl⟩
  refine ⟨es, ?_⟩
  have s := CyclicBaseChange.PartialLFunctionPoleOrder.sum_ramification_inertia_places (K := K') (w.under (𝓞 K))
  have : (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K') (w.under (𝓞 K))).toFinset = {w} := by
    ext w'
    rw [Set.Finite.mem_toFinset, es]; simp
  rw [this, Finset.sum_singleton, he, one_mul] at s
  exact s
theorem eta_pow (η : (K' ≃ₐ[K] K') →* ℂˣ) (σ : K' ≃ₐ[K] K') : ((η σ : ℂˣ) : ℂ) ^ Module.finrank K K' = 1 := by
  have : σ ^ Module.finrank K K' = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]; exact pow_card_eq_one'
  rw [← Units.val_pow_eq_pow_val, ← map_pow, this, map_one, Units.val_one]
theorem selfTwist_of_automorphicInduction (hp : (Module.finrank K K').Prime) {g : Form K'} {f : Form K} (h : SolubleTowers.IsWeakAutomorphicInduction₂ g f) (η : (K' ≃ₐ[K] K') →* ℂˣ) :
    CuspFormRestatements.SelfTwist f η := by
  obtain ⟨b, -, h2⟩ := h
  filter_upwards [SolubleTowers.E1.ev_under h2, e_ae (K := K) (K' := K')] with w a e σ hσ a0 ha0
  by_cases h1 : σ = 1
  · subst h1; simp
  obtain ⟨es, ef⟩ := place_inert hp w σ hσ h1 e
  have a' : Sat (w.under (𝓞 K)) f.φ (∑ᶠ w' ∈ {w' : Pl K' | w'.under (𝓞 K) = w.under (𝓞 K)},
      (b w').bind (nthRoots (w'.asIdeal.inertiaDeg (𝓞 K)))) := a
  rw [es, finsum_mem_singleton, ef] at a'
  rw [sat_uniq f ha0 a']
  exact bind_stable hp.pos (eta_pow η σ) _
theorem prim_of_st (hp : (Module.finrank K K').Prime) {f : Form K} {η : (K' ≃ₐ[K] K') →* ℂˣ} (hη : η ≠ 1) (h : CuspFormRestatements.SelfTwist f η) :
    ∀ᶠ v : Pl K in cofinite, ∀ w : Pl K', w.under (𝓞 K) = v → w.asIdeal.inertiaDeg (𝓞 K) ≠ 1 →
      ∃ ζ : ℂ, IsPrimitiveRoot ζ (Module.finrank K K') ∧ ∀ a, Sat v f.φ a → a.map (ζ * ·) = a := by
  filter_upwards [SolubleTowers.E1.ev_over h] with v hv w hw hf
  obtain ⟨σ, hσ⟩ := frob_ex (K := K) w
  have h1 := frob_ne_one w σ hσ hf
  have hz := gen hp h1
  have hne : ((η σ : ℂˣ) : ℂ) ≠ 1 := fun e => hη (by
    have e' : σ ∈ η.ker := by rw [MonoidHom.mem_ker]; exact Units.ext e
    have t : η.ker = ⊤ := top_le_iff.1 (hz ▸ Subgroup.zpowers_le.2 e')
    exact MonoidHom.ker_eq_top_iff.1 t)
  have := Fact.mk hp
  refine ⟨((η σ : ℂˣ) : ℂ), ?_, fun a ha => hv w hw σ hσ a (by rw [hw]; exact ha) |> fun x => x⟩
  have o := orderOf_eq_prime (eta_pow η σ) hne
  rw [← o]; exact IsPrimitiveRoot.orderOf _
theorem inv_of_gal {g : Form K'} (h : CuspFormRestatements.GalInv K g) : SolubleTowers.Invariant K g := fun σ => by
  filter_upwards [h] with w hw w' e a ha
  refine hw w' (HeightOneSpectrum.ext ?_) a ha
  rw [HeightOneSpectrum.under_asIdeal, HeightOneSpectrum.under_asIdeal, e]
  ext x
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_algebraMap]
theorem tower (hp : (Module.finrank K K').Prime) : SolubleTowers.IsTower K K' := by
  refine Relation.ReflTransGen.single ⟨bot_le, ?_, ?_⟩
  · rw [IntermediateField.extendScalars_top]
    exact IsGalois.of_algEquiv (IntermediateField.topEquiv (F := (⊥ : IntermediateField K K')) (E := K')).symm
  · rw [IntermediateField.extendScalars_top, IntermediateField.finrank_top']
    have e := Module.finrank_mul_finrank K (⊥ : IntermediateField K K') K'
    rw [IntermediateField.finrank_bot, one_mul] at e
    rwa [e]
end gal
end CyclicBaseChange.InertEulerFactor
end
end
section
namespace TotallyRealModularity
theorem seed : Seed := seedOf LocalLanglandsCorrespondence.Top.theoremC cc ch2
theorem chain (L : Lift2) : Chain := chainOf2 L seed
theorem trEq' : TrEq := trEq RankinSelbergTheory.Main.part
theorem baseChangeInductionTraces_holds : BaseChangeInductionTraces := baseChangeInductionTraces_of_inputs CyclicBaseChange.T.op.core.gl
theorem bcX : BcX := exactBaseChangeOfInputs_holds LocalLanglandsCorrespondence.Top.theoremC
theorem adj : CyclicBaseChange.Adj := CyclicBaseChange.adj CyclicBaseChange.T.op.core.gl BaseChangeAndInduction.Main.poleX
theorem singleMember_aux_statement : EGc := egcOf CyclicBaseChange.T.op.aiW (pairOf CyclicBaseChange.T.op.aiW CyclicBaseChange.T.op.bcW adj trEq' baseChangeInductionTraces_holds)
  (memOf CyclicBaseChange.T.op.aiW CyclicBaseChange.T.op.bcW adj (CyclicBaseChange.bcF CyclicBaseChange.T.op.core.gl) trEq' baseChangeInductionTraces_holds)
  (exaOf LocalLanglandsCorrespondence.Top.theoremC BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ (CyclicBaseChange.bcF CyclicBaseChange.T.op.core.gl))
theorem eg : ModularOfPotentiallyModular := fun F _ _ good s h l _ ι R i p =>
  singleMember_aux_statement F good s h (potentialModularityCMOfInputs_holds chebotarevDegreeOne_holds CyclicBaseChange.totallyRealGaloisClosure_holds bcX (cuspCMOf chebotarevDegreeOne_holds) F good s h l ι R i p)
theorem modF (S : Setup) (L : Lift2) : ModularityTotallyRealSubfields := modFOf gm S (chain L) eg
theorem modT (S : Setup) (L : Lift2) : ModularityTotallyRealFields := modTOf RamanujanSelberg.tr RamanujanSelberg.mod gm goodModelTransport_holds weightTwoIffInfinitesimalCharacter_holds (modF S L)
end TotallyRealModularity
end
section
namespace QuaternionJacquetLanglands
theorem totallyRealBaseChangeCuspidal_weight_two : WeightTwoTotallyRealBaseChangeCuspidal :=
  baseChange_totallyReal_of_inputs BaseChangeAndInduction.Main.glob ⟨LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal, AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of LocalLanglandsCorrespondence.Top.coh, LocalLanglandsCorrespondence.galA, LocalLanglandsCorrespondence.galB LocalLanglandsCorrespondence.galA⟩ CyclicBaseChange.T.op.op4.op3.recT CyclicBaseChange.tb0
end QuaternionJacquetLanglands
end
section
namespace QuaternionJacquetLanglands
theorem bd : QuaternionToGL2Transfer → GL2ToQuaternionTransfer → QuaternionBaseChange := bd_of totallyRealBaseChangeCuspidal_weight_two
theorem jacquetLanglandsUniqueTwist_of_globalData : QuaternionToGL2Transfer → GL2ToQuaternionTransfer → M1 → One → QuaternionFixedVectorGlobalization → JacquetLanglandsUniqueTwist := fun gj _ m1 one gd =>
  jacquetLanglands_twist_of_inputs BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ gj m1 one gd
end QuaternionJacquetLanglands
end
section
namespace QuaternionJacquetLanglands.U
theorem uRes : RestrictionToUnitaryGroup := QuaternionJacquetLanglands.uRes hil uSoft quaternion_fixed_vector_globalization
theorem uExt : UnitaryCharacterExtension := QuaternionJacquetLanglands.uExt ss hil
theorem uSpan : UnitaryFormsSpannedByQuaternionic := QuaternionJacquetLanglands.uSpan alg ss hil uSoft uExt uRes
theorem uDat : UnitaryGroupTwoDatumExists := QuaternionJacquetLanglands.uDat uSoft uRes uSpan
theorem quadraticCharacterUnramified_holds : QuadraticCharacterUnramified := QuaternionJacquetLanglands.quadraticCharacterUnramified_of_adelicHilbert90 alg emb hil
theorem uNm : UNm := QuaternionJacquetLanglands.uNm hil
theorem totallyRealBaseChangeCuspidal_holds : WeightTwoTotallyRealBaseChangeCuspidal := QuaternionJacquetLanglands.totallyRealBaseChangeCuspidal_weight_two
theorem bd (gj : QuaternionToGL2Transfer) (ji : GL2ToQuaternionTransfer) : QuaternionBaseChange := QuaternionJacquetLanglands.bd gj ji
theorem jacquetLanglandsUniqueTwist_of_multiplicityOne (gj : QuaternionToGL2Transfer) (ji : GL2ToQuaternionTransfer) (m : M1) : JacquetLanglandsUniqueTwist := QuaternionJacquetLanglands.jacquetLanglandsUniqueTwist_of_globalData gj ji m one quaternion_fixed_vector_globalization
theorem unitary_group_inputs : FlG ∧ Proj ∧ QuaternionFixedVectorGlobalization ∧ AdelicHilbert90 ∧ UnitaryGroupLatticeProperties ∧ RestrictionToUnitaryGroup ∧ UnitaryCharacterExtension ∧ UnitaryFormsSpannedByQuaternionic ∧ UnitaryGroupTwoDatumExists ∧ QuadraticCharacterUnramified ∧ UNm ∧ WeightTwoTotallyRealBaseChangeCuspidal :=
  ⟨flG, proj, quaternion_fixed_vector_globalization, hil, uSoft, uRes, uExt, uSpan, uDat, quadraticCharacterUnramified_holds, uNm, totallyRealBaseChangeCuspidal_holds⟩
end QuaternionJacquetLanglands.U
end
section
namespace HilbertGaloisRepresentation.A.M
theorem auxiliaryStatements_hold : AllAdelicUnitaryGroupFacts := HilbertGaloisRepresentation.A.adelicUnitaryGroupFacts_of_strongApproximation QuaternionJacquetLanglands.U.hil QuaternionJacquetLanglands.U.uSoft QuaternionJacquetLanglands.U.uRes QuaternionJacquetLanglands.U.uSpan QuaternionJacquetLanglands.U.sa
theorem notDet : NotDet := HilbertGaloisRepresentation.A.notDet QuaternionJacquetLanglands.U.uSoft QuaternionJacquetLanglands.U.uRes QuaternionJacquetLanglands.U.one
theorem crisU (h : GaloisRepSteinbergPlace) : UnitaryGaloisRepCrystalline := HilbertGaloisRepresentation.A.crystalline_unitary_of_crystallineLimit auxiliaryStatements_hold genL int (levelRaising_of_satakeRatio genL) h (crLim' PerfectRingCohomology.boxCrystallineQuotientExists_holds)
theorem gu0 (h : GaloisRepSupercuspidalPlace) : EigenformGaloisRepresentation := HilbertGaloisRepresentation.A.gu0 UnitarySimilitudeShimura.lim auxiliaryStatements_hold genL int (fs scLoc) h
theorem aeS : AeS := HilbertGaloisRepresentation.A.aeS QuaternionJacquetLanglands.U.quaternion_fixed_vector_globalization QuaternionJacquetLanglands.U.uRes
theorem g0 (h : GaloisRepSupercuspidalPlace) : G0 := HilbertGaloisRepresentation.A.g0 QuaternionJacquetLanglands.U.uRes auxiliaryStatements_hold notDet (gu0 h) eigSat aeS QuaternionJacquetLanglands.U.uSoft
open CyclicBaseChange.T in
theorem locT : SplitPlaceLocalDictionary := HilbertGaloisRepresentation.A.splitPlaceLocalDictionary_holds op.core.gl op.op4.op3.supercuspidalCorrespondenceExists_holds op.op4.op3.recS op.op4.op3.recT QuaternionJacquetLanglands.U.quaternion_fixed_vector_globalization QuaternionJacquetLanglands.U.uRes
open CyclicBaseChange.T in
theorem inT : InT := HilbertGaloisRepresentation.A.inT op.core.gl op.op4.op3.supercuspidalCorrespondenceExists_holds op.op4.op3.recS op.op4.op3.recT QuaternionJacquetLanglands.U.quaternion_fixed_vector_globalization QuaternionJacquetLanglands.U.uRes
theorem fld : ClassFieldCompletionExtension := HilbertGaloisRepresentation.A.fld AutomorphicTensorProduct.fl UnitarySimilitudeShimura.stQ QuaternionJacquetLanglands.U.exQ
open CyclicBaseChange.T in
theorem upT (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) : UpT := HilbertGaloisRepresentation.A.upT op.core.gl op.op4.op3.X2' QuaternionJacquetLanglands.U.totallyRealBaseChangeCuspidal_holds ji QuaternionJacquetLanglands.U.ss QuaternionJacquetLanglands.U.uRes QuaternionJacquetLanglands.U.quaternion_fixed_vector_globalization
theorem key (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) (h : GaloisRepSupercuspidalPlace) : Key := HilbertGaloisRepresentation.A.key QuaternionJacquetLanglands.U.uRes (g0 h) locT aeS fld (upT ji)
theorem galU (gj : QuaternionJacquetLanglands.QuaternionToGL2Transfer) (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) (h : GaloisRepSupercuspidalPlace) : UnitaryGaloisCompatibilityAwayFromL := HilbertGaloisRepresentation.A.galoisRep_unitary_of_split_inert_dictionaries gj (g0 h) locT inT (key ji h)
end HilbertGaloisRepresentation.A.M
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
namespace InertEulerFactor
open RamanujanSelberg SolubleTowers SolubleTowers.E1
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open RamanujanSelberg.RamificationInertiaTransport (oi)
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
theorem exists_over (v : Pl K) : ∃ w : Pl K', w.under (𝓞 K) = v := by
  have hm := v.isMaximal
  have hp := v.isPrime
  obtain ⟨Q, hQ, hl⟩ := (Ideal.nonempty_primesOver (S := 𝓞 K') v.asIdeal).some.2 |> fun h => (⟨_, h.1, h.2⟩ : ∃ Q : Ideal (𝓞 K'), Q.IsPrime ∧ Q.LiesOver v.asIdeal)
  exact ⟨⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, HeightOneSpectrum.ext hl.over.symm⟩
theorem irreducible_of_isBaseChange {f : Form K} {g : Form K'} (hb : SolubleTowers.IsWeakBaseChange f g) : CuspFormRestatements.Irr f := by
  filter_upwards [ev_over hb] with v hv
  obtain ⟨w, hw⟩ := exists_over (K' := K') v
  obtain ⟨a, h1, -⟩ := hv w hw
  exact ⟨a, hw ▸ h1⟩
theorem restated_isBaseChange_of_isBaseChange {f : Form K} {g : Form K'} (hb : SolubleTowers.IsWeakBaseChange f g) : CuspFormRestatements.IsBC f g := by
  have := CyclicBaseChange.UnitaryStrongMultiplicityOne.neBot (F := K')
  obtain ⟨w, a, h1, h2⟩ := hb.exists
  refine ⟨?_, ?_⟩
  · have c := h2.1
    rw [Multiset.card_map] at c
    exact c.symm.trans h1.1
  · filter_upwards [hb] with w ⟨a, h1, h2⟩ a' ha'
    rw [sat_uniq f ha' h1]
    exact h2
theorem isBaseChange_of_restated {f : Form K} {g : Form K'} (hf : CuspFormRestatements.Irr f) (hb : CuspFormRestatements.IsBC f g) : SolubleTowers.IsWeakBaseChange f g := by
  filter_upwards [ev_under hf, hb.2] with w ⟨a, ha⟩ h
  exact ⟨a, ha, h a ha⟩
theorem not_isBaseChange_of_selfTwist [IsGalois K K'] (hp : (Module.finrank K K').Prime) {f : Form K} (u : SolubleTowers.IsAlmostEverywhereUnramifiedForm f) {g : Form K'}
    {η : (K' ≃ₐ[K] K') →* ℂˣ} (hη : η ≠ 1) (hb : SolubleTowers.IsWeakBaseChange f g) (hs : CuspFormRestatements.SelfTwist f η) : False := by
  have T := SolubleTowers.M.automorphicTransferInputs_holds
  obtain ⟨k, k', _, _, _, s, σ, hle, hi, hc, -, -, -, hCy⟩ := SolubleTowers.modelsInAlgClosure_of_towers SolubleTowers.twF K K'
  obtain ⟨t, τ, η', C⟩ := hCy inferInstance hp
  obtain ⟨p1, -, -, -, -⟩ := SolubleTowers.plD SolubleTowers.M.I k k' C.le hi
  obtain ⟨π, d1⟩ := dn_ex T f
  obtain ⟨π', d2⟩ := dn_ex T g
  have hG := formParametersMatchAE_of_unramified_ae d1 u
  have hbu : BU π π' := baseChange_of_isWeakBaseChange d1 d2 hb
  obtain ⟨plF, hF, fwF, -⟩ := RamificationInertiaTransport.tr2 T.tr s
  obtain ⟨plK, hK, fwK, -⟩ := RamificationInertiaTransport.tr2 T.tr σ
  have hc' : ∀ x, σ.symm (algebraMap K K' x) = algebraMap k k' (s.symm x) := fun x => by
    apply σ.injective
    rw [hc, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  have hF' := asIdeal_place_symm_eq_comap s plF hF
  have hK' := asIdeal_place_symm_eq_comap σ plK hK
  obtain ⟨p, dp⟩ := fwF π
  obtain ⟨p', dp'⟩ := fwK π'
  have a : MatchedPlacesParameters plF π p := ⟨dp.hsph, dp.hsat⟩
  have b : MatchedPlacesParameters plK π' p' := ⟨dp'.hsph, dp'.hsat⟩
  have hw : BU p p' := baseChange_of_matchedPlacesParameters s.symm σ.symm hc' plF.symm plK.symm hF' hK' a.symm b.symm hbu
  refine no_pole C hp p p' ((baseChange_iff_weakBaseChange T C.le p1).1 hw) ?_
  have e := plF.symm.injective.tendsto_cofinite.eventually ((prim_of_st hp hη hs).and hG)
  filter_upwards [e] with v ⟨h, hS⟩ w hw hf
  have hu := RamificationInertiaTransport.under_placeTransport s σ hc plF plK hF hK (plK.symm w)
  rw [Equiv.apply_symm_apply] at hu
  have h1 : (plK.symm w).under (𝓞 K) = plF.symm v := by
    apply plF.injective
    rw [← hu, Equiv.apply_symm_apply]
    exact (p1 w).1.symm.trans (BaseChangeAndInduction.mem_placesOver₆.1 hw)
  have hfd : (plK (plK.symm w)).asIdeal.inertiaDeg (𝓞 k) = (plK.symm w).asIdeal.inertiaDeg (𝓞 K) := by
    rw [hK]; exact RamificationInertiaTransport.f_eq s σ hc _
  rw [Equiv.apply_symm_apply] at hfd
  obtain ⟨ζ, hz, hst⟩ := h (plK.symm w) h1 (by rw [← hfd, ← (p1 w).2]; exact hf)
  refine ⟨ζ, hz, ?_⟩
  have e2 := a.2 _ (d1 _ _ hS).1
  rw [Equiv.apply_symm_apply] at e2
  rw [satake_singleton_ofUnitaryCusp₂, e2]
  exact hst _ hS
end InertEulerFactor
open InertEulerFactor in
theorem arthurClozel_one_extension (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
    (hp : (Module.finrank K K').Prime) (h : CyclicBaseChangeConclusions K K') : RamanujanSelberg.BaseChangeExists K K' ∧ RamanujanSelberg.C1 K K' ∧
    (∀ f : RamanujanSelberg.Form K, CuspFormRestatements.Irr f → ∀ η : (K' ≃ₐ[K] K') →* ℂˣ, η ≠ 1 →
      ((∃ g : RamanujanSelberg.Form K', CuspFormRestatements.IsBC f g) ↔ ¬ CuspFormRestatements.SelfTwist f η)) ∧
    ∀ g : RamanujanSelberg.Form K', CuspFormRestatements.Irr g → CuspFormRestatements.GalInv K g → ∃ f : RamanujanSelberg.Form K, CuspFormRestatements.Irr f ∧ CuspFormRestatements.IsBC f g := by
  obtain ⟨c1, c6⟩ := h.1 (tower hp)
  obtain ⟨cr, -⟩ := h.2 inferInstance hp
  refine ⟨c6, c1, fun f hf η hη => ?_, fun g hg hi => ?_⟩
  · have e1 : (∃ g : RamanujanSelberg.Form K', CuspFormRestatements.IsBC f g) ↔ ∃ g : RamanujanSelberg.Form K', SolubleTowers.IsWeakBaseChange f g :=
      ⟨fun ⟨g, b⟩ => ⟨g, isBaseChange_of_restated hf b⟩, fun ⟨g, b⟩ => ⟨g, restated_isBaseChange_of_isBaseChange b⟩⟩
    rw [e1]
    constructor
    · rintro ⟨g, hb⟩ hs
      exact not_isBaseChange_of_selfTwist hp hf hη hb hs
    · intro hn
      rcases cr.1 f hf with ⟨a, -⟩ | ⟨⟨g, a⟩, -⟩
      · exact a
      · exact absurd (selfTwist_of_automorphicInduction hp a η) hn
  · obtain ⟨f, hb⟩ := ((cr.2 g hg).1).1 (inv_of_gal hi)
    exact ⟨f, irreducible_of_isBaseChange hb, restated_isBaseChange_of_isBaseChange hb⟩
theorem arthurClozel_of_baseChangeAny (h : BaseChangeAny) : CuspFormRestatements.ArthurClozel := by
  intro K K' _ _ _ _ _ _ hp
  exact arthurClozel_one_extension K K' hp (h K K')
end CyclicBaseChange
end
end
