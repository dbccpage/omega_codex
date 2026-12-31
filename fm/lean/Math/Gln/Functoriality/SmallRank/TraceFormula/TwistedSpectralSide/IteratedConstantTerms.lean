import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.IwasawaDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.CuspidalData
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.Smoothing
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.Injectivity
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.InvariantFamilies
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.IteratedInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.SplitCentre
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
section
open MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.IteratedConstantTerm
open SymplecticTransfer ConstantTermBlocks
theorem integrable_prod_of_ae_mem_compact {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    (μ : Measure X) (μ' : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {C1 : Set X} {C2 : Set Y}
    (h1 : IsCompact C1) (h2 : IsCompact C2) (a1 : ∀ᵐ x ∂μ, x ∈ C1) (a2 : ∀ᵐ y ∂μ', y ∈ C2) {g : X × Y → ℂ}
    (hg : Continuous g) : Integrable g (μ.prod μ') := by
  obtain ⟨C, hC⟩ := (h1.prod h2).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a1, Measure.quasiMeasurePreserving_snd.ae a2] with p p1 p2
  exact hC p ⟨p1, p2⟩
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ U V : Subgroup H} [Countable Γ]
  [LocallyCompactSpace U] [LocallyCompactSpace V] [LocallyCompactSpace (U.subgroupOf V)]
  {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [FirstCountableTopology A] [LocallyCompactSpace A]
  {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [T2Space W]
  [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W] {Γ' W0 : Subgroup W} [Countable Γ']
  [LocallyCompactSpace W0]
theorem avg_conj (ι : H →* A) {f : A → ℂ} (hΓ : ∀ γ ∈ Γ, ∀ x, f (ι γ * x) = f x) {ν E} (q : IsQ Γ U ν E) {δ : H}
    (hδ : δ ∈ Γ) (n1 : ∀ u ∈ U, δ⁻¹ * u * δ ∈ U) (n2 : ∀ u ∈ U, δ * u * δ⁻¹ ∈ U) (x : A) :
    ∫ u in E, f (ι u.1 * (ι δ * x)) ∂ν = ∫ u in E, f (ι u.1 * x) ∂ν := by
  have := q.conj (f := fun h => f (ι h * x)) (fun γ h _ u => by rw [map_mul, mul_assoc, hΓ γ h]) hδ n1 n2
  refine Eq.trans (integral_congr_ae (.of_forall fun u => ?_)) this
  show f (ι u.1 * (ι δ * x)) = f (ι (δ⁻¹ * u.1 * δ) * x)
  rw [← hΓ δ hδ (ι (δ⁻¹ * u.1 * δ) * x)]
  simp [mul_assoc]
theorem iterated_integral_eq_zero_of_integral_eq_zero (ι : H →* A) (hι : Continuous ι) (j : W →* A) (hj : Continuous j) {f : A → ℂ} (hf : Continuous f)
    (hΓ : ∀ γ ∈ Γ, ∀ x, f (ι γ * x) = f x) {ν E} (q : IsQ Γ U ν E) {ν2 E2} (q2 : IsQ Γ V ν2 E2)
    {ν' E'} (q' : IsQ Γ' W0 ν' E') (hle : U ≤ V) (hnorm : ∀ v ∈ V, ∀ u ∈ U, v * u * v⁻¹ ∈ U)
    (hwu : ∀ w ∈ W0, ∀ u ∈ U, ∃ u' ∈ U, j w * ι u = ι u' * j w)
    (hvw : ∀ v ∈ V, ∃ u ∈ U, ∃ w ∈ W0, ι v = ι u * j w)
    (hcomm : ∀ w ∈ W0, ∀ w' ∈ W0, j w * j w' = j w' * j w)
    (hγ : ∀ γ ∈ Γ', γ ∈ W0 → ∃ δ ∈ Γ, (∀ u ∈ U, δ⁻¹ * u * δ ∈ U) ∧ (∀ u ∈ U, δ * u * δ⁻¹ ∈ U) ∧ j γ = ι δ)
    (hz : ∀ y, ∫ v in E2, f (ι v.1 * y) ∂ν2 = 0) (y : A) :
    ∫ w in E', ∫ u in E, f (ι u.1 * (j w.1 * y)) ∂ν ∂ν' = 0 := by
  have : Countable (Γ.subgroupOf V) := Function.Injective.countable
    (f := fun x : Γ.subgroupOf V => (⟨x.1.1, Subgroup.mem_subgroupOf.1 x.2⟩ : Γ))
    fun a b e => Subtype.ext (Subtype.ext (congrArg (fun z : Γ => z.1) e))
  have := q.fin
  have := q2.fin
  have := q'.fin
  have := q.1
  have := q2.1
  let Ψ : A → ℂ := fun x => ∫ u in E, f (ι u.1 * x) ∂ν
  have cΨ : Continuous Ψ := q.cont (f := fun x u => f (ι u.1 * x)) (hf.comp
    ((hι.comp (continuous_subtype_val.comp continuous_snd)).mul continuous_fst))
  have fΓ : ∀ x, ∀ γ ∈ Γ, γ ∈ U → ∀ u, f (ι (γ * u) * x) = f (ι u * x) := fun x γ h _ u => by
    rw [map_mul, mul_assoc, hΓ γ h]
  have h1 : ∀ u0 ∈ U, ∀ x, Ψ (ι u0 * x) = Ψ x := fun u0 h x => by
    have := q.right (f := fun h => f (ι h * x)) (fΓ x) h
    simp only [map_mul, mul_assoc] at this
    exact this
  have h2' : ∀ δ ∈ Γ, (∀ u ∈ U, δ⁻¹ * u * δ ∈ U) → (∀ u ∈ U, δ * u * δ⁻¹ ∈ U) → ∀ x, Ψ (ι δ * x) = Ψ x :=
    fun δ hδ n1 n2 x => avg_conj ι hΓ q hδ n1 n2 x
  have h2 : ∀ δ ∈ Γ, δ ∈ V → ∀ x, Ψ (ι δ * x) = Ψ x := fun δ hδ hV x => h2' δ hδ (fun u hu => by
      simpa using hnorm _ (inv_mem hV) u hu) (fun u hu => hnorm _ hV u hu) x
  have avg : ∀ x, ∫ u in E, Ψ (ι u.1 * x) ∂ν = Ψ x := fun x => by
    simp only [h1 _ (Subtype.property _)]
    simp [Measure.real, q.2.2.1]
  obtain ⟨ν1, E1, q1, e1⟩ := LocalHarmonicAnalysis.Four.exists_isQ_subgroupOf q hle
  have i1 : ∀ x, Integrable (fun u : U => f (ι u.1 * x)) (ν.restrict E) := fun x =>
    q.integrable (hf.comp ((hι.comp continuous_subtype_val).mul continuous_const))
  have i2 : ∀ x, Integrable (fun u : U => Ψ (ι u.1 * x)) (ν.restrict E) := fun x =>
    q.integrable (cΨ.comp ((hι.comp continuous_subtype_val).mul continuous_const))
  have i3 : ∀ x, Integrable (fun u : V => f (ι u.1 * x)) (ν2.restrict E2) := fun x =>
    q2.integrable (hf.comp ((hι.comp continuous_subtype_val).mul continuous_const))
  have i4 : ∀ x, Integrable (fun u : V => Ψ (ι u.1 * x)) (ν2.restrict E2) := fun x =>
    q2.integrable (cΨ.comp ((hι.comp continuous_subtype_val).mul continuous_const))
  have h3 : ∀ y, ∫ v in E2, Ψ (ι v.1 * y) ∂ν2 = 0 := fun y => by
    have cP : Continuous fun v : V => f (ι v.1 * y) - Ψ (ι v.1 * y) := by
      have : Continuous fun v : V => ι v.1 * y := (hι.comp continuous_subtype_val).mul continuous_const
      exact (hf.comp this).sub (cΨ.comp this)
    have := EisensteinContinuation.L.zero_fd (μ := ν2) (D := E2) (f := fun v : V => f (ι v.1 * y) - Ψ (ι v.1 * y)) q2.2.1 q1
      (fun δ hδ u => by
        simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
        refine ⟨fun h => hnorm _ δ.2 _ h, fun h => ?_⟩
        have := hnorm _ (inv_mem δ.2) _ h
        simpa [mul_assoc] using this) cP.measurable (fun δ hδ z => by
        have a := Subgroup.mem_subgroupOf.1 hδ
        simp only [Subgroup.coe_mul, map_mul, mul_assoc, hΓ _ a, h2 _ a δ.2]) (q2.integrable cP) (fun y' => by
        have := e1 (fun h => f (ι h * (ι y'.1 * y)) - Ψ (ι h * (ι y'.1 * y)))
        simp only [Subgroup.coe_mul, map_mul, mul_assoc]
        refine this.trans ?_
        rw [integral_sub (i1 _) (i2 _), avg, sub_self])
    rw [integral_sub (i3 _) (i4 _), hz, zero_sub, neg_eq_zero] at this
    exact this
  have comm : ∀ v ∈ V, ∀ w ∈ W0, ∀ x, Ψ (j w * (ι v * x)) = Ψ (ι v * (j w * x)) := fun v hv w hw x => by
    obtain ⟨u, hu, w1, hw1, e⟩ := hvw v hv
    obtain ⟨u', hu', e'⟩ := hwu w hw u hu
    have a : j w * (ι u * j w1 * x) = ι u' * (j w1 * (j w * x)) := by
      rw [← mul_assoc (j w), ← mul_assoc (j w), e', mul_assoc (ι u'), hcomm w hw w1 hw1]
      simp only [mul_assoc]
    rw [e, a, h1 _ hu', mul_assoc, h1 _ hu]
  let J : A → ℂ := fun y => ∫ w in E', Ψ (j w.1 * y) ∂ν'
  have Jinv : ∀ v ∈ V, ∀ y, J (ι v * y) = J y := fun v hv y => by
    obtain ⟨u, hu, w1, hw1, e⟩ := hvw v hv
    have := q'.right (f := fun h => Ψ (j h * y)) (fun γ hγ' hW x => by
      obtain ⟨δ, d1, d2, d4, d3⟩ := hγ γ hγ' hW
      simp only [map_mul, d3, mul_assoc, h2' δ d1 d2 d4]) hw1
    refine Eq.trans (integral_congr_ae (.of_forall fun w => ?_)) this
    obtain ⟨u', hu', e'⟩ := hwu w.1 w.2 u hu
    show Ψ (j w.1 * (ι v * y)) = Ψ (j (w.1 * w1) * y)
    rw [e, ← mul_assoc (j w.1), ← mul_assoc (j w.1), e', map_mul]
    simp only [mul_assoc]
    rw [h1 _ hu']
  obtain ⟨C2, k2, a2⟩ := q2.ae
  obtain ⟨C', k', a'⟩ := q'.ae
  have cg : Continuous fun p : V × W0 => Ψ (ι p.1.1 * (j p.2.1 * y)) := cΨ.comp
    ((hι.comp (continuous_subtype_val.comp continuous_fst)).mul
      ((hj.comp (continuous_subtype_val.comp continuous_snd)).mul continuous_const))
  have sw := integral_integral_swap (f := fun (v : V) (w : W0) => Ψ (ι v.1 * (j w.1 * y)))
    (integrable_prod_of_ae_mem_compact (ν2.restrict E2) (ν'.restrict E') k2 k' a2 a' cg)
  have e0 : ∫ v in E2, J (ι v.1 * y) ∂ν2 = J y := by
    simp only [Jinv _ (Subtype.property _)]
    simp [Measure.real, q2.2.2.1]
  have e2 : ∫ v in E2, J (ι v.1 * y) ∂ν2 = ∫ v in E2, ∫ w in E', Ψ (ι v.1 * (j w.1 * y)) ∂ν' ∂ν2 :=
    integral_congr_ae (.of_forall fun v => integral_congr_ae (.of_forall fun w => comm _ v.2 _ w.2 _))
  have e3 : J y = 0 := by
    rw [← e0, e2, sw]
    simp only [h3, integral_zero]
  exact e3
end UnitaryTraceFormula.IteratedConstantTerm
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
def bI (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) (g : AutomorphicRepresentationsGL.GA K (Fin (l.m i))) : UnitaryConverseTheorem.L1 K l := Pi.mulSingle i (AutomorphicRepresentationsGL.pj g)
def BlockCoefficientsGelfandEigenvalues (l : UnitaryConverseTheorem.Lev n) {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) : Prop :=
  ∀ (i : Fin l.β.r) (τ : K →+* ℂ) (x : R.B.E),
    (∀ (w : AutomorphicRepresentationsGL.RP K) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (l.m i)) ℝ =>
      ℓ (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jR w g)) x)) →
    (∀ (w : AutomorphicRepresentationsGL.CP K) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (l.m i)) ℂ =>
      ℓ (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jC w g)) x)) →
    ∀ ℓ : R.B.E →L[ℂ] ℂ, HasGelfandEigenvalues (fun g => ℓ (R.B.ρ (bI l i g) x)) τ ((ρ i).inf τ)
def KTd (d : ℕ) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) : Prop := ∀ a, ∃ P : MvPolynomial (KX K n) ℂ, P.totalDegree ≤ d ∧
  ∀ k ∈ ArchimedeanMaximalCompactSet K n, F (a * k) = MvPolynomial.eval (fun x => (kx k x : ℂ)) P
def HUm (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) : Prop := UnitaryConverseTheorem.A.Sm fun g => F (LocalHarmonicAnalysis.FlathNumberField.tG g)
end TwistedTraceFormula.S
namespace TwistedTraceFormula.S
def ExistsNonzeroConstantTermSmooth : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
  (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (lam : (K →+* ℂ) → Multiset ℂ), 1 ≤ n → Lvl J → Hyp J F → HUm F →
  (∀ τ, HasGelfandEigenvalues F τ (lam τ)) → ∃ β : SymplecticTransfer.Blocks n, 2 ≤ β.r ∧ ¬ CTz β F
def CuspidalDataOfConstantTermDegree : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
  (V : Finset (Pl K)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (lam : (K →+* ℂ) → Multiset ℂ) (c : Pl K → ℕ → ℂ) (β : SymplecticTransfer.Blocks n)
  (d : ℕ), 1 ≤ n → Lvl J → (∀ v ∈ V, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n)) → Hyp J F → HUm F → KTd d F →
  (∀ τ, HasGelfandEigenvalues F τ (lam τ)) → HkE V c F → 2 ≤ β.r → ¬ CTz β F → (∀ β', Fine β β' → CTz β' F) →
  ∃ (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))) (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
    (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E), l.β = β ∧ IsInducedRepresentationElement l z R Φ ∧ Trans J V lam c Φ ∧ BlockCoefficientsGelfandEigenvalues l R ∧
      ∀ ℓ : R.B.E →L[ℂ] ℂ, KTd d fun a => ℓ (Φ a)
def InfCharOfConstantTermBlock : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)))
  (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E) (τ : K →+* ℂ) (lam : Multiset ℂ),
  IsInducedRepresentationElement l z R Φ → BlockCoefficientsGelfandEigenvalues l R → FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k Φ) '' ArchimedeanMaximalCompactSet K n)) →
  (∀ (w : AutomorphicRepresentationsGL.RP K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℝ => ℓ (Φ (a * AutomorphicRepresentationsGL.jR w g))) →
  (∀ (w : AutomorphicRepresentationsGL.CP K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℂ => ℓ (Φ (a * AutomorphicRepresentationsGL.jC w g))) →
  (∀ ℓ : R.B.E →L[ℂ] ℂ, HasGelfandEigenvalues (fun a => ℓ (Φ a)) τ lam) →
  (Finset.univ.val.bind fun i => ((ρ i).inf τ).map (· + z i)) = lam
def LevelOfConstantTermDegree : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)))
  (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E) (e : Pl K → ℕ) (d : ℕ), IsInducedRepresentationElement l z R Φ →
  FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k Φ) '' ArchimedeanMaximalCompactSet K n)) → (∀ ℓ : R.B.E →L[ℂ] ℂ, KTd d fun a => ℓ (Φ a)) →
  (∀ h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), (∀ v, GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ LocalPrincipalCongruenceSet v n (e v)) →
    ∀ a, Φ (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n))) = Φ a) → ∀ i, HasLevelAndKTypeDegree e d (ρ i)
def TwLvl' : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (z : ℂ) (e : Pl K → ℕ) (d : ℕ),
  HasLevelAndKTypeDegree e d π → HasLevelAndKTypeDegree e d (π.twAbs z)
def EigToDat' : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
  (V : Finset (Pl K)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (lam : (K →+* ℂ) → Multiset ℂ) (c : Pl K → ℕ → ℂ) (d : ℕ),
  1 ≤ n → Lvl J → (∀ v ∈ V, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n)) → Hyp J F → HUm F → KTd d F → (∀ τ, HasGelfandEigenvalues F τ (lam τ)) →
  (∀ v ∈ V, ∀ k ∈ Finset.Icc 1 n, ∀ a : AutomorphicRepresentationsGL.GA K (Fin n), hR v k (fun x => F (a.1, x)) a.2 = c v k * F a) →
  ∃ B : AutomorphicTensorProduct.Isob K, 2 ≤ Multiset.card B ∧ AutomorphicTensorProduct.rank B = n ∧ (∀ τ, (B.bind fun π => π.f.inf τ) = lam τ) ∧
    (∀ v ∈ V, AutomorphicTensorProduct.SphI B v ∧ ∀ k ∈ Finset.Icc 1 n, c v k = UnitaryTraceFormula.ev v n k (AutomorphicTensorProduct.satI B v)) ∧
    (∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n) → AutomorphicTensorProduct.SphI B v) ∧
    ∀ e : Pl K → ℕ, (∀ v, LocalPrincipalCongruenceSet v n (e v) ⊆ J v) → ∀ π ∈ B, HasLevelAndKTypeDegree e d π.f
end TwistedTraceFormula.S
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
def SmJ {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (f : H → ℂ) : Prop :=
  ∀ a : H, AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) 𝕜 => f (a * j g)
def BlockDiagonalMatrices₃ {𝕜 : Type} [RCLike 𝕜] (β : SymplecticTransfer.Blocks n) : Set (GL (Fin n) 𝕜) := {g | ∀ a b, β.blk a ≠ β.blk b → g.val a b = 0}
def BlockUnipotentMatrices₂ {𝕜 : Type} [RCLike 𝕜] (β : SymplecticTransfer.Blocks n) : Set (GL (Fin n) 𝕜) :=
  {g | (∀ a b, β.blk b < β.blk a → g.val a b = 0) ∧ ∀ a b, β.blk a = β.blk b → g.val a b = if a = b then 1 else 0}
def BlockDiagonalCommutingPoints {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (β : SymplecticTransfer.Blocks n) (j : GL (Fin n) 𝕜 →* H) : Set H :=
  {x | ∃ o m, m ∈ BlockDiagonalMatrices₃ β ∧ x = o * j m ∧ ∀ g, o * j g = j g * o}
def blockIndexEmbedding (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) (a : Fin (l.m i)) : Fin n := ((l.e i).symm a).1
def blkEq (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) : {a // l.β.blk a = i} ⊕ {a // ¬ l.β.blk a = i} ≃ Fin n :=
  Equiv.sumCompl _
def blockGLEmbedding {𝕜 : Type} [RCLike 𝕜] (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) : GL (Fin (l.m i)) 𝕜 →* GL (Fin n) 𝕜 :=
  (Units.map ((reindexAlgEquiv 𝕜 𝕜 (blkEq l i)).toRingEquiv.toMonoidHom.comp
    { toFun := fun M => fromBlocks M 0 0 1
      map_one' := fromBlocks_one
      map_mul' := fun M N => by rw [fromBlocks_multiply]; simp })).comp (l.r 𝕜 i)
end TwistedTraceFormula.S
namespace TwistedTraceFormula.S
open Complex (I)
def LieG : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (f f' : H → ℂ)
  (X Y : Matrix (Fin n) (Fin n) 𝕜) (r : ℝ) (c : ℂ), SmJ j f → SmJ j f' →
  SmJ j (AutomorphicRepresentationsGL.lieDerivativeAlong j X f) ∧ AutomorphicRepresentationsGL.lieDerivativeAlong j X (f + f') = AutomorphicRepresentationsGL.lieDerivativeAlong j X f + AutomorphicRepresentationsGL.lieDerivativeAlong j X f' ∧
  AutomorphicRepresentationsGL.lieDerivativeAlong j X (c • f) = c • AutomorphicRepresentationsGL.lieDerivativeAlong j X f ∧ AutomorphicRepresentationsGL.lieDerivativeAlong j (X + Y) f = AutomorphicRepresentationsGL.lieDerivativeAlong j X f + AutomorphicRepresentationsGL.lieDerivativeAlong j Y f ∧
  AutomorphicRepresentationsGL.lieDerivativeAlong j ((r : 𝕜) • X) f = (r : ℂ) • AutomorphicRepresentationsGL.lieDerivativeAlong j X f ∧
  AutomorphicRepresentationsGL.lieDerivativeAlong j X (AutomorphicRepresentationsGL.lieDerivativeAlong j Y f) - AutomorphicRepresentationsGL.lieDerivativeAlong j Y (AutomorphicRepresentationsGL.lieDerivativeAlong j X f) = AutomorphicRepresentationsGL.lieDerivativeAlong j (X * Y - Y * X) f
def GelfandTraceRightTranslate : Prop := ∀ (n : ℕ) (H : Type) [Group H] (m : ℕ) (f : H → ℂ),
  (∀ (j : GL (Fin n) ℝ →* H) (k : GL (Fin n) ℝ), SmJ j f →
    gelfandInvariantTrace (eR j) m (fun x => f (x * j k)) = fun x => gelfandInvariantTrace (eR j) m f (x * j k)) ∧
  ∀ (s : ℂ) (j : GL (Fin n) ℂ →* H) (k : GL (Fin n) ℂ), (s = I ∨ s = -I) → SmJ j f →
    gelfandInvariantTrace (eH s j) m (fun x => f (x * j k)) = fun x => gelfandInvariantTrace (eH s j) m f (x * j k)
def PEq {𝕜 : Type} [RCLike 𝕜] (χ : Fin n → 𝕜 → ℂ) (f : GL (Fin n) 𝕜 → ℂ) : Prop :=
  ∀ b g : GL (Fin n) 𝕜, b.val.BlockTriangular id → f (b * g) =
    (∏ a, χ a (b.val a a) * (‖b.val a a‖ : ℂ) ^ ((Module.finrank ℝ 𝕜 : ℂ) * AutomorphicRepresentationsGL.rhoB n a)) * f g
def PrincipalSeriesRealAction : Prop := ∀ (n : ℕ) (e : Fin n → ℕ) (u : Fin n → ℂ) (f : GL (Fin n) ℝ → ℂ) (a b : Fin n),
  SmJ (MonoidHom.id _) f → PEq (fun i => AutomorphicRepresentationsGL.chR (e i) (u i)) f →
  PEq (fun i => AutomorphicRepresentationsGL.chR (e i) (u i)) (eR (MonoidHom.id _) a b f) ∧ (a < b → eR (MonoidHom.id _) a b f 1 = 0) ∧
  eR (MonoidHom.id _) a a f 1 = (u a + AutomorphicRepresentationsGL.rhoB n a) * f 1
def PrincipalSeriesComplexAction : Prop := ∀ (n : ℕ) (p : Fin n → ℤ × ℂ) (s : ℂ) (f : GL (Fin n) ℂ → ℂ) (a b : Fin n), (s = I ∨ s = -I) →
  SmJ (MonoidHom.id _) f → PEq (fun i => AutomorphicRepresentationsGL.chC (p i).1 (p i).2) f →
  PEq (fun i => AutomorphicRepresentationsGL.chC (p i).1 (p i).2) (eH s (MonoidHom.id _) a b f) ∧ (a < b → eH s (MonoidHom.id _) a b f 1 = 0) ∧
  eH s (MonoidHom.id _) a a f 1 = ((p a).2 + (if s = -I then 1 else -1) * ((p a).1 : ℂ) / 2 + AutomorphicRepresentationsGL.rhoB n a) * f 1
def RealTwistIdentity : Prop := ∀ (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) ℝ →* H) (φ f : H → ℂ) (σ : ℂ) (a b : Fin n),
  (∀ x g, φ (x * j g) = φ x * ((|g.val.det| : ℝ) : ℂ) ^ σ) → SmJ j f →
  SmJ j (fun x => φ x * f x) ∧
  eR j a b (fun x => φ x * f x) = fun x => φ x * (eR j a b f x + (if a = b then σ else 0) * f x)
def ComplexTwistIdentity : Prop := ∀ (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) ℂ →* H) (φ f : H → ℂ) (σ s : ℂ) (a b : Fin n),
  (s = I ∨ s = -I) → (∀ x g, φ (x * j g) = φ x * ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 * σ)) → SmJ j f →
  SmJ j (fun x => φ x * f x) ∧
  eH s j a b (fun x => φ x * f x) = fun x => φ x * (eH s j a b f x + (if a = b then σ else 0) * f x)
def TwP : Prop := ∀ (n : ℕ) (σ : ℂ), (∀ (e : Fin n → ℕ) (u : Fin n → ℂ) (f : GL (Fin n) ℝ → ℂ),
    f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite (fun i => AutomorphicRepresentationsGL.chR (e i) (u i)) →
    (fun g => ((|g.val.det| : ℝ) : ℂ) ^ σ * f g) ∈ AutomorphicRepresentationsGL.principalSeriesKFinite (fun i => AutomorphicRepresentationsGL.chR (e i) (u i + σ))) ∧
  ∀ (p : Fin n → ℤ × ℂ) (f : GL (Fin n) ℂ → ℂ), f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite (fun i => AutomorphicRepresentationsGL.chC (p i).1 (p i).2) →
    (fun g => ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 * σ) * f g) ∈ AutomorphicRepresentationsGL.principalSeriesKFinite (fun i => AutomorphicRepresentationsGL.chC (p i).1 ((p i).2 + σ))
end TwistedTraceFormula.S
namespace TwistedTraceFormula.S
open Complex (I)
def RaiseVan : Prop := ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (H : Type) [Group H],
  (∀ (j : GL (Fin n) ℝ →* H) (f : H → ℂ), (∀ u ∈ BlockUnipotentMatrices₂ β, ∀ x, f (j u * x) = f x) →
    ∀ a b, β.blk a < β.blk b → ∀ x ∈ BlockDiagonalCommutingPoints β j, eR j a b f x = 0) ∧
  (∀ (s : ℂ) (j : GL (Fin n) ℂ →* H) (f : H → ℂ), (∀ u ∈ BlockUnipotentMatrices₂ β, ∀ x, f (j u * x) = f x) →
    ∀ a b, β.blk a < β.blk b → ∀ x ∈ BlockDiagonalCommutingPoints β j, eH s j a b f x = 0) ∧
  (∀ (j : GL (Fin n) ℝ →* H) (f : H → ℂ), (∀ x ∈ BlockDiagonalCommutingPoints β j, f x = 0) →
    ∀ a b, β.blk a = β.blk b → ∀ x ∈ BlockDiagonalCommutingPoints β j, eR j a b f x = 0) ∧
  (∀ (s : ℂ) (j : GL (Fin n) ℂ →* H) (f : H → ℂ), (∀ x ∈ BlockDiagonalCommutingPoints β j, f x = 0) →
    ∀ a b, β.blk a = β.blk b → ∀ x ∈ BlockDiagonalCommutingPoints β j, eH s j a b f x = 0)
def BlockOperatorRestriction : Prop := ∀ (n : ℕ) (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) (H : Type) [Group H],
  (∀ (j : GL (Fin n) ℝ →* H) (F : H → ℂ) (x : H) (a b : Fin (l.m i)) (g : GL (Fin (l.m i)) ℝ),
    eR j (blockIndexEmbedding l i a) (blockIndexEmbedding l i b) F (x * j (blockGLEmbedding l i g)) =
      eR (MonoidHom.id _) a b (fun g' => F (x * j (blockGLEmbedding l i g'))) g) ∧
  ∀ (s : ℂ) (j : GL (Fin n) ℂ →* H) (F : H → ℂ) (x : H) (a b : Fin (l.m i)) (g : GL (Fin (l.m i)) ℂ),
    eH s j (blockIndexEmbedding l i a) (blockIndexEmbedding l i b) F (x * j (blockGLEmbedding l i g)) =
      eH s (MonoidHom.id _) a b (fun g' => F (x * j (blockGLEmbedding l i g'))) g
def IndLev : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)))
  (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E), IsInducedRepresentationElement l z R Φ →
  (∀ (w : AutomorphicRepresentationsGL.RP K) (u : GL (Fin n) ℝ) (x : AutomorphicRepresentationsGL.GA K (Fin n)), u ∈ BlockUnipotentMatrices₂ l.β → Φ (AutomorphicRepresentationsGL.jR w u * x) = Φ x) ∧
  (∀ (w : AutomorphicRepresentationsGL.CP K) (u : GL (Fin n) ℂ) (x : AutomorphicRepresentationsGL.GA K (Fin n)), u ∈ BlockUnipotentMatrices₂ l.β → Φ (AutomorphicRepresentationsGL.jC w u * x) = Φ x) ∧
  (∀ (w : AutomorphicRepresentationsGL.RP K) (i : Fin l.β.r) (x : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), x.1.1 w ∈ BlockDiagonalMatrices₃ l.β →
    ∃ (ℓ' : R.B.E →L[ℂ] ℂ) (v : R.B.E), ∀ g, ℓ (Φ (x * AutomorphicRepresentationsGL.jR w (blockGLEmbedding l i g))) =
      ((|g.val.det| : ℝ) : ℂ) ^ (z i + halfModulusExponent₃ l i) * ℓ' (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jR w g)) v)) ∧
  ∀ (w : AutomorphicRepresentationsGL.CP K) (i : Fin l.β.r) (x : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), x.1.2 w ∈ BlockDiagonalMatrices₃ l.β →
    ∃ (ℓ' : R.B.E →L[ℂ] ℂ) (v : R.B.E), ∀ g, ℓ (Φ (x * AutomorphicRepresentationsGL.jC w (blockGLEmbedding l i g))) =
      ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 * (z i + halfModulusExponent₃ l i)) * ℓ' (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jC w g)) v)
def BinomialMatrixPower : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ι : Type) [Fintype ι] [DecidableEq ι]
  (E : ι → ι → Module.End ℂ V) (σ : ℂ) (t : ℕ) (a b : ι),
  MatrixPowerCommutators.pwL (fun a c => E a c + if a = c then σ • 1 else 0) t a b =
    ∑ k ∈ Finset.range (t + 1), ((t.choose k : ℂ) * σ ^ (t - k)) • MatrixPowerCommutators.pwL E k a b
end TwistedTraceFormula.S
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
open Complex (I)
structure IsGeneralLinearLieAction {n : ℕ} {H : Type} (Op : Fin n → Fin n → (H → ℂ) → (H → ℂ)) (S : (H → ℂ) → Prop) : Prop where
  zero : S 0
  add : ∀ f g, S f → S g → S (f + g)
  smul : ∀ (c : ℂ) f, S f → S (c • f)
  cl : ∀ a b f, S f → S (Op a b f)
  op_add₂ : ∀ a b f g, S f → S g → Op a b (f + g) = Op a b f + Op a b g
  lsmul : ∀ a b (c : ℂ) f, S f → Op a b (c • f) = c • Op a b f
  comm : ∀ a b c d f, S f → Op a b (Op c d f) - Op c d (Op a b f) =
    (if b = c then Op a d f else 0) - (if d = a then Op c b f else 0)
def RealComplexGeneralLinearLieAction : Prop := ∀ (n : ℕ) (H : Type) [Group H],
  (∀ j : GL (Fin n) ℝ →* H, IsGeneralLinearLieAction (eR j) (SmJ j)) ∧
  ∀ (s : ℂ) (j : GL (Fin n) ℂ →* H), (s = I ∨ s = -I) → IsGeneralLinearLieAction (eH s j) (SmJ j)
end TwistedTraceFormula.S
end
end
section
open Finset PowerSeries
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
variable {n : ℕ} {H : Type} {Op : Fin n → Fin n → (H → ℂ) → (H → ℂ)} {S : (H → ℂ) → Prop}
theorem IsGeneralLinearLieAction.and (G : IsGeneralLinearLieAction Op S) {P : (H → ℂ) → Prop} (p0 : P 0) (padd : ∀ f g, P f → P g → P (f + g))
    (psmul : ∀ (c : ℂ) f, P f → P (c • f)) (pcl : ∀ a b f, S f → P f → P (Op a b f)) :
    IsGeneralLinearLieAction Op (fun f => S f ∧ P f) where
  zero := ⟨G.zero, p0⟩
  add f g hf hg := ⟨G.add f g hf.1 hg.1, padd f g hf.2 hg.2⟩
  smul c f hf := ⟨G.smul c f hf.1, psmul c f hf.2⟩
  cl a b f hf := ⟨G.cl a b f hf.1, pcl a b f hf.1 hf.2⟩
  op_add₂ a b f g hf hg := G.op_add₂ a b f g hf.1 hg.1
  lsmul a b c f hf := G.lsmul a b c f hf.1
  comm a b c d f hf := G.comm a b c d f hf.1
def IsGeneralLinearLieAction.V (G : IsGeneralLinearLieAction Op S) : Submodule ℂ (H → ℂ) where
  carrier := {f | S f}
  add_mem' {f g} hf hg := G.add f g hf hg
  zero_mem' := G.zero
  smul_mem' c f hf := G.smul c f hf
def IsGeneralLinearLieAction.E (G : IsGeneralLinearLieAction Op S) (a b : Fin n) : Module.End ℂ G.V where
  toFun v := ⟨Op a b v, G.cl a b v v.2⟩
  map_add' v w := Subtype.ext (G.op_add₂ a b v w v.2 w.2)
  map_smul' c v := Subtype.ext (G.lsmul a b c v v.2)
theorem IsGeneralLinearLieAction.comm' (G : IsGeneralLinearLieAction Op S) : MatrixPowerCommutators.Comm G.E := by
  intro a b c d
  ext v : 2
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_sub]
  rw [show ((G.E a b (G.E c d v) : G.V) : H → ℂ) = Op a b (Op c d v) from rfl,
    show ((G.E c d (G.E a b v) : G.V) : H → ℂ) = Op c d (Op a b v) from rfl, G.comm a b c d v v.2]
  split_ifs <;> rfl
theorem IsGeneralLinearLieAction.coe_pwL_eq_pw (G : IsGeneralLinearLieAction Op S) (m : ℕ) : ∀ (a b : Fin n) (v : G.V), ((MatrixPowerCommutators.pwL G.E m a b v : G.V) : H → ℂ) = pw Op m a b v := by
  induction m with
  | zero => intro a b v; simp only [MatrixPowerCommutators.pwL, pw]; split_ifs <;> rfl
  | succ m ih =>
    intro a b v
    simp only [MatrixPowerCommutators.pwL, pw, LinearMap.sum_apply, Module.End.mul_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show ((G.E a c (MatrixPowerCommutators.pwL G.E m c b v) : G.V) : H → ℂ) = Op a c (MatrixPowerCommutators.pwL G.E m c b v) from rfl, ih]
def EbO (Op : Fin n → Fin n → (H → ℂ) → (H → ℂ)) {κ : Type} [LinearOrder κ] (blk : Fin n → κ) (i : κ) (N : ℂ) (a c : Fin n)
    (f : H → ℂ) : H → ℂ := if blk a = i ∧ blk c = i then Op a c f + (if a = c then N • f else 0) else 0
theorem IsGeneralLinearLieAction.coe_pwL_block_eq_pw (G : IsGeneralLinearLieAction Op S) {κ : Type} [LinearOrder κ] (blk : Fin n → κ) (i : κ) (N : ℂ) (m : ℕ) :
    ∀ (a b : Fin n) (v : G.V), ((MatrixPowerCommutators.pwL (MatrixPowerCommutators.ShiftedBlockOperator G.E blk i N) m a b v : G.V) : H → ℂ) = pw (EbO Op blk i N) m a b v := by
  induction m with
  | zero => intro a b v; simp only [MatrixPowerCommutators.pwL, pw]; split_ifs <;> rfl
  | succ m ih =>
    intro a b v
    simp only [MatrixPowerCommutators.pwL, pw, LinearMap.sum_apply, Module.End.mul_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← ih c b v]
    simp only [MatrixPowerCommutators.ShiftedBlockOperator, EbO]
    split_ifs <;> first | rfl | simp
theorem hcF (G : IsGeneralLinearLieAction Op S) {κ : Type} [LinearOrder κ] [Fintype κ] (blk : Fin n → κ) (Λ : Set H)
    (hK : ∀ a b, blk a = blk b → ∀ f, S f → (∀ x ∈ Λ, f x = 0) → ∀ x ∈ Λ, Op a b f x = 0)
    (hN : ∀ a b, blk a < blk b → ∀ f, S f → ∀ x ∈ Λ, Op a b f x = 0)
    (h : H → ℂ) (hh : S h) (g : κ → ℕ → ℂ)
    (hg : ∀ i t, ∀ x ∈ Λ, ∑ a ∈ univ.filter (fun a => blk a = i), pw (EbO Op blk i (MatrixPowerCommutators.IndicesBeforeBlock blk i)) t a a h x =
      g i t * h x) :
    ∃ γ : ℕ → ℂ, 1 - X * PowerSeries.mk γ = ∏ i, (1 - X * PowerSeries.mk (g i)) ∧ ∀ m, ∀ x ∈ Λ, gelfandInvariantTrace Op m h x = γ m * h x := by
  let K : Submodule ℂ G.V :=
    { carrier := {v | ∀ x ∈ Λ, (v : H → ℂ) x = 0}
      add_mem' := fun {v w} hv hw x hx => by simp [hv x hx, hw x hx]
      zero_mem' := fun x _ => rfl
      smul_mem' := fun c v hv x hx => by simp [hv x hx] }
  have memK : ∀ v : G.V, v ∈ K ↔ ∀ x ∈ Λ, (v : H → ℂ) x = 0 := fun v => Iff.rfl
  have eqK : ∀ v w : G.V, K.mkQ v = K.mkQ w ↔ ∀ x ∈ Λ, (v : H → ℂ) x = (w : H → ℂ) x := by
    intro v w
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, memK]
    simp [sub_eq_zero]
  let h' : G.V := ⟨h, hh⟩
  obtain ⟨γ, hγ, hm⟩ := MatrixPowerCommutators.hc_main G.E blk K G.comm'
    (fun a b hab v hv => (memK _).2 (hK a b hab v v.2 ((memK v).1 hv)))
    (fun a b hab v => (memK _).2 (hN a b hab v v.2)) h' g (fun i t => by
      rw [← map_sum, ← map_smul, eqK]
      intro x hx
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      simp only [IsGeneralLinearLieAction.coe_pwL_block_eq_pw G blk i _ t]
      exact hg i t x hx)
  refine ⟨γ, hγ, fun m x hx => ?_⟩
  have := (eqK (∑ a, MatrixPowerCommutators.pwL G.E m a a h') (γ m • h')).1 (by rw [hm m, map_smul]) x hx
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, IsGeneralLinearLieAction.coe_pwL_eq_pw] at this
  simpa [gelfandInvariantTrace, Finset.sum_apply] using this
end TwistedTraceFormula.S
end
end
section
open Finset PowerSeries
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
variable {n : ℕ} {H : Type} {Op : Fin n → Fin n → (H → ℂ) → (H → ℂ)} {S : (H → ℂ) → Prop}
theorem geo (L : ℂ) : (1 - X * PowerSeries.mk fun t => L ^ t) * (1 - C L * X) = 1 - C (L + 1) * X := by
  ext k
  rcases k with _ | k
  · simp
  · simp only [mul_sub, sub_mul, mul_one, one_mul, map_sub, map_add, add_mul, map_one]
    rw [show X * PowerSeries.mk (fun t => L ^ t) * (C L * X) = X * (C L * (X * PowerSeries.mk fun t => L ^ t)) by ring]
    rcases k with _ | k
    · simp [coeff_one, coeff_X]; ring
    · simp [coeff_succ_X_mul, coeff_X, coeff_one, coeff_C_mul, pow_succ]
      ring
theorem ppP_univ_map (L : Fin n → ℂ) (s : ℂ) : ppP (univ.val.map L) s = ∏ a, (1 - C (L a + s) * X) := by
  simp only [ppP, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
theorem pw_block_mem (G : IsGeneralLinearLieAction Op S) {κ : Type} [LinearOrder κ] (blk : Fin n → κ) (i : κ) (N : ℂ) (t : ℕ) :
    ∀ a b f, S f → S (pw (EbO Op blk i N) t a b f) := by
  induction t with
  | zero => intro a b f hf; simp only [pw]; split_ifs; exact hf; exact G.zero
  | succ t ih =>
    intro a b f hf
    simp only [pw]
    refine Finset.sum_induction _ S (fun x y hx hy => G.add x y hx hy) G.zero fun c _ => ?_
    simp only [EbO]
    have hP := ih c b f hf
    split_ifs
    · exact G.add _ _ (G.cl _ _ _ hP) (G.smul _ _ hP)
    · simpa using G.cl _ _ _ hP
    · exact G.zero
theorem card_lt (i : Fin n) : ((univ.filter fun c : Fin n => c < i).card : ℂ) = ((i : ℕ) : ℂ) := by
  have : (univ.filter fun c : Fin n => c < i) = Finset.Iio i := by ext; simp
  rw [this, Fin.card_Iio]
theorem borel (G : IsGeneralLinearLieAction Op S) (x0 : H) (μ : Fin n → ℂ) (h1 : ∀ f, S f → ∀ a b, a < b → Op a b f x0 = 0)
    (h2 : ∀ f, S f → ∀ a, Op a a f x0 = μ a * f x0) (f : H → ℂ) (hf : S f) :
    ∃ γ : ℕ → ℂ, (1 - X * PowerSeries.mk γ) * ppP (univ.val.map fun a => μ a + ((a : ℕ) : ℂ)) 0 =
      ppP (univ.val.map fun a => μ a + ((a : ℕ) : ℂ)) 1 ∧ ∀ m, gelfandInvariantTrace Op m f x0 = γ m * f x0 := by
  have step : ∀ (i : Fin n) t f', S f' → pw (EbO Op id i (MatrixPowerCommutators.IndicesBeforeBlock id i)) t i i f' x0 =
      (μ i + ((i : ℕ) : ℂ)) ^ t * f' x0 := by
    intro i t
    induction t with
    | zero => intro f' _; simp [pw]
    | succ t ih =>
      intro f' hf'
      simp only [pw]
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · have hP := pw_block_mem G id i (MatrixPowerCommutators.IndicesBeforeBlock id i) t i i f' hf'
        simp only [EbO, id, and_self, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [h2 _ hP, ih f' hf', MatrixPowerCommutators.IndicesBeforeBlock]
        simp only [id]
        rw [card_lt]; ring
      · intro c _ hc; simp [EbO, hc]
      · simp
  obtain ⟨γ, hγ, hm⟩ := hcF G (κ := Fin n) id {x0} (fun a b hab f hf hz x hx => by
      rw [Set.mem_singleton_iff] at hx; subst hx
      cases hab; rw [h2 f hf, hz _ rfl, mul_zero])
    (fun a b hab f hf x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact h1 f hf a b hab) f hf
    (fun i t => (μ i + ((i : ℕ) : ℂ)) ^ t) (fun i t x hx => by
      rw [Set.mem_singleton_iff] at hx; subst hx
      rw [show (univ.filter fun a : Fin n => id a = i) = {i} by ext; simp, Finset.sum_singleton]
      exact step i t f hf)
  refine ⟨γ, ?_, fun m => hm m x0 rfl⟩
  rw [hγ, ppP_univ_map, ppP_univ_map, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [add_zero, geo]
end TwistedTraceFormula.S
end
end
section
open NumberField MeasureTheory Matrix
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
def cT {β : SymplecticTransfer.Blocks n} (ν : Measure (UB K β)) (E : Set (UB K β)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ)
    (a : AutomorphicRepresentationsGL.GA K (Fin n)) : ℂ := ∫ u in E, F (u.1.1 * a) ∂ν
def constantTermOnLevi (l : UnitaryConverseTheorem.Lev n) (ν : Measure (UB K l.β)) (E : Set (UB K l.β)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ)
    (a : AutomorphicRepresentationsGL.GA K (Fin n)) : UnitaryConverseTheorem.L1 K l → ℂ := fun y => cT ν E F (LocalHarmonicAnalysis.FlathNumberField.tG (UnitaryConverseTheorem.A.lA l y) * a)
def Phi0 (l : UnitaryConverseTheorem.Lev n) {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (ν : Measure (UB K l.β))
    (E : Set (UB K l.β)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (a : AutomorphicRepresentationsGL.GA K (Fin n)) : R.B.E := R.pr (constantTermOnLevi l ν E F a)
def TransK {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
    (V : Finset (Pl K)) (lam : (K →+* ℂ) → Multiset ℂ) (c : Pl K → ℕ → ℂ) (d : ℕ) (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → E) : Prop :=
  Trans J V lam c Φ ∧ ∀ ℓ : E →L[ℂ] ℂ, KTd d fun a => ℓ (Φ a)
structure MinimalConstantTermHyp (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (lam : (K →+* ℂ) → Multiset ℂ)
    (l : UnitaryConverseTheorem.Lev n) (ν : Measure (UB K l.β)) (E : Set (UB K l.β)) : Prop where
  n1 : 1 ≤ n
  lvl : Lvl J
  hyp : Hyp J F
  hum : HUm F
  eig : ∀ τ, HasGelfandEigenvalues F τ (lam τ)
  q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E
  fine : ∀ β', Fine l.β β' → CTz β' F
def LeviBoundedCuspForm : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
  (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (lam : (K →+* ℂ) → Multiset ℂ) (l : UnitaryConverseTheorem.Lev n) (ν : Measure (UB K l.β))
  (E : Set (UB K l.β)), MinimalConstantTermHyp J F lam l ν E → (∀ a, UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l (constantTermOnLevi l ν E F a)) ∧
    ∀ Ω : Set (AutomorphicRepresentationsGL.GA K (Fin n)), IsCompact Ω → ∃ M : ℝ, ∀ y, ∀ a ∈ Ω, ‖constantTermOnLevi l ν E F a y‖ ≤ M
def TSpecI : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (l : UnitaryConverseTheorem.Lev n) (f : UnitaryConverseTheorem.L1 K l → ℂ), UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l f → f ≠ 0 →
  ∃ ρ, ∃ R : UnitaryConverseTheorem.LeviCuspRealisation l ρ, R.pr f ≠ 0 ∧ BlockCoefficientsGelfandEigenvalues l R
def ConstantTermEquivariant : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
  (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (lam : (K →+* ℂ) → Multiset ℂ) (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)))
  (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (ν : Measure (UB K l.β)) (E : Set (UB K l.β)), MinimalConstantTermHyp J F lam l ν E →
  (∀ a, UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l (constantTermOnLevi l ν E F a)) →
  (∀ Ω : Set (AutomorphicRepresentationsGL.GA K (Fin n)), IsCompact Ω → ∃ M : ℝ, ∀ y, ∀ a ∈ Ω, ‖constantTermOnLevi l ν E F a y‖ ≤ M) →
  Continuous (Phi0 l R ν E F) ∧ ∀ y p a, UnitaryConverseTheorem.HasLeviComponent₂ l y p → Phi0 l R ν E F (p * a) = R.B.ρ y (Phi0 l R ν E F a)
def ConstantTermInheritsProperties : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
  (V : Finset (Pl K)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (lam : (K →+* ℂ) → Multiset ℂ) (c : Pl K → ℕ → ℂ) (d : ℕ)
  (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (ν : Measure (UB K l.β))
  (E : Set (UB K l.β)), MinimalConstantTermHyp J F lam l ν E → (∀ v ∈ V, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n)) → KTd d F → HkE V c F →
  (∀ a, UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l (constantTermOnLevi l ν E F a)) →
  (∀ Ω : Set (AutomorphicRepresentationsGL.GA K (Fin n)), IsCompact Ω → ∃ M : ℝ, ∀ y, ∀ a ∈ Ω, ‖constantTermOnLevi l ν E F a y‖ ≤ M) →
  TransK J V lam c d (Phi0 l R ν E F)
def InducedExponentsExist : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
  (V : Finset (Pl K)) (lam : (K →+* ℂ) → Multiset ℂ) (c : Pl K → ℕ → ℂ) (d : ℕ) (l : UnitaryConverseTheorem.Lev n)
  (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (Φ₀ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E), 1 ≤ n →
  Continuous Φ₀ → (∃ a, Φ₀ a ≠ 0) → (∀ y p a, UnitaryConverseTheorem.HasLeviComponent₂ l y p → Φ₀ (p * a) = R.B.ρ y (Φ₀ a)) →
  TransK J V lam c d Φ₀ → ∃ (z : Fin l.β.r → ℂ) (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E), IsInducedRepresentationElement l z R Φ ∧ TransK J V lam c d Φ
end TwistedTraceFormula.S
end
end
section
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
variable {n : ℕ}
def lOf (β : SymplecticTransfer.Blocks n) : UnitaryConverseTheorem.Lev n := ⟨β, fun i => Fintype.card (β.B i), fun i => (Fintype.orderIsoFinOfCardEq _ rfl).symm⟩
theorem cuspidalDataOfConstantTerm_of (hL : LeviBoundedCuspForm) (hT : TSpecI) (hQ : ConstantTermEquivariant) (hR : ConstantTermInheritsProperties) (hZ : InducedExponentsExist) : CuspidalDataOfConstantTermDegree := by
  intro K _ n J V F lam c β d hn hJ hV hF hum hKT hE hH hβ hne hfine
  let l := lOf β
  simp only [CTz, not_forall] at hne
  obtain ⟨ν, E, q, g, hg⟩ := hne
  have H : MinimalConstantTermHyp J F lam l ν E := ⟨hn, hJ, hF, hum, hE, q, hfine⟩
  obtain ⟨hcb, hloc⟩ := hL K n J F lam l ν E H
  have t1 : LocalHarmonicAnalysis.FlathNumberField.tG (1 : GL (Fin n) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K)) = 1 := by
    simpa using LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self (1 : AutomorphicRepresentationsGL.GA K (Fin n))
  have hf0 : constantTermOnLevi l ν E F g.1 ≠ 0 := Function.ne_iff.2 ⟨1, by
    simp only [constantTermOnLevi, map_one, t1, one_mul, Pi.zero_apply]
    exact hg⟩
  obtain ⟨ρ, R, hpr, hinf⟩ := hT K n l _ (hcb g.1) hf0
  obtain ⟨hcont, heqv⟩ := hQ K n J F lam l ρ R ν E H hcb hloc
  have htk := hR K n J V F lam c d l ρ R ν E H hV hKT hH hcb hloc
  obtain ⟨z, Φ, hInd, htk'⟩ := hZ K n J V lam c d l ρ R (Phi0 l R ν E F) hn hcont ⟨g.1, hpr⟩ heqv htk
  exact ⟨l, ρ, z, R, Φ, rfl, hInd, htk'.1, hinf, htk'.2⟩
end TwistedTraceFormula.S
end
end
section
open Matrix MeasureTheory Filter Topology NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.IteratedConstantTerm
open SymplecticTransfer ConstantTermBlocks ConstantTermBlocks.SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField UnitaryConverseTheorem.A
open LocalHarmonicAnalysis.CuspFormDecay (wc)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
theorem unipotentRadical_eq_radL (β : Blocks n) : TwistedTraceFormula.S.UB K β = LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ n K (TwistedTraceFormula.S.wtL β) := Subgroup.ext fun u => by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL, TwistedTraceFormula.S.UB, Subgroup.mem_subgroupOf, AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  symm
  refine ⟨fun h => ⟨fun w => h.map (eR w), fun w => h.map (eC w), h.map (RingHom.snd _ _)⟩, fun h a b hab => ?_⟩
  refine adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_) ((h.2.2 a b hab).trans ?_) <;>
    simp only [Matrix.one_apply] <;> split_ifs <;> rfl
theorem mem_unipotentRadical_iff_rad₂ {β : Blocks n} {u : AutomorphicRepresentationsGL.G1 K (Fin n)} : u ∈ TwistedTraceFormula.S.UB K β ↔ Rad (TwistedTraceFormula.S.wtL β) (jH K n u).val := by
  rw [unipotentRadical_eq_radL]; exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL
theorem blockUnipotent_closed (β : Blocks n) : IsClosed (TwistedTraceFormula.S.UB K β : Set (AutomorphicRepresentationsGL.G1 K (Fin n))) := by
  rw [unipotentRadical_eq_radL]; exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosed_adelicUnipotentRadicalGL _
theorem locallyCompactSpace_unipotentRadical (β : Blocks n) : LocallyCompactSpace (TwistedTraceFormula.S.UB K β) := locallyCompactSpace_closed_subgroup (blockUnipotent_closed β)
theorem exists_isQ_unipotentRadical (β : Blocks n) : ∃ ν E, IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (TwistedTraceFormula.S.UB K β) ν E := by
  rw [unipotentRadical_eq_radL]; exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.quot _
theorem rad_lift {wt : Fin n → ℤ} {p : GL (Fin n) (AdeleRingProduct K)} (h : Rad wt p.val) : ∃ u, jH K n u = p :=
  ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.mk1 p h.det, LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH_mk1_eq_self p h.det⟩
theorem conj_rad {β : Blocks n} {l} {p r : GL (Fin n) (AdeleRingProduct K)} (h : β.HasLeviComponent l p) (hr : Rad (TwistedTraceFormula.S.wtL β) r.val) :
    Rad (TwistedTraceFormula.S.wtL β) (p * r * p⁻¹).val := by
  have := Rad.conj_par (x' := p.val) (x := (p⁻¹).val) hr (fun a b e => h.inv.1 a b (by
    simp only [TwistedTraceFormula.S.wtL] at e; exact_mod_cast neg_lt_neg_iff.1 e)) (fun a b e => h.1 a b (by
    simp only [TwistedTraceFormula.S.wtL] at e; exact_mod_cast neg_lt_neg_iff.1 e)) (by simp)
  simpa using this
theorem conj_mem_unipotentRadical {β : Blocks n} {l} {δ : AutomorphicRepresentationsGL.G1 K (Fin n)} (h : β.HasLeviComponent l (jH K n δ)) {u} (hu : u ∈ TwistedTraceFormula.S.UB K β) :
    δ * u * δ⁻¹ ∈ TwistedTraceFormula.S.UB K β := by
  rw [mem_unipotentRadical_iff_rad₂, map_mul, map_mul, map_inv]
  exact conj_rad h (mem_unipotentRadical_iff_rad₂.1 hu)
theorem norm_ub' {β : Blocks n} {l} {δ : AutomorphicRepresentationsGL.G1 K (Fin n)} (h : β.HasLeviComponent l (jH K n δ)) {u} (hu : u ∈ TwistedTraceFormula.S.UB K β) :
    δ⁻¹ * u * δ ∈ TwistedTraceFormula.S.UB K β := by
  have := conj_mem_unipotentRadical (δ := δ⁻¹) (by rw [map_inv]; exact h.inv) hu
  simpa using this
theorem rad_iff_inQ_one {β : Blocks n} {p : GL (Fin n) (AdeleRingProduct K)} : Rad (TwistedTraceFormula.S.wtL β) p.val ↔ β.HasLeviComponent (fun _ => 1) p :=
  (mem_unipotentRadicalGL.symm).trans Blocks.hasLeviComponent_one_iff.symm
theorem rat_q {β : Blocks n} {t} {γ : GL (Fin n) K} (h : β.HasLeviComponent t γ) : ∃ δ ∈ AutomorphicRepresentationsGL.Γ1 K (Fin n),
    (∀ u ∈ TwistedTraceFormula.S.UB K β, δ⁻¹ * u * δ ∈ TwistedTraceFormula.S.UB K β) ∧ (∀ u ∈ TwistedTraceFormula.S.UB K β, δ * u * δ⁻¹ ∈ TwistedTraceFormula.S.UB K β) ∧
      jH K n δ = rat γ := by
  obtain ⟨χ, -⟩ := exists_chi (K := K) (ι := Fin n)
  have X := hdK χ n
  obtain ⟨δ, e⟩ : ∃ δ, jH K n δ = rat γ := (X.rng _).2 ((adK χ).Ld_rat_eq_zero _)
  have h' : β.HasLeviComponent _ (jH K n δ) := e ▸ h.map (φK K)
  exact ⟨δ, (X.gam _).2 ⟨_, e.symm⟩, fun u hu => norm_ub' h' hu, fun u hu => conj_mem_unipotentRadical h' hu, e⟩
end UnitaryTraceFormula.IteratedConstantTerm
end
end
section
open Matrix MeasureTheory Filter Topology NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.IteratedConstantTerm
open SymplecticTransfer ConstantTermBlocks ConstantTermBlocks.SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField UnitaryConverseTheorem.A
open LocalHarmonicAnalysis.CuspFormDecay (wc)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {l : UnitaryConverseTheorem.Lev n}
theorem rad_sub_one_mul_sub_one_eq_zero {m : ℕ} {A : Type} [CommRing A] {c : Fin m} {P Q : Matrix (Fin m) (Fin m) A} (h : Rad (wc c) P)
    (h' : Rad (wc c) Q) : (P - 1) * (Q - 1) = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases e : wc c a ≤ wc c d
  · rw [Matrix.sub_apply, h a d e, sub_self, zero_mul]
  · have e2 : wc c d ≤ wc c b := by
      simp only [wc] at e ⊢
      split_ifs at e ⊢ <;> omega
    rw [Matrix.sub_apply (A := Q), h' d b e2, sub_self, mul_zero]
theorem rad_comm {m : ℕ} {A : Type} [CommRing A] {c : Fin m} {P Q : Matrix (Fin m) (Fin m) A} (h : Rad (wc c) P)
    (h' : Rad (wc c) Q) : P * Q = Q * P := by
  have a := rad_sub_one_mul_sub_one_eq_zero h h'
  have b := rad_sub_one_mul_sub_one_eq_zero h' h
  have e : P * Q - Q * P = (P - 1) * (Q - 1) - (Q - 1) * (P - 1) := by noncomm_ring
  rw [a, b, sub_zero] at e
  exact sub_eq_zero.1 e
variable {i : Fin l.β.r} {c : Fin (l.m i)} (hb : ∃ b, c < b)
abbrev blockCut (hb : ∃ b, c < b) : Blocks n := l.β.cut ((l.e i).symm c) (hb' hb)
theorem le_cut : TwistedTraceFormula.S.UB K l.β ≤ TwistedTraceFormula.S.UB K (blockCut hb) := fun u hu => by
  rw [mem_unipotentRadical_iff_rad₂] at hu ⊢
  intro a b hab
  refine hu a b ?_
  have h1 : ((blockCut hb).blk b : ℕ) ≤ (blockCut hb).blk a := by
    have := neg_le_neg_iff.1 hab
    exact_mod_cast this
  rw [cut_val, cut_val] at h1
  refine neg_le_neg ?_
  by_contra e
  have e' : l.β.blk a < l.β.blk b := by
    rw [not_le] at e
    exact_mod_cast e
  have h2 := l.β.lt_of e'
  have h3 : (l.β.blk a : ℕ) < l.β.blk b := e'
  have h4 : ((l.e i).symm c).1 < a → ((l.e i).symm c).1 < b := fun z => z.trans h2
  split_ifs at h1 <;> first | omega | tauto
theorem vw {v} (hv : v ∈ TwistedTraceFormula.S.UB K (blockCut hb)) : ∃ u ∈ TwistedTraceFormula.S.UB K l.β, ∃ w ∈ ComapUnipotentRadical (jH K _) c,
    jH K n v = jH K n u * leviBlockEmbedding₂ l i w := by
  obtain ⟨u0, h0, e⟩ := ConstantTermBlocks.SymplecticTransfer.cut_rad (hb := hb' hb) (mem_unipotentRadical_iff_rad₂.1 hv)
  have h1 : Rad (wc c) (r' l i u0).val := fun a b h => by
    rw [r'_val, h0 _ _ (((wt_e i c a).trans_le h).trans_eq (wt_e i c b).symm)]; simp [Matrix.one_apply]
  obtain ⟨u1, u2, e1⟩ := exN _ h1
  have k : l.β.HasLeviComponent (Pi.mulSingle i u0) (leviBlockEmbedding₂ l i u1) := by
    have := blockEmbedding_in_parabolic (l := l) i (r' l i u0)
    rw [r_r'] at this
    rw [jB_eq_eB_jH, e1]
    exact this
  have h3 : l.β.HasLeviComponent (fun _ => 1) (jH K n v * (leviBlockEmbedding₂ l i u1)⁻¹) := by
    have := e.mul k.inv
    rw [mul_inv_cancel] at this
    exact this
  obtain ⟨u, hu⟩ := rad_lift (rad_iff_inQ_one.2 h3)
  exact ⟨u, mem_unipotentRadical_iff_rad₂.2 (hu ▸ rad_iff_inQ_one.2 h3), u1, u2, by rw [hu]; group⟩
theorem wu (w) {u} (hu : u ∈ TwistedTraceFormula.S.UB K l.β) : ∃ u' ∈ TwistedTraceFormula.S.UB K l.β, leviBlockEmbedding₂ l i w * jH K n u = jH K n u' * leviBlockEmbedding₂ l i w := by
  have h := conj_rad (blockEmbedding_in_parabolic (l := l) i (jH K _ w)) (mem_unipotentRadical_iff_rad₂.1 hu)
  obtain ⟨u', e⟩ := rad_lift h
  exact ⟨u', mem_unipotentRadical_iff_rad₂.2 (e ▸ h), by rw [e, jB_eq_eB_jH]; group⟩
theorem block_embedding_comm {w w'} (hw : w ∈ ComapUnipotentRadical (jH K (l.m i)) c) (hw' : w' ∈ ComapUnipotentRadical (jH K (l.m i)) c) :
    leviBlockEmbedding₂ l i w * leviBlockEmbedding₂ l i w' = leviBlockEmbedding₂ l i w' * leviBlockEmbedding₂ l i w := by
  have : jH K _ w * jH K _ w' = jH K _ w' * jH K _ w :=
    Units.ext (rad_comm (mem_unipotentRadicalGL.1 (Subgroup.mem_comap.1 hw)) (mem_unipotentRadicalGL.1 (Subgroup.mem_comap.1 hw')))
  simp only [jB_eq_eB_jH, ← map_mul, this]
theorem block_embedding_rational {γ} (h : γ ∈ AutomorphicRepresentationsGL.Γ1 K (Fin (l.m i))) : ∃ δ ∈ AutomorphicRepresentationsGL.Γ1 K (Fin n),
    (∀ u ∈ TwistedTraceFormula.S.UB K l.β, δ⁻¹ * u * δ ∈ TwistedTraceFormula.S.UB K l.β) ∧ (∀ u ∈ TwistedTraceFormula.S.UB K l.β, δ * u * δ⁻¹ ∈ TwistedTraceFormula.S.UB K l.β) ∧
      leviBlockEmbedding₂ l i γ = jH K n δ := by
  obtain ⟨γ0, e⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 h
  obtain ⟨δ, d1, d2, d3, d4⟩ := rat_q (blockEmbedding_in_parabolic (l := l) (A := K) i γ0)
  refine ⟨δ, d1, d2, d3, ?_⟩
  rw [d4, jB_eq_eB_jH]
  show lev l _ _ = GeneralLinearGroup.map (φK K) (lev l K _)
  rw [lev_map]
  congr 1
  have e2 : jH K _ γ = GeneralLinearGroup.map (φK K) γ0 := by
    show jG γ.1 = _
    rw [← e]; exact adelicEmbedding_rational_eq_map γ0
  rw [e2]
  show (Pi.mulSingle i (GeneralLinearGroup.map (φK K) γ0) : ∀ j, GL (Fin (l.m j)) (AdeleRingProduct K)) =
    fun j => GeneralLinearGroup.map (φK K) ((Pi.mulSingle i γ0 : ∀ j, GL (Fin (l.m j)) K) j)
  funext j
  by_cases e3 : j = i
  · subst e3; simp only [Pi.mulSingle_eq_same]
  · simp only [Pi.mulSingle_eq_of_ne e3, map_one]
theorem iterated_constantTerm_eq_zero {f : GL (Fin n) (AdeleRingProduct K) → ℂ} (hf : Continuous f)
    (hΓ : ∀ γ ∈ AutomorphicRepresentationsGL.Γ1 K (Fin n), ∀ x, f (jH K n γ * x) = f x) {ν E} (q : IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (TwistedTraceFormula.S.UB K l.β) ν E)
    {ν2 E2} (q2 : IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (TwistedTraceFormula.S.UB K (blockCut hb)) ν2 E2)
    (hz : ∀ y, ∫ v in E2, f (jH K n v.1 * y) ∂ν2 = 0) {ν' E'} (q' : IsQ (AutomorphicRepresentationsGL.Γ1 K _) (ComapUnipotentRadical (jH K (l.m i)) c) ν' E') (y) :
    ∫ w in E', ∫ u in E, f (jH K n u.1 * (eB l _ i (jH K _ w.1) * y)) ∂ν ∂ν' = 0 := by
  obtain ⟨χ, -⟩ := exists_chi (K := K) (ι := Fin n)
  have := locallyCompactSpace_adelicGL (K := K) (n := n)
  have := firstCountableTopology_adelicGL₂ (K := K) (n := n)
  have : LocallyCompactSpace (ComapUnipotentRadical (jH K (l.m i)) c) := locallyCompactSpace_closed_subgroup (hdK χ (l.m i)).isClosed_comap_radical
  have := locallyCompactSpace_unipotentRadical (K := K) l.β
  have := locallyCompactSpace_unipotentRadical (K := K) (blockCut hb)
  have : LocallyCompactSpace ((TwistedTraceFormula.S.UB K l.β).subgroupOf (TwistedTraceFormula.S.UB K (blockCut hb))) :=
    locallyCompactSpace_closed_subgroup ((blockUnipotent_closed l.β).preimage continuous_subtype_val)
  refine iterated_integral_eq_zero_of_integral_eq_zero (jH K n) (isClosedEmbedding_jG.continuous.comp continuous_subtype_val) (leviBlockEmbedding₂ l i) (continuous_normOneBlockEmbedding i) hf hΓ q q2 q' (le_cut hb)
    (fun v hv u hu => ?_) (fun w _ u hu => wu w hu) (fun v hv => vw hb hv) (fun w hw w' hw' => block_embedding_comm hw hw')
    (fun γ hγ _ => block_embedding_rational hγ) hz y
  obtain ⟨t, ht⟩ := (ConstantTermBlocks.SymplecticTransfer.cut_finer (hb := hb' hb)).inQ (rad_iff_inQ_one.1 (mem_unipotentRadical_iff_rad₂.1 hv))
  exact conj_mem_unipotentRadical ht hu
end UnitaryTraceFormula.IteratedConstantTerm
end
end
section
open Matrix MeasureTheory Filter Topology NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.IteratedConstantTerm
open SymplecticTransfer ConstantTermBlocks ConstantTermBlocks.SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField UnitaryConverseTheorem.A
open LocalHarmonicAnalysis.CuspFormDecay (wc)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {l : UnitaryConverseTheorem.Lev n}
theorem cb_of_block_constantTerm_eq_zero (hn : 1 ≤ n) {Φ : GL (Fin n) (AdeleRingProduct K) → ℂ} (hs : Sm Φ)
    (hQ : ∀ γ t g, l.β.HasLeviComponent t γ → Φ (rat γ * g) = Φ g)
    (hc : ∀ i (c : Fin (l.m i)), (∃ b, c < b) → ∀ ν E, IsQ (AutomorphicRepresentationsGL.Γ1 K _) (ComapUnipotentRadical (jH K _) c) ν E →
      ∀ x, ∫ u in E, Φ (eB l _ i (jH K _ u.1) * x) ∂ν = 0) (a) : UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l fun y => Φ (lA l y * a) := by
  refine ⟨hs.cont.comp (continuous_lA.mul continuous_const), ?_, fun i y => ⟨fun γ hγ => ?_, ?_⟩⟩
  · obtain ⟨C, hC⟩ := decay hn hs (apply_lA_mul_of_rational hQ) hc (isCompact_singleton (x := a))
    exact ⟨C, fun y => hC y a rfl⟩
  · simp only [lA_update_mul, Function.update_eq_self, mul_assoc]
    exact invariant_blockEmbedding_rational hQ hγ _
  · rintro U ⟨c, hb, e⟩
    obtain rfl := e.trans (rad_eq c)
    intro ν E q g
    simp only [lA_update_mul, mul_assoc]
    exact hc i c hb ν E q _
end UnitaryTraceFormula.IteratedConstantTerm
namespace TwistedTraceFormula.S
open UnitaryTraceFormula.IteratedConstantTerm ConstantTermBlocks ConstantTermBlocks.SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField UnitaryConverseTheorem.A
theorem leviCb : LeviBoundedCuspForm := by
  intro K _ n J F lam l ν E h
  have hn := h.n1
  have q := h.q
  obtain ⟨κ, hκ⟩ := C.scal h.hyp h.eig
  have := locallyCompactSpace_adelicGL (K := K) (n := n)
  have := firstCountableTopology_adelicGL₂ (K := K) (n := n)
  have := locallyCompactSpace_unipotentRadical (K := K) l.β
  let f : GL (Fin n) (AdeleRingProduct K) → ℂ := fun g => F (LocalHarmonicAnalysis.FlathNumberField.tG g)
  have hs : UnitaryConverseTheorem.A.Sm f := h.hum
  let Φ : GL (Fin n) (AdeleRingProduct K) → ℂ := fun x => ∫ u in E, f (jH K n u.1 * x) ∂ν
  have hΦ : UnitaryConverseTheorem.A.Sm Φ := hs.avg q (isClosedEmbedding_jG.continuous.comp continuous_subtype_val)
  have hΓ : ∀ γ ∈ AutomorphicRepresentationsGL.Γ1 K (Fin n), ∀ x, f (jH K n γ * x) = f x := fun γ hγ x => by
    obtain ⟨γ', e⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 hγ
    show F (LocalHarmonicAnalysis.FlathNumberField.tG (jG γ.1 * x)) = F (LocalHarmonicAnalysis.FlathNumberField.tG x)
    rw [UnitaryConverseTheorem.A.toGLAdeles_mul, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self, ← e, h.hyp.linv]
  have hQ : ∀ γ t g, l.β.HasLeviComponent t γ → Φ (rat γ * g) = Φ g := fun γ t g ht => by
    obtain ⟨δ, d1, d2, d3, d4⟩ := rat_q ht
    rw [← d4]
    exact avg_conj (jH K n) hΓ q d1 d2 d3 g
  have hz : ∀ β', Fine l.β β' → ∀ ν2 E2, SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K β') ν2 E2 → ∀ y,
      ∫ v in E2, f (jH K n v.1 * y) ∂ν2 = 0 := fun β' hβ ν2 E2 q2 y => by
    set a := LocalHarmonicAnalysis.FlathNumberField.tG y with ha
    have e : ∀ v : UB K β', f (jH K n v.1 * y) = Complex.exp (κ * AutomorphicRepresentationsGL.tG a) * AutomorphicRepresentationsGL.res1 F (v.1 * AutomorphicRepresentationsGL.pj a) := fun v => by
      show F (LocalHarmonicAnalysis.FlathNumberField.tG (jG v.1.1 * y)) = _
      rw [UnitaryConverseTheorem.A.toGLAdeles_mul, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self, ← ha]
      show F (v.1.1 * a) = _
      show _ = Complex.exp (κ * AutomorphicRepresentationsGL.tG a) * F (v.1.1 * (AutomorphicRepresentationsGL.pj a).1)
      rw [← hκ]
      conv_lhs => rw [← AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj a, AutomorphicRepresentationsGL.adelicScalar_comm, ← mul_assoc]
    simp only [e]
    rw [integral_const_mul, h.fine β' hβ ν2 E2 q2 (AutomorphicRepresentationsGL.pj a), mul_zero]
  have hc : ∀ i (c : Fin (l.m i)), (∃ b, c < b) → ∀ ν' E', SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K _) (ComapUnipotentRadical (jH K _) c) ν' E' →
      ∀ x, ∫ u in E', Φ (eB l _ i (jH K _ u.1) * x) ∂ν' = 0 := fun i c hb ν' E' q' x => by
    obtain ⟨ν2, E2, q2⟩ := exists_isQ_unipotentRadical (K := K) (blockCut hb)
    exact iterated_constantTerm_eq_zero hb hs.cont hΓ q q2 (hz _ ConstantTermBlocks.SymplecticTransfer.cut_finer ν2 E2 q2) q' x
  have e : ∀ a y, constantTermOnLevi l ν E F a y = Φ (lA l y * jG a) := fun a y => by
    refine integral_congr_ae (.of_forall fun u => ?_)
    show F (u.1.1 * (LocalHarmonicAnalysis.FlathNumberField.tG (lA l y) * a)) = F (LocalHarmonicAnalysis.FlathNumberField.tG (jG u.1.1 * (lA l y * jG a)))
    rw [UnitaryConverseTheorem.A.toGLAdeles_mul, UnitaryConverseTheorem.A.toGLAdeles_mul, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self]
  refine ⟨fun a => ?_, fun Ω hΩ => ?_⟩
  · have := cb_of_block_constantTerm_eq_zero (l := l) hn hΦ hQ hc (jG a)
    rwa [show (fun y => Φ (lA l y * jG a)) = constantTermOnLevi l ν E F a from funext fun y => (e a y).symm] at this
  · obtain ⟨C, hC⟩ := decay (l := l) hn hΦ (apply_lA_mul_of_rational hQ) hc (hΩ.image isClosedEmbedding_jG.continuous)
    exact ⟨C, fun y a ha => by rw [e]; exact hC y _ ⟨a, ha, rfl⟩⟩
end TwistedTraceFormula.S
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BlockUnipotentRadical
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG)
open UnitaryConverseTheorem.A (jH lA)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
theorem mem_unipotentRadical_iff_mem_radGL {β : SymplecticTransfer.Blocks n} {u : AutomorphicRepresentationsGL.G1 K (Fin n)} :
    u ∈ UB K β ↔ jH K n u ∈ SymplecticTransfer.unipotentRadicalGL (wtL β) (AdeleRingProduct K) := by
  rw [UB, SymplecticTransfer.mem_unipotentRadicalGL, Subgroup.mem_subgroupOf, AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  refine ⟨fun h a b hab => ?_, fun h => ⟨fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eR w), fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eC w), h.map (RingHom.snd _ _)⟩⟩
  refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_) ((h.2.2 a b hab).trans ?_) <;>
    simp only [Matrix.one_apply] <;> split_ifs <;> rfl
theorem blockUnipotent_closed (β : SymplecticTransfer.Blocks n) : IsClosed (UB K β : Set (AutomorphicRepresentationsGL.G1 K (Fin n))) := by
  have e : (UB K β : Set (AutomorphicRepresentationsGL.G1 K (Fin n))) = jH K n ⁻¹' (SymplecticTransfer.unipotentRadicalGL (wtL β) (AdeleRingProduct K) : Set _) :=
    Set.ext fun u => mem_unipotentRadical_iff_mem_radGL
  rw [e]
  exact (SymplecticTransfer.isClosed_unipotentRadicalGL _).preimage (isClosedEmbedding_jG.continuous.comp continuous_subtype_val)
instance locallyCompactSpace_blockUnipotent (β : SymplecticTransfer.Blocks n) : LocallyCompactSpace (UB K β) := SymplecticTransfer.locallyCompactSpace_closed_subgroup (blockUnipotent_closed β)
abbrev fG (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) : GL (Fin n) (AdeleRingProduct K) → ℂ := fun g => F (tG g)
def cG {β : SymplecticTransfer.Blocks n} (ν : Measure (UB K β)) (E : Set (UB K β)) (f : GL (Fin n) (AdeleRingProduct K) → ℂ)
    (g : GL (Fin n) (AdeleRingProduct K)) : ℂ := ∫ u in E, f (jH K n u.1 * g) ∂ν
theorem cT_eq_cG {β : SymplecticTransfer.Blocks n} (ν : Measure (UB K β)) (E : Set (UB K β)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (a) :
    cT ν E F a = cG ν E (fG F) (jG a) := by
  refine integral_congr_ae (.of_forall fun u => ?_)
  show F _ = F (tG (jG u.1.1 * jG a))
  rw [UnitaryConverseTheorem.A.toGLAdeles_mul, tG_jG_eq_self, tG_jG_eq_self]
theorem cT_tG_mul_eq_cG {β : SymplecticTransfer.Blocks n} (ν : Measure (UB K β)) (E : Set (UB K β)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (x y) :
    cT ν E F (tG x * y) = cG ν E (fG F) (x * jG y) := by
  rw [cT_eq_cG, map_mul, jG_tG_eq_self]
theorem smooth_constantTerm {β : SymplecticTransfer.Blocks n} {ν : Measure (UB K β)} {E : Set (UB K β)} {f : GL (Fin n) (AdeleRingProduct K) → ℂ}
    (hf : UnitaryConverseTheorem.A.Sm f) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K β) ν E) :
    UnitaryConverseTheorem.A.Sm (R := LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (ι := Fin n) (cG ν E f) := by
  have := UnitaryConverseTheorem.A.locallyCompactSpace_adelicGL (K := K) (n := n)
  have := UnitaryConverseTheorem.A.firstCountableTopology_adelicGL₂ (K := K) (n := n)
  have hc : Continuous (jH K n) := isClosedEmbedding_jG.continuous.comp continuous_subtype_val
  have h := UnitaryConverseTheorem.A.Sm.avg (H := AutomorphicRepresentationsGL.G1 K (Fin n)) (Γ := AutomorphicRepresentationsGL.Γ1 K (Fin n)) (j := jH K n) (U := UB K β) hf q hc
  exact h
theorem cG_V {β : SymplecticTransfer.Blocks n} {ν : Measure (UB K β)} {E : Set (UB K β)} {f : GL (Fin n) (AdeleRingProduct K) → ℂ}
    (hr : ∀ (γ : GL (Fin n) K) g, f (jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ) * g) = f g)
    (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K β) ν E) (v : GL (Fin n) (AdeleRingProduct K)) (hv : β.HasLeviComponent (fun _ => 1) v) (g) :
    cG ν E f (v * g) = cG ν E f g := by
  have hv' : v ∈ SymplecticTransfer.unipotentRadicalGL (wtL β) (AdeleRingProduct K) := SymplecticTransfer.Blocks.hasLeviComponent_one_iff.1 hv
  have hd : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (tG v)) = 1 := by
    have h1 := SymplecticTransfer.mem_unipotentRadicalGL.1 hv'
    have h2 : tG v ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical K (Fin n) (wtL β) := AutomorphicRepresentationsGL.mem_adelicUnipotentRadical.2
      ⟨fun w => h1.map (LocalHarmonicAnalysis.FlathNumberField.eR w), fun w => h1.map (LocalHarmonicAnalysis.FlathNumberField.eC w), h1.map (RingHom.snd _ _)⟩
    rw [AutomorphicRepresentationsGL.adelicDet_eq_one_of_mem_unipotentRadical h2, ← AutomorphicRepresentationsGL.adelicDet_eq_one_of_mem_unipotentRadical (one_mem (AutomorphicRepresentationsGL.adelicUnipotentRadical K (Fin n) (wtL β)))]; exact AutomorphicRepresentationsGL.mem_normOneSubgroup.1 (one_mem _)
  let u0 : AutomorphicRepresentationsGL.G1 K (Fin n) := ⟨tG v, AutomorphicRepresentationsGL.mem_normOneSubgroup.2 hd⟩
  have h0 : u0 ∈ UB K β := mem_unipotentRadical_iff_mem_radGL.2 (by
    show jG (tG v) ∈ _
    rwa [jG_tG_eq_self])
  have e0 : jH K n u0 = v := jG_tG_eq_self v
  have hinv : ∀ γ ∈ AutomorphicRepresentationsGL.Γ1 K (Fin n), γ ∈ UB K β → ∀ u, f (jH K n (γ * u) * g) = f (jH K n u * g) := fun γ hγ _ u => by
    obtain ⟨γ', e⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 hγ
    rw [map_mul, mul_assoc]
    show f (jG γ.1 * _) = _
    rw [← e, hr]
  have := ConstantTermBlocks.SymplecticTransfer.IsQ.right q (f := fun u => f (jH K n u * g)) hinv h0
  rw [cG, cG, ← this]
  refine integral_congr_ae (.of_forall fun u => ?_)
  show f (jH K n u.1 * (v * g)) = f (jH K n (u.1 * u0) * g)
  rw [map_mul, e0, mul_assoc]
end TwistedTraceFormula.S.BlockUnipotentRadical
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BlockUnipotentRadical
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG)
open UnitaryConverseTheorem.A (jH lA)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
theorem constantTermOnLevi_eq_cG (l : UnitaryConverseTheorem.Lev n) (ν : Measure (UB K l.β)) (E : Set (UB K l.β)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (a y) :
    constantTermOnLevi l ν E F a y = cG ν E (fG F) (lA l y * jG a) := cT_tG_mul_eq_cG ν E F _ _
theorem fG_rational_mul {J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)} {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ} (h : Hyp J F)
    (γ : GL (Fin n) K) (g) : fG F (jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ) * g) = fG F g := by
  show F _ = F _
  rw [UnitaryConverseTheorem.A.toGLAdeles_mul, tG_jG_eq_self, h.linv]
theorem continuous_phi0 {J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)} {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ}
    {lam : (K →+* ℂ) → Multiset ℂ} {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
    {ν : Measure (UB K l.β)} {E : Set (UB K l.β)} (H : MinimalConstantTermHyp J F lam l ν E)
    (hcb : ∀ a, UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l (constantTermOnLevi l ν E F a))
    (hb : ∀ Ω : Set (AutomorphicRepresentationsGL.GA K (Fin n)), IsCompact Ω → ∃ M : ℝ, ∀ y, ∀ a ∈ Ω, ‖constantTermOnLevi l ν E F a y‖ ≤ M) :
    Continuous (Phi0 l R ν E F) := by
  have sm := smooth_constantTerm (f := fG F) H.hum H.q
  have := UnitaryConverseTheorem.A.firstCountableTopology_adelicGL₂ (K := K) (n := n)
  have : FirstCountableTopology (AutomorphicRepresentationsGL.GA K (Fin n)) := UnitaryConverseTheorem.A.hG.isEmbedding.firstCountableTopology
  have : SequentialSpace (AutomorphicRepresentationsGL.GA K (Fin n)) := FrechetUrysohnSpace.to_sequentialSpace
  refine SeqContinuous.continuous fun x a hx => ?_
  obtain ⟨C, hC⟩ := hb _ hx.isCompact_insert_range
  refine R.dct _ _ C (fun k => hcb (x k)) (hcb a) (fun k y => hC y _ (Or.inr ⟨k, rfl⟩)) fun y => ?_
  simp only [constantTermOnLevi_eq_cG]
  exact (sm.cont.tendsto _).comp (((isClosedEmbedding_jG.continuous.tendsto _).comp hx).const_mul _)
theorem phi0_mul_of_inQA {J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)} {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ}
    {lam : (K →+* ℂ) → Multiset ℂ} {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
    {ν : Measure (UB K l.β)} {E : Set (UB K l.β)} (H : MinimalConstantTermHyp J F lam l ν E)
    (hcb : ∀ a, UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l (constantTermOnLevi l ν E F a)) (y p a) (h : UnitaryConverseTheorem.HasLeviComponent₂ l y p) :
    Phi0 l R ν E F (p * a) = R.B.ρ y (Phi0 l R ν E F a) := by
  simp only [Phi0]
  rw [← R.eqv _ y (hcb a)]
  congr 1
  funext y'
  show constantTermOnLevi l ν E F (p * a) y' = constantTermOnLevi l ν E F a (y' * y)
  rw [constantTermOnLevi_eq_cG, constantTermOnLevi_eq_cG, map_mul jG, ← mul_assoc]
  refine UnitaryConverseTheorem.A.same ((UnitaryConverseTheorem.A.leviElement_in_parabolic _).mul h) ?_ (cG_V (fG_rational_mul H.hyp) H.q) _
  convert UnitaryConverseTheorem.A.leviElement_in_parabolic (l := l) fun i => jH K _ ((y' * y) i) using 2 with i
  · exact (map_mul _ _ _).symm.trans (congrArg _ (map_mul (jH K _) _ _).symm)
  · rfl
end TwistedTraceFormula.S.BlockUnipotentRadical
end
end
section
open NumberField Matrix
open TwistedTraceFormula.S (BlockDiagonalMatrices₃ BlockUnipotentMatrices₂ BlockDiagonalCommutingPoints blockIndexEmbedding blkEq blockGLEmbedding eR eH)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.ArchimedeanBlockInduction
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem bd_inv {β : SymplecticTransfer.Blocks n} {m : GL (Fin n) 𝕜} (h : m ∈ BlockDiagonalMatrices₃ (𝕜 := 𝕜) β) : m⁻¹ ∈ BlockDiagonalMatrices₃ (𝕜 := 𝕜) β := by
  intro a b hab
  have : Invertible m.val := m.invertible
  have h1 : m.val.BlockTriangular β.blk := fun a b hab => h a b (ne_of_gt hab)
  have h2 : m.val.BlockTriangular (OrderDual.toDual ∘ β.blk) := fun a b hab =>
    h a b (ne_of_lt (OrderDual.toDual_lt_toDual.1 hab))
  have e : (m⁻¹).val = m.val⁻¹ := Matrix.coe_units_inv m
  rw [e]
  rcases lt_or_gt_of_ne hab with g | g
  · exact blockTriangular_inv_of_blockTriangular h2 (OrderDual.toDual_lt_toDual.2 g)
  · exact blockTriangular_inv_of_blockTriangular h1 g
theorem bd_mul {β : SymplecticTransfer.Blocks n} {m m' : GL (Fin n) 𝕜} (h : m ∈ BlockDiagonalMatrices₃ (𝕜 := 𝕜) β) (h' : m' ∈ BlockDiagonalMatrices₃ (𝕜 := 𝕜) β) :
    m * m' ∈ BlockDiagonalMatrices₃ (𝕜 := 𝕜) β := by
  intro a b hab
  rw [Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases e : β.blk a = β.blk c
  · rw [h' c b (fun e' => hab (e.trans e')), mul_zero]
  · rw [h a c e, zero_mul]
theorem exp_bd {β : SymplecticTransfer.Blocks n} {a b : Fin n} (hab : β.blk a = β.blk b) (z : 𝕜) (t : ℝ) :
    AutomorphicRepresentationsGL.matrixExpGL (single a b z) t ∈ BlockDiagonalMatrices₃ (𝕜 := 𝕜) β := by
  intro c d hcd
  rw [AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, Matrix.add_apply, one_apply_ne (fun e => hcd (congrArg _ e)), zero_add, single_apply, if_neg]
  rintro ⟨rfl, rfl⟩; exact hcd hab
theorem conj_single (A B : Matrix (Fin n) (Fin n) 𝕜) (a b : Fin n) (c : 𝕜) (p q : Fin n) :
    (A * single a b c * B) p q = A p a * c * B b q := by
  have e : ∀ k, (A * single a b c) p k = if k = b then A p a * c else 0 := fun k => by
    split_ifs with h
    · subst h; exact mul_single_apply_same ..
    · exact mul_single_apply_of_ne _ _ _ _ _ h _
  rw [Matrix.mul_apply]
  simp only [e, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem unipotentRadical_conj {β : SymplecticTransfer.Blocks n} {m : GL (Fin n) 𝕜} (h : m ∈ BlockDiagonalMatrices₃ (𝕜 := 𝕜) β) {a b : Fin n}
    (hab : β.blk a < β.blk b) (z : 𝕜) (t : ℝ) : m * AutomorphicRepresentationsGL.matrixExpGL (single a b z) t * m⁻¹ ∈ BlockUnipotentMatrices₂ (𝕜 := 𝕜) β := by
  have hne : a ≠ b := by rintro rfl; exact lt_irrefl _ hab
  have hi := bd_inv h
  have e : (m * AutomorphicRepresentationsGL.matrixExpGL (single a b z) t * m⁻¹).val = 1 + m.val * single a b ((t : 𝕜) * z) * (m⁻¹).val := by
    rw [Units.val_mul, Units.val_mul, AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, if_neg hne, mul_add, add_mul, mul_one, ← Units.val_mul,
      mul_inv_cancel, Units.val_one]
  have key : ∀ p q, ¬ (β.blk p = β.blk a ∧ β.blk q = β.blk b) →
      (m * AutomorphicRepresentationsGL.matrixExpGL (single a b z) t * m⁻¹).val p q = (1 : Matrix (Fin n) (Fin n) 𝕜) p q := fun p q hpq => by
    rw [e, Matrix.add_apply, conj_single]
    by_cases hp : β.blk p = β.blk a
    · rw [hi b q (fun e' => hpq ⟨hp, e'.symm⟩)]; simp
    · rw [h p a hp]; simp
  refine ⟨fun p q hpq => ?_, fun p q hpq => ?_⟩
  · rw [key p q (by rintro ⟨h1, h2⟩; rw [h1, h2] at hpq; exact lt_asymm hab hpq), one_apply_ne]
    rintro rfl; exact lt_irrefl _ hpq
  · rw [key p q (by rintro ⟨h1, h2⟩; rw [h1, h2] at hpq; exact hab.ne hpq), one_apply]
theorem lieD_eq_zero_of_const {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (X : Matrix (Fin n) (Fin n) 𝕜) (f : H → ℂ)
    (x : H) (c : ℂ) (h : ∀ t, f (x * j (AutomorphicRepresentationsGL.matrixExpGL X t)) = c) : AutomorphicRepresentationsGL.lieDerivativeAlong j X f x = 0 := by
  have : (fun t : ℝ => f (x * j (AutomorphicRepresentationsGL.matrixExpGL X t))) = fun _ => c := funext h
  rw [AutomorphicRepresentationsGL.lieDerivativeAlong, this]; simp
theorem up_const {β : SymplecticTransfer.Blocks n} {H : Type} [Group H] {j : GL (Fin n) 𝕜 →* H} {f : H → ℂ}
    (hf : ∀ u ∈ BlockUnipotentMatrices₂ (𝕜 := 𝕜) β, ∀ x, f (j u * x) = f x) {x : H} (hx : x ∈ BlockDiagonalCommutingPoints β j) {a b : Fin n}
    (hab : β.blk a < β.blk b) (z : 𝕜) (t : ℝ) : f (x * j (AutomorphicRepresentationsGL.matrixExpGL (single a b z) t)) = f x := by
  obtain ⟨o, m, hm, rfl, ho⟩ := hx
  rw [← hf _ (unipotentRadical_conj hm hab z t) (o * j m)]
  congr 1
  rw [← mul_assoc, ← ho, mul_assoc, ← map_mul, mul_assoc o, ← map_mul, inv_mul_cancel_right]
theorem same_zero {β : SymplecticTransfer.Blocks n} {H : Type} [Group H] {j : GL (Fin n) 𝕜 →* H} {f : H → ℂ}
    (hf : ∀ x ∈ BlockDiagonalCommutingPoints β j, f x = 0) {x : H} (hx : x ∈ BlockDiagonalCommutingPoints β j) {a b : Fin n}
    (hab : β.blk a = β.blk b) (z : 𝕜) (t : ℝ) : f (x * j (AutomorphicRepresentationsGL.matrixExpGL (single a b z) t)) = 0 := by
  obtain ⟨o, m, hm, rfl, ho⟩ := hx
  refine hf _ ⟨o, m * AutomorphicRepresentationsGL.matrixExpGL (single a b z) t, bd_mul hm (exp_bd hab z t), ?_, ho⟩
  rw [map_mul, mul_assoc]
theorem eH_eq_half_mul_lieD {H : Type} [Group H] (s : ℂ) (j : GL (Fin n) ℂ →* H) (a b : Fin n) (f : H → ℂ) (x : H) :
    eH s j a b f x = (1 / 2 : ℂ) * (AutomorphicRepresentationsGL.lieDerivativeAlong j (single a b 1) f x + s * AutomorphicRepresentationsGL.lieDerivativeAlong j (single a b Complex.I) f x) := by
  simp [eH, smul_single]
section blk
variable {l : UnitaryConverseTheorem.Lev n} {i : Fin l.β.r}
variable (l i) in
def kap (M : Matrix (l.β.B i) (l.β.B i) 𝕜) (N : Matrix {a // ¬ l.β.blk a = i} {a // ¬ l.β.blk a = i} 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 := reindexAlgEquiv 𝕜 𝕜 (blkEq l i) (fromBlocks M 0 0 N)
theorem blockGLEmbedding_val (g : GL (Fin (l.m i)) 𝕜) : (blockGLEmbedding l i g).val = kap l i (l.r 𝕜 i g).val 1 := rfl
theorem kap_mul (M M' : Matrix (l.β.B i) (l.β.B i) 𝕜) (N N' : Matrix {a // ¬ l.β.blk a = i} {a // ¬ l.β.blk a = i} 𝕜) :
    kap l i M N * kap l i M' N' = kap l i (M * M') (N * N') := by
  rw [kap, kap, ← map_mul, fromBlocks_multiply]; simp [kap]
theorem kap_eq (M : Matrix (l.β.B i) (l.β.B i) 𝕜) (N : Matrix {a // ¬ l.β.blk a = i} {a // ¬ l.β.blk a = i} 𝕜) (p q) :
    kap l i M N (blkEq l i p) (blkEq l i q) = fromBlocks M 0 0 N p q := by
  simp [kap, coe_reindexAlgEquiv, reindex_apply, submatrix_apply]
theorem kap_one : kap l i (1 : Matrix _ _ 𝕜) 1 = 1 := by rw [kap, fromBlocks_one, map_one]
theorem kap_inj {M M' : Matrix (l.β.B i) (l.β.B i) 𝕜} {N N' : Matrix {a // ¬ l.β.blk a = i} {a // ¬ l.β.blk a = i} 𝕜}
    (h : kap l i M N = kap l i M' N') : M = M' ∧ N = N' := by
  have := (reindexAlgEquiv 𝕜 𝕜 (blkEq l i)).injective h
  have := Matrix.fromBlocks_inj.1 this
  exact ⟨this.1, this.2.2.2⟩
theorem ext_blk {A B : Matrix (Fin n) (Fin n) 𝕜} (h : ∀ p q, A (blkEq l i p) (blkEq l i q) = B (blkEq l i p) (blkEq l i q)) :
    A = B := by
  ext x y
  obtain ⟨p, rfl⟩ := (blkEq l i).surjective x
  obtain ⟨q, rfl⟩ := (blkEq l i).surjective y
  exact h p q
theorem bd_kap (M : Matrix (Fin n) (Fin n) 𝕜) (hM : ∀ a b, l.β.blk a ≠ l.β.blk b → M a b = 0) :
    M = kap l i (M.submatrix Subtype.val Subtype.val) (M.submatrix Subtype.val Subtype.val) := by
  refine ext_blk (l := l) (i := i) fun p q => ?_
  rw [kap_eq]
  rcases p with p | p <;> rcases q with q | q
  · rfl
  · exact hM _ _ (fun e => q.2 (e.symm.trans p.2))
  · exact hM _ _ (fun e => p.2 (e.trans q.2))
  · rfl
theorem blockIndexEmbedding_injective : Function.Injective (blockIndexEmbedding l i) := fun a b e => (l.e i).symm.injective (Subtype.ext e)
theorem blk_blockIndexEmbedding (a : Fin (l.m i)) : l.β.blk (blockIndexEmbedding l i a) = i := ((l.e i).symm a).2
theorem blockIndexEmbedding_eq_iff (a : Fin (l.m i)) (x : l.β.B i) : blockIndexEmbedding l i a = x.1 ↔ a = l.e i x := by
  constructor
  · intro h
    have : (l.e i).symm a = x := Subtype.ext h
    rw [← this]; simp
  · rintro rfl; simp [blockIndexEmbedding]
theorem blockGLEmbedding_expG (a b : Fin (l.m i)) (z : 𝕜) (t : ℝ) :
    blockGLEmbedding l i (AutomorphicRepresentationsGL.matrixExpGL (single a b z) t) = AutomorphicRepresentationsGL.matrixExpGL (single (blockIndexEmbedding l i a) (blockIndexEmbedding l i b) z) t := Units.ext (by
  have hc : (blockIndexEmbedding l i a = blockIndexEmbedding l i b) ↔ a = b := blockIndexEmbedding_injective.eq_iff
  rw [blockGLEmbedding_val, AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s (blockIndexEmbedding l i a)]
  refine ext_blk (l := l) (i := i) fun p q => ?_
  rw [kap_eq, Matrix.add_apply]
  rcases p with p | p <;> rcases q with q | q
  · rw [fromBlocks_apply₁₁, UnitaryConverseTheorem.B.r_val, AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, Matrix.add_apply]
    show _ = (1 : Matrix (Fin n) (Fin n) 𝕜) p.1 q.1 + single (blockIndexEmbedding l i a) (blockIndexEmbedding l i b) _ p.1 q.1
    simp only [single_apply, one_apply, blockIndexEmbedding_eq_iff, hc, EmbeddingLike.apply_eq_iff_eq, Subtype.val_inj]
  · rw [fromBlocks_apply₁₂]
    show _ = (1 : Matrix (Fin n) (Fin n) 𝕜) p.1 q.1 + single (blockIndexEmbedding l i a) (blockIndexEmbedding l i b) _ p.1 q.1
    rw [one_apply_ne (fun e => q.2 (by rw [← e]; exact p.2)), single_apply, if_neg (fun e => q.2 (by rw [← e.2]; exact blk_blockIndexEmbedding b))]
    simp
  · rw [fromBlocks_apply₂₁]
    show _ = (1 : Matrix (Fin n) (Fin n) 𝕜) p.1 q.1 + single (blockIndexEmbedding l i a) (blockIndexEmbedding l i b) _ p.1 q.1
    rw [one_apply_ne (fun e => p.2 (by rw [e]; exact q.2)), single_apply, if_neg (fun e => p.2 (by rw [← e.1]; exact blk_blockIndexEmbedding a))]
    simp
  · rw [fromBlocks_apply₂₂]
    show _ = (1 : Matrix (Fin n) (Fin n) 𝕜) p.1 q.1 + single (blockIndexEmbedding l i a) (blockIndexEmbedding l i b) _ p.1 q.1
    rw [single_apply, if_neg (fun e => p.2 (by rw [← e.1]; exact blk_blockIndexEmbedding a)), add_zero]
    simp only [one_apply, Subtype.val_inj])
theorem lie_blk {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (F : H → ℂ) (x : H)
    (X : Matrix (Fin (l.m i)) (Fin (l.m i)) 𝕜) (X' : Matrix (Fin n) (Fin n) 𝕜)
    (hX : ∀ t, blockGLEmbedding l i (AutomorphicRepresentationsGL.matrixExpGL X t) = AutomorphicRepresentationsGL.matrixExpGL X' t) (g : GL (Fin (l.m i)) 𝕜) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j X' F (x * j (blockGLEmbedding l i g)) = AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X (fun g' => F (x * j (blockGLEmbedding l i g'))) g := by
  unfold AutomorphicRepresentationsGL.lieDerivativeAlong
  congr 1
  funext t
  simp only [MonoidHom.id_apply, map_mul, hX, mul_assoc]
theorem conj_blk {m : GL (Fin n) 𝕜} (hm : m ∈ BlockDiagonalMatrices₃ (𝕜 := 𝕜) l.β) :
    ∃ h₀ : GL (Fin (l.m i)) 𝕜, ∀ g, m * blockGLEmbedding l i g * m⁻¹ = blockGLEmbedding l i (h₀ * g * h₀⁻¹) := by
  have e1 := bd_kap (l := l) (i := i) m.val hm
  have e2 := bd_kap (l := l) (i := i) (m⁻¹).val (bd_inv hm)
  generalize (m.val.submatrix Subtype.val Subtype.val : Matrix (l.β.B i) (l.β.B i) 𝕜) = A at e1
  generalize (m.val.submatrix Subtype.val Subtype.val : Matrix {a // ¬ l.β.blk a = i} {a // ¬ l.β.blk a = i} 𝕜) = D at e1
  generalize ((m⁻¹).val.submatrix Subtype.val Subtype.val : Matrix (l.β.B i) (l.β.B i) 𝕜) = A' at e2
  generalize ((m⁻¹).val.submatrix Subtype.val Subtype.val : Matrix {a // ¬ l.β.blk a = i} {a // ¬ l.β.blk a = i} 𝕜) = D' at e2
  have k1 : kap l i (A * A') (D * D') = kap l i 1 1 := by
    rw [← kap_mul, ← e1, ← e2, ← Units.val_mul, mul_inv_cancel, kap_one, Units.val_one]
  have k2 : kap l i (A' * A) (D' * D) = kap l i 1 1 := by
    rw [← kap_mul, ← e1, ← e2, ← Units.val_mul, inv_mul_cancel, kap_one, Units.val_one]
  obtain ⟨a1, d1⟩ := kap_inj k1
  obtain ⟨a2, d2⟩ := kap_inj k2
  let U : GL (l.β.B i) 𝕜 := ⟨A, A', a1, a2⟩
  refine ⟨UnitaryConverseTheorem.B.sL l 𝕜 i U, fun g => Units.ext ?_⟩
  rw [Units.val_mul, Units.val_mul, blockGLEmbedding_val, blockGLEmbedding_val, map_mul, map_mul, map_inv, UnitaryConverseTheorem.B.r_s, e1, e2, kap_mul, kap_mul,
    mul_one, d1]
  rfl
end blk
end UnitaryTraceFormula.ArchimedeanBlockInduction
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
namespace ProjectionCommutation
variable {n : ℕ}
theorem r_le (β : SymplecticTransfer.Blocks n) : β.r ≤ n := by
  simpa using Fintype.card_le_of_surjective _ β.surj
theorem m_eq (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) : Fintype.card (l.β.B i) = l.m i := by
  rw [Fintype.card_congr (l.e i).toEquiv, Fintype.card_fin]
theorem m_pos (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) : 0 < l.m i := by
  rw [← m_eq]
  obtain ⟨a, ha⟩ := l.β.surj i
  exact Fintype.card_pos_iff.2 ⟨⟨a, ha⟩⟩
theorem sum_m (l : UnitaryConverseTheorem.Lev n) : ∑ i, l.m i = n := by
  simp_rw [← m_eq]
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv l.β.blk), Fintype.card_fin]
theorem exists_max {K : CharactersWithLocalConditions.Fld} [NumberField K] (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (h : ∃ β : SymplecticTransfer.Blocks n, 2 ≤ β.r ∧ ¬ CTz β F) :
    ∃ β : SymplecticTransfer.Blocks n, 2 ≤ β.r ∧ ¬ CTz β F ∧ ∀ β', Fine β β' → CTz β' F := by
  classical
  let P : ℕ → Prop := fun r => ∃ β : SymplecticTransfer.Blocks n, β.r = r ∧ 2 ≤ β.r ∧ ¬ CTz β F
  obtain ⟨β₀, h₀, h₁⟩ := h
  have hP : P (Nat.findGreatest P n) := Nat.findGreatest_spec (P := P) (r_le β₀) ⟨β₀, rfl, h₀, h₁⟩
  obtain ⟨β, hr, h2, hc⟩ := hP
  refine ⟨β, h2, hc, fun β' hf => ?_⟩
  by_contra hne
  have : β'.r ≤ Nat.findGreatest P n := Nat.le_findGreatest (r_le β') ⟨β', rfl, by have := hf.1; omega, hne⟩
  have := hf.1
  omega
end ProjectionCommutation
theorem eigToDat_of (h1 : ExistsNonzeroConstantTerm) (h2 : CuspidalDataOfConstantTerm) (h3 : SphericalOfConstantTerm) (h4 : SatakeOfConstantTerm) (h5 : InfCharOfConstantTerm) (h6 : LevelOfConstantTerm)
    (t1 : TwInf) (t2 : TwSat) (t3 : TwLvl) : EigToDat := by
  intro K _ n J V F lam c hn hJ hV hF hA hH
  obtain ⟨β, hβ2, hβc, hβf⟩ := ProjectionCommutation.exists_max F (h1 K n J F lam hn hJ hF hA)
  obtain ⟨l, ρ, z, R, Φ, hl, hI, hT⟩ := h2 K n J V F lam c β hn hJ hV hF hA hH hβ2 hβc hβf
  subst hl
  let B : AutomorphicTensorProduct.Isob K := Finset.univ.val.map fun i => AutomorphicTensorProduct.cf ((ρ i).twAbs (z i)) (ProjectionCommutation.m_pos l i)
  have memB : ∀ π ∈ B, ∃ i, π = AutomorphicTensorProduct.cf ((ρ i).twAbs (z i)) (ProjectionCommutation.m_pos l i) := by
    intro π hπ
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
    exact ⟨i, rfl⟩
  have kinv : ∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n) → ∀ h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K),
      GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) →
      (∀ u, u ≠ v → GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) h = 1) → ∀ a, Φ (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n))) = Φ a := by
    intro v hv h hk h1 a
    refine hT.jinv h (fun u => ?_) a
    by_cases hu : u = v
    · subst hu; rw [hv]; exact hk
    · rw [h1 u hu]; exact one_mem _
  have sph : ∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n) → AutomorphicTensorProduct.SphI B v := by
    intro v hv π hπ
    obtain ⟨i, rfl⟩ := memB π hπ
    exact AutomorphicTensorProduct.Sl.sph_abs (z i) (h3 K n l ρ z R Φ v hI (kinv v hv) i)
  refine ⟨B, ?_, ?_, ?_, ?_, sph, ?_⟩
  · simpa [B] using hβ2
  · simp only [AutomorphicTensorProduct.rank, B, Multiset.map_map, Function.comp_def]
    rw [← Finset.sum_eq_multiset_sum]
    exact ProjectionCommutation.sum_m l
  · intro τ
    rw [← h5 K n l ρ z R Φ τ (lam τ) hI hT.finiteDimensionalCompactTranslates hT.smR hT.smC (fun ℓ => hT.arch τ ℓ)]
    simp only [B, Multiset.bind_map]
    exact Multiset.bind_congr fun i _ => t1 K _ (ρ i) (z i) τ (ProjectionCommutation.m_pos l i)
  · intro v hv
    refine ⟨sph v (hV v hv), fun k hk => ?_⟩
    rw [h4 K n l ρ z R Φ v (c v) hI (kinv v (hV v hv)) (fun k hk ℓ a => hT.hk ℓ v hv k hk a) k hk]
    congr 1
    simp only [AutomorphicTensorProduct.satI, B, Multiset.bind_map]
    exact Multiset.bind_congr fun i _ =>
      (t2 K _ (ρ i) (z i) v (ProjectionCommutation.m_pos l i) (h3 K n l ρ z R Φ v hI (kinv v (hV v hv)) i)).symm
  · intro e he π hπ
    obtain ⟨i, rfl⟩ := memB π hπ
    exact t3 K _ (ρ i) (z i) e (h6 K n l ρ z R Φ e hI hT.finiteDimensionalCompactTranslates (fun h hh a => hT.jinv h (fun v => he v (hh v)) a) i)
end TwistedTraceFormula.S
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
theorem eigToDat_of' (h1 : ExistsNonzeroConstantTermSmooth) (h2 : CuspidalDataOfConstantTermDegree) (h3 : SphericalOfConstantTerm) (h4 : SatakeOfConstantTerm) (h5 : InfCharOfConstantTermBlock) (h6 : LevelOfConstantTermDegree)
    (t1 : TwInf) (t2 : TwSat) (t3 : TwLvl') : EigToDat' := by
  intro K _ n J V F lam c d hn hJ hV hF hum hd hA hH
  obtain ⟨β, hβ2, hβc, hβf⟩ := ProjectionCommutation.exists_max F (h1 K n J F lam hn hJ hF hum hA)
  obtain ⟨l, ρ, z, R, Φ, hl, hI, hT, hB, hΦd⟩ := h2 K n J V F lam c β d hn hJ hV hF hum hd hA hH hβ2 hβc hβf
  subst hl
  let B : AutomorphicTensorProduct.Isob K := Finset.univ.val.map fun i => AutomorphicTensorProduct.cf ((ρ i).twAbs (z i)) (ProjectionCommutation.m_pos l i)
  have memB : ∀ π ∈ B, ∃ i, π = AutomorphicTensorProduct.cf ((ρ i).twAbs (z i)) (ProjectionCommutation.m_pos l i) := by
    intro π hπ
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
    exact ⟨i, rfl⟩
  have kinv : ∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n) → ∀ h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K),
      GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) →
      (∀ u, u ≠ v → GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) h = 1) → ∀ a, Φ (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n))) = Φ a := by
    intro v hv h hk h1 a
    refine hT.jinv h (fun u => ?_) a
    by_cases hu : u = v
    · subst hu; rw [hv]; exact hk
    · rw [h1 u hu]; exact one_mem _
  have sph : ∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n) → AutomorphicTensorProduct.SphI B v := by
    intro v hv π hπ
    obtain ⟨i, rfl⟩ := memB π hπ
    exact AutomorphicTensorProduct.Sl.sph_abs (z i) (h3 K n l ρ z R Φ v hI (kinv v hv) i)
  refine ⟨B, ?_, ?_, ?_, ?_, sph, ?_⟩
  · simpa [B] using hβ2
  · simp only [AutomorphicTensorProduct.rank, B, Multiset.map_map, Function.comp_def]
    rw [← Finset.sum_eq_multiset_sum]
    exact ProjectionCommutation.sum_m l
  · intro τ
    rw [← h5 K n l ρ z R Φ τ (lam τ) hI hB hT.finiteDimensionalCompactTranslates hT.smR hT.smC (fun ℓ => hT.arch τ ℓ)]
    simp only [B, Multiset.bind_map]
    exact Multiset.bind_congr fun i _ => t1 K _ (ρ i) (z i) τ (ProjectionCommutation.m_pos l i)
  · intro v hv
    refine ⟨sph v (hV v hv), fun k hk => ?_⟩
    rw [h4 K n l ρ z R Φ v (c v) hI (kinv v (hV v hv)) (fun k hk ℓ a => hT.hk ℓ v hv k hk a) k hk]
    congr 1
    simp only [AutomorphicTensorProduct.satI, B, Multiset.bind_map]
    exact Multiset.bind_congr fun i _ =>
      (t2 K _ (ρ i) (z i) v (ProjectionCommutation.m_pos l i) (h3 K n l ρ z R Φ v hI (kinv v (hV v hv)) i)).symm
  · intro e he π hπ
    obtain ⟨i, rfl⟩ := memB π hπ
    exact t3 K _ (ρ i) (z i) e d
      (h6 K n l ρ z R Φ e d hI hT.finiteDimensionalCompactTranslates hΦd (fun h hh a => hT.jinv h (fun v => he v (hh v)) a) i)
end TwistedTraceFormula.S
end
end
