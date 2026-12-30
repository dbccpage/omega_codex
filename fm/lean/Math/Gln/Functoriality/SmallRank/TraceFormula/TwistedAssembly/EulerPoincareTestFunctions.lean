import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.ProductLaplacians
import Mathlib
import Gln.Functoriality.SmallRank.Statements.TraceFormula.TwistedTraceFormula
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.Multiplicativity
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
section
open MeasureTheory Matrix Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.E
open UnitaryBaseChange
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] {μ : Measure G}
theorem sc_cont {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (h : ∀ P Q, Continuous fun x => Φ x P Q) :
    Continuous (S.sc Φ) := by
  unfold Sym.sc
  have : Continuous Φ := continuous_matrix h
  exact (continuous_const.matrix_mul this).matrix_trace
theorem W_cont (w : S.CoefficientSystem δ) : Continuous fun x => (w.I * w.W x).trace := by
  have hW : Continuous fun x => w.W x := continuous_matrix fun a b => by
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨F, hF, e⟩ := w.sm a b x
    have c : ContinuousAt (fun y => F (S.r y)) x := (hF.continuous.comp S.emb.continuous).continuousAt
    exact c.congr (e.mono fun y hy => hy.symm)
  exact (continuous_const.matrix_mul hW).matrix_trace
theorem phi_zero (w : S.CoefficientSystem δ) {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} {x : G} (h : Φ x = 0) :
    w.φ Φ x = 0 := by
  simp [Sym.CoefficientSystem.φ, Sym.sc, h]
theorem phi_cont (w : S.CoefficientSystem δ) {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (h : EulerPoincareKernel S μ Φ) :
    Continuous (w.φ Φ) := by
  unfold Sym.CoefficientSystem.φ
  exact (Complex.continuous_ofReal.comp (sc_cont h.cont)).mul (W_cont w)
theorem phi_cs (w : S.CoefficientSystem δ) {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (h : EulerPoincareKernel S μ Φ) :
    HasCompactSupport (w.φ Φ) := by
  have hc : IsCompact (⋃ P, ⋃ Q, tsupport fun x => Φ x P Q) :=
    isCompact_iUnion fun P => isCompact_iUnion fun Q => h.cs P Q
  refine HasCompactSupport.intro hc fun x hx => phi_zero w ?_
  ext P Q
  by_contra hne
  exact hx (Set.mem_iUnion.2 ⟨P, Set.mem_iUnion.2 ⟨Q, subset_tsupport _ hne⟩⟩)
end TwistedTraceFormula.E
end
end
section
open MeasureTheory Matrix Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.E
open UnitaryBaseChange
open scoped Pointwise Matrix.Norms.Operator
theorem tube {G I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype I] {K : Set G}
    (hK : IsCompact K) {V : Set (I → G)} (hV : IsOpen V) (h : Set.pi Set.univ (fun _ => K) ⊆ V) :
    ∃ U : Set G, IsOpen U ∧ K ⊆ U ∧ ∀ x : I → G, (∀ i, x i ∈ U) → x ∈ V := by
  obtain ⟨W, hW, hKW⟩ := compact_open_separated_mul_right (isCompact_univ_pi fun _ => hK) hV h
  obtain ⟨J, u, hu, hJ⟩ := isOpen_pi_iff.1 isOpen_interior (1 : I → G) (mem_interior_iff_mem_nhds.2 hW)
  have oW : IsOpen (⋂ i ∈ J, u i) := isOpen_biInter_finset fun i hi => (hu i hi).1
  have oneW : (1 : G) ∈ ⋂ i ∈ J, u i := Set.mem_iInter₂.2 fun i hi => (hu i hi).2
  refine ⟨K * ⋂ i ∈ J, u i, oW.mul_left, fun k hk => ⟨k, hk, 1, oneW, mul_one k⟩, fun x hx => ?_⟩
  choose k hk w hw e using fun i => Set.mem_mul.1 (hx i)
  refine hKW ⟨k, fun i _ => hk i, w, interior_subset (hJ fun i hi => ?_), funext e⟩
  exact Set.mem_iInter₂.1 (hw i) i hi
variable {N d : ℕ} {a : Fin N → ℤ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} (hw : DefiniteUnitaryGroup.IsHighestWeightRep a ξ)
  (μ : Measure (GL (Fin N) ℂ)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {Φ : GL (Fin N) ℂ → Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℝ} (hΦ : EulerPoincareKernel (complexGLSymmetricSpace N) μ Φ)
  {k : GL (Fin N) ℂ} (hk : (complexGLSymmetricSpace N).Ell k)
include hΦ hk
theorem orb_cont : Continuous fun y => (Wt.generalLinearCoefficientSystem hw).φ Φ (((complexGLSymmetricSpace N).θ y)⁻¹ * k * y) :=
  (phi_cont _ hΦ).comp ((((complexGLSymmetricSpace N).θ_cont.inv).mul continuous_const).mul continuous_id)
theorem orb_cs : HasCompactSupport fun y => (Wt.generalLinearCoefficientSystem hw).φ Φ (((complexGLSymmetricSpace N).θ y)⁻¹ * k * y) := by
  refine HasCompactSupport.intro (hk.prop _ (phi_cs (Wt.generalLinearCoefficientSystem hw) hΦ)) fun y hy => ?_
  by_contra hne
  exact hy (subset_tsupport _ hne)
theorem orb_int (h1 : ∫ x, (complexGLSymmetricSpace N).sc Φ (((complexGLSymmetricSpace N).θ x)⁻¹ * k * x) ∂μ = 1) :
    ∫ y, (Wt.generalLinearCoefficientSystem hw).φ Φ (((complexGLSymmetricSpace N).θ y)⁻¹ * k * y) ∂μ = (ξ (k * k)).trace := by
  rw [UnitaryGeometricSide.arch_int μ (Wt.generalLinearCoefficientSystem hw) Φ k 1 k (by simp) h1, Wt.generalLinearCoefficientSystem_tr, (complexGLSymmetricSpace N).θK k hk.mem]
end TwistedTraceFormula.E
end
end
section
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace TwistedTraceFormula
namespace ProductMeasureFactor
variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fintype ι] [Nonempty ι]
theorem right_of_pi (μ : Measure G) [μ.IsHaarMeasure] (h : (Measure.pi fun _ : ι => μ).IsMulRightInvariant) :
    μ.IsMulRightInvariant := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty ι›
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  have p0 : μ K ≠ 0 := (Measure.measure_pos_of_mem_nhds μ hK1).ne'
  have pt : μ K ≠ ∞ := hK.measure_ne_top
  have P : ∀ t : Set G, ∏ i, μ (Function.update (fun _ : ι => K) i0 t i) =
      μ t * μ K ^ (Finset.univ.erase i0).card := by
    intro t
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), Function.update_self, ← Finset.prod_const]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have key : ∀ (g : G) (s : Set G), μ ((· * g) ⁻¹' s) = μ s := by
    intro g s
    have hpre : (· * (Pi.mulSingle i0 g : ι → G)) ⁻¹' univ.pi (Function.update (fun _ : ι => K) i0 s) =
        univ.pi (Function.update (fun _ : ι => K) i0 ((· * g) ⁻¹' s)) := by
      ext x
      simp only [mem_preimage, mem_univ_pi, Pi.mul_apply]
      refine forall_congr' fun i => ?_
      by_cases hi : i = i0
      · subst hi; simp
      · simp [Function.update_of_ne hi, Pi.mulSingle_eq_of_ne hi]
    have e := measure_preimage_mul_right (Measure.pi fun _ : ι => μ) (Pi.mulSingle i0 g : ι → G)
      (univ.pi (Function.update (fun _ : ι => K) i0 s))
    rw [hpre, Measure.pi_pi, Measure.pi_pi, P, P] at e
    exact (ENNReal.mul_left_inj (pow_ne_zero _ p0) (ENNReal.pow_ne_top pt)).1 e
  refine ⟨fun g => ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_mul_const g) hs, key g s]
theorem fac [m : MeasurableSpace (ι → G)] [BorelSpace (ι → G)] (μG : Measure (ι → G)) [μG.IsHaarMeasure]
    [μG.IsMulRightInvariant] : ∃ μ : Measure G, μ.IsHaarMeasure ∧ μ.IsMulRightInvariant ∧
      (∀ s : ι → Set G, (∀ i, MeasurableSet (s i)) → μG (univ.pi s) = ∏ i, μ (s i)) ∧
      ∀ a : ι → G → ℂ, ∫ x, ∏ i, a i (x i) ∂μG = ∏ i, ∫ y, a i y ∂μ := by
  obtain rfl : m = MeasurableSpace.pi :=
    (BorelSpace.measurable_eq (α := ι → G)).trans (Pi.borelSpace (X := fun _ : ι => G)).measurable_eq.symm
  let μ₀ : Measure G := Measure.haar
  let c := Measure.haarScalarFactor μG (Measure.pi fun _ : ι => μ₀)
  have hc : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have e : μG = c • Measure.pi fun _ : ι => μ₀ := Measure.isMulLeftInvariant_eq_smul _ _
  have hd : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  let t : ℝ≥0 := c ^ ((Fintype.card ι : ℝ)⁻¹)
  have ht : t ^ Fintype.card ι = c := NNReal.rpow_inv_natCast_pow c hd
  have ht0 : t ≠ 0 := fun h => by
    rw [h, zero_pow hd] at ht
    exact hc.ne ht
  haveI : (t • μ₀).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul μ₀ ht0
  have pe : Measure.pi (fun _ : ι => t • μ₀) = μG := by
    refine Measure.pi_eq fun s _ => ?_
    rw [e, Measure.smul_apply, Measure.pi_pi]
    simp only [Measure.smul_apply]
    simp only [ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [← ht]
    simp
  refine ⟨t • μ₀, inferInstance, right_of_pi (ι := ι) _ (by rw [pe]; infer_instance), fun s _ => ?_, fun a => ?_⟩
  · rw [← pe, Measure.pi_pi]
  · rw [← pe]
    exact integral_fintype_prod_eq_prod _
end ProductMeasureFactor
end TwistedTraceFormula
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
def tf (a : (A0 E n).ArchimedeanGLProduct → ℂ) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ :=
  d.g.tensorTestFunction₂ a (φ ∘ e0 E (n + 1))
def complexPlacesProduct (a : (A0 E n).I → GL (Fin (n + 1)) ℂ → ℂ) : (A0 E n).ArchimedeanGLProduct → ℂ := fun x => ∏ i, a i (x i)
def JT (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ) (f : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) : ℂ :=
  ∫ x in d.g.D, (F x : ℂ) * SimpleTraceFormula.AutomorphicKernel d.g.Γ f (d.g.θ x) x ∂d.g.μ
end TwistedTraceFormula
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
theorem truncatedTrace_eq_integral_of_eq_one (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ) (f : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ)
    (h : ∀ x, SimpleTraceFormula.AutomorphicKernel d.g.Γ f (d.g.θ x) x ≠ 0 → F x = 1) :
    JT d F f = ∫ x in d.g.D, SimpleTraceFormula.AutomorphicKernel d.g.Γ f (d.g.θ x) x ∂d.g.μ := by
  unfold JT
  congr 1
  funext x
  by_cases hx : SimpleTraceFormula.AutomorphicKernel d.g.Γ f (d.g.θ x) x = 0
  · rw [hx, mul_zero]
  · rw [h x hx, Complex.ofReal_one, one_mul]
theorem s1 (F : ℝ → AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ) (f : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ)
    (hF : ∀ Q : Set (AutomorphicRepresentationsGL.GA E (Fin (n + 1))), IsCompact Q →
      ∀ᶠ T in atTop, ∀ γ ∈ d.g.Γ, ∀ y ∈ Q, F T (γ * y) = 1)
    (hK : ∃ Q, IsCompact Q ∧ ∀ x, SimpleTraceFormula.AutomorphicKernel d.g.Γ f (d.g.θ x) x ≠ 0 → ∃ γ ∈ d.g.Γ, ∃ y ∈ Q, x = γ * y) :
    ∀ᶠ T in atTop, JT d (F T) f = ∫ x in d.g.D, SimpleTraceFormula.AutomorphicKernel d.g.Γ f (d.g.θ x) x ∂d.g.μ := by
  obtain ⟨Q, hQ, hK⟩ := hK
  filter_upwards [hF Q hQ] with T hT
  refine truncatedTrace_eq_integral_of_eq_one d _ f fun x hx => ?_
  obtain ⟨γ, hγ, y, hy, rfl⟩ := hK x hx
  exact hT γ hγ y hy
end TwistedTraceFormula
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
def eulerPoincareArchimedeanProduct {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (l : AlgebraicWeight₂ (A0 E n))
    (Φ : (A0 E n).I → GL (Fin (n + 1)) ℂ → Matrix (Finset (Sy.ιP (n + 1))) (Finset (Sy.ιP (n + 1))) ℝ) :
    (A0 E n).ArchimedeanGLProduct → ℂ := complexPlacesProduct fun i => (Wt.generalLinearCoefficientSystem (l.hw i)).φ (Φ i)
def C1 : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (F : ℝ → AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ),
  UnitaryTraceFormula.GeoAt (A0 E n) → EllipticOrbitsProperAt (A0 E n) → FinAt (A0 E n) → EulerPoincareLefschetz →
  TwistedSetting (A0 E n) d.g (symP (n + 1) (A0 E n).I) (cfP l.hw) 1 (fun i g => (l.ξ i g).trace) →
  (∀ Q : Set (AutomorphicRepresentationsGL.GA E (Fin (n + 1))), IsCompact Q → ∀ᶠ T in atTop, ∀ γ ∈ d.g.Γ, ∀ y ∈ Q, F T (γ * y) = 1) →
  SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ → (∀ (b : (StandardMatrixAlgebra E (n + 1))ˣ) (x : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))), (φ ∘ e0 E (n + 1)) (star x * rat (E := E) b * x) ≠ 0 → IsRegularSemisimpleUnit (E := E) (n + 1) (twistedNorm₂ b)) →
  ∀ μl : (A0 E n).I → Measure (GL (Fin (n + 1)) ℂ),
    (∀ i, (μl i).IsHaarMeasure ∧ (μl i).IsMulRightInvariant) →
    (∀ a : (A0 E n).I → GL (Fin (n + 1)) ℂ → ℂ, (∀ i, Continuous (a i) ∧ HasCompactSupport (a i)) →
      ∫ x, ∏ i, a i (x i) ∂d.μG = ∏ i, ∫ y, a i y ∂μl i) →
  ∃ U : (A0 E n).I → Set (GL (Fin (n + 1)) ℂ), (∀ i, IsOpen (U i) ∧ ((complexGLSymmetricSpace (n + 1)).K : Set _) ⊆ U i) ∧
  ∀ Φ : (A0 E n).I → GL (Fin (n + 1)) ℂ → Matrix (Finset (Sy.ιP (n + 1))) (Finset (Sy.ιP (n + 1))) ℝ,
    (∀ i, EulerPoincareKernel (complexGLSymmetricSpace (n + 1)) (μl i) (Φ i) ∧ ∀ x ∉ U i, Φ i x = 0) →
    ∀ᶠ T in atTop, JT d (F T) (tf d (eulerPoincareArchimedeanProduct l Φ) φ) = 2 * UnitaryTraceFormula.TwistedEllipticSum (A0 E n) d.g.μf l.χ (φ ∘ e0 E (n + 1))
end TwistedTraceFormula
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
def MeasFac : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n),
  ∃ μ : Measure (GL (Fin (n + 1)) ℂ), μ.IsHaarMeasure ∧ μ.IsMulRightInvariant ∧
    (∀ s : (A0 E n).I → Set (GL (Fin (n + 1)) ℂ), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i)) ∧
    ∀ a : (A0 E n).I → GL (Fin (n + 1)) ℂ → ℂ, (∀ i, Continuous (a i) ∧ HasCompactSupport (a i)) →
      ∫ x, ∏ i, a i (x i) ∂d.μG = ∏ i, ∫ y, a i y ∂μ
def HeckeBd : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ)
  (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E)) (u : Pl E) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ)
  (P : MvPolynomial (V × Fin (n + 1)) ℂ), IsLevel J → u ∉ V → UnitaryLift.cP u ∉ V → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  TestFn J u φ → ∃ B R : ℝ, 1 ≤ B ∧ 1 ≤ R ∧ ∀ m : ℕ, TestFn J u (hP V (P ^ m) φ) ∧
    (∀ y, ‖hP V (P ^ m) φ y‖ ≤ B ^ (m + 1)) ∧
    ∀ y, hP V (P ^ m) φ y ≠ 0 → C.lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) ≤ R * (m + 1) ∧
      C.lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))⁻¹ ≤ R * (m + 1)
end TwistedTraceFormula
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
namespace EulerPoincareTestFunction
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
theorem continuous_eulerPoincareArchimedeanProduct {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (l : AlgebraicWeight₂ (A0 E n))
    {μl : (A0 E n).I → Measure (GL (Fin (n + 1)) ℂ)}
    {Φ : (A0 E n).I → GL (Fin (n + 1)) ℂ → Matrix (Finset (Sy.ιP (n + 1))) (Finset (Sy.ιP (n + 1))) ℝ}
    (h : ∀ i, EulerPoincareKernel (complexGLSymmetricSpace (n + 1)) (μl i) (Φ i)) : Continuous (eulerPoincareArchimedeanProduct l Φ) :=
  continuous_finsetProd _ fun i _ => (TwistedTraceFormula.E.phi_cont _ (h i)).comp (continuous_apply i)
theorem hasCompactSupport_eulerPoincareArchimedeanProduct {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (l : AlgebraicWeight₂ (A0 E n))
    {μl : (A0 E n).I → Measure (GL (Fin (n + 1)) ℂ)}
    {Φ : (A0 E n).I → GL (Fin (n + 1)) ℂ → Matrix (Finset (Sy.ιP (n + 1))) (Finset (Sy.ιP (n + 1))) ℝ}
    (h : ∀ i, EulerPoincareKernel (complexGLSymmetricSpace (n + 1)) (μl i) (Φ i)) : HasCompactSupport (eulerPoincareArchimedeanProduct l Φ) := by
  refine HasCompactSupport.intro (isCompact_univ_pi fun i => TwistedTraceFormula.E.phi_cs (Wt.generalLinearCoefficientSystem (l.hw i)) (h i)) fun x hx => ?_
  obtain ⟨i, hi⟩ := by simpa [Set.mem_pi] using hx
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  by_contra hne
  exact hi (subset_tsupport _ hne)
theorem c1 : C1 := by
  intro E _ _ n d l F φ hGeo hPrp hFin hEP hSet hF hφ hreg μl hμ hprod
  have := d.lgH
  have := d.lgF
  have lgGI : SimpleTraceFormula.LG (A0 E n).ArchimedeanUnitaryProduct := { toBorelSpace := ⟨rfl⟩ }
  have lgGF : SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1))) := Sf.locallyCompactGroup_finiteAdelicUnitaryGroup
  have hl : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (φ ∘ e0 E (n + 1)) :=
    ⟨hφ.1.comp_continuous (e0 E (n + 1)).continuous, hφ.2.comp_homeomorph (e0 E (n + 1)).toHomeomorph⟩
  obtain ⟨Fs, V, hFs, hV, hKV, key⟩ := (hGeo hPrp hFin _ _ _ _).1 d.g (symP (n + 1) (A0 E n).I) (cfP l.hw) 1 _ hSet
    (φ ∘ e0 E (n + 1)) hl hreg
  have memK : ∀ k : (A0 E n).ArchimedeanGLProduct, k ∈ (symP (n + 1) (A0 E n).I).K ↔ ∀ i, k i ∈ (complexGLSymmetricSpace (n + 1)).K :=
    fun k => Sym.pi_mem_K _ _ _ _
  have ell : ∀ k ∈ Fs, ∀ i, (complexGLSymmetricSpace (n + 1)).Ell (k i) := fun k hk i =>
    complexGLSymmetricSpace_elliptic_of_separable (k i) ((memK k).1 (hFs k hk).1 i) ((hFs k hk).2 i)
  have hloc : ∀ (k : (A0 E n).ArchimedeanGLProduct) (i : (A0 E n).I), ∃ W : Set (GL (Fin (n + 1)) ℂ), IsOpen W ∧
      ((complexGLSymmetricSpace (n + 1)).K : Set _) ⊆ W ∧ (k ∈ Fs → ∀ Φ, EulerPoincareKernel (complexGLSymmetricSpace (n + 1)) (μl i) Φ → (∀ x ∉ W, Φ x = 0) →
        ∫ x, (complexGLSymmetricSpace (n + 1)).sc Φ (((complexGLSymmetricSpace (n + 1)).θ x)⁻¹ * k i * x) ∂μl i = 1) := by
    intro k i
    by_cases hk : k ∈ Fs
    · obtain ⟨W, a, b, c⟩ := hEP _ _ _ _ (complexGLSymmetricSpace (n + 1)) (μl i) (hμ i).1 (hμ i).2 (k i) (ell k hk i)
      exact ⟨W, a, b, fun _ => c⟩
    · exact ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun h => absurd h hk⟩
  choose W hW1 hW2 hW3 using hloc
  obtain ⟨U₀, hU₀, hKU₀, hU₀V⟩ := TwistedTraceFormula.E.tube (I := (A0 E n).I) (complexGLSymmetricSpace (n + 1)).cpt hV fun k hk =>
    hKV ((memK k).2 fun i => hk i (Set.mem_univ i))
  refine ⟨fun i => U₀ ∩ ⋂ k ∈ Fs, W k i, fun i => ⟨hU₀.inter (isOpen_biInter_finset fun k _ => hW1 k i),
    Set.subset_inter hKU₀ (Set.subset_iInter₂ fun k _ => hW2 k i)⟩, fun Φ hΦ => ?_⟩
  have hE : ∀ i, EulerPoincareKernel (complexGLSymmetricSpace (n + 1)) (μl i) (Φ i) := fun i => (hΦ i).1
  have h0 : ∀ x ∉ V, eulerPoincareArchimedeanProduct l Φ x = 0 := fun x hx => by
    obtain ⟨i, hi⟩ := not_forall.1 fun h => hx (hU₀V x h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (TwistedTraceFormula.E.phi_zero _ ((hΦ i).2 _ fun h => hi h.1))
  have horb : ∀ k ∈ Fs, ∫ x, eulerPoincareArchimedeanProduct l Φ (((symP (n + 1) (A0 E n).I).θ x)⁻¹ * k * x) ∂d.g.μG =
      ∏ i, (l.ξ i (k i * k i)).trace := fun k hk => by
    have hp := hprod (fun i y => (Wt.generalLinearCoefficientSystem (l.hw i)).φ (Φ i) (((complexGLSymmetricSpace (n + 1)).θ y)⁻¹ * k i * y)) fun i => by
      have := (hμ i).1
      have := (hμ i).2
      exact ⟨TwistedTraceFormula.E.orb_cont (l.hw i) (μl i) (hE i) (ell k hk i), TwistedTraceFormula.E.orb_cs (l.hw i) (μl i) (hE i) (ell k hk i)⟩
    refine hp.trans (Finset.prod_congr rfl fun i _ => ?_)
    have := (hμ i).1
    have := (hμ i).2
    exact TwistedTraceFormula.E.orb_int (l.hw i) (μl i) (hE i) (ell k hk i) (hW3 k i hk _ (hE i) fun x hx =>
      (hΦ i).2 x fun h => hx (Set.mem_iInter₂.1 h.2 k hk))
  obtain ⟨hQ, hI⟩ := key (eulerPoincareArchimedeanProduct l Φ) (continuous_eulerPoincareArchimedeanProduct l hE) (hasCompactSupport_eulerPoincareArchimedeanProduct l hE) h0 horb
  have e : (fun x => eulerPoincareArchimedeanProduct l Φ (1⁻¹ * x)) = eulerPoincareArchimedeanProduct l Φ := by funext x; simp
  rw [e] at hQ hI
  filter_upwards [s1 d F (tf d (eulerPoincareArchimedeanProduct l Φ) φ) hF hQ] with T hT
  rw [hT]
  exact hI
end EulerPoincareTestFunction
end TwistedTraceFormula
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
theorem measFac : MeasFac := by
  intro E _ _ n d
  have := d.lgH
  have := d.hG
  have : Nonempty (A0 E n).I := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
    exact ⟨⟨w, IsTotallyComplex.isComplex w⟩⟩
  obtain ⟨μ, h1, h2, h3, h4⟩ := ProductMeasureFactor.fac (ι := (A0 E n).I) (G := GL (Fin (n + 1)) ℂ) d.μG
  exact ⟨μ, h1, h2, h3, fun a _ => h4 a⟩
end TwistedTraceFormula
end
end
