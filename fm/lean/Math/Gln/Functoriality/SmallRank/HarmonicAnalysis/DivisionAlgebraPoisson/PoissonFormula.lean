import Gln.Functoriality.SmallRank.HarmonicAnalysis.DivisionAlgebraPoisson.TestFunctionsInFrame
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField MeasureTheory
open AutomorphicRepresentationsGL (RP CP GA)
open AutomorphyLiftingStatement (Ad)
open AdelicSymplecticBasics (Pl)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped SimpleTraceFormula.BoundedConductorFiniteness
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
theorem split_units {B : Type} [DivisionRing B] (F : B → ℂ) (hF : Summable F) :
    Summable (fun ξ : Bˣ => F ξ) ∧ ∑' ξ, F ξ = F 0 + ∑' ξ : Bˣ, F ξ := by
  let eU : Bˣ ≃ ({0}ᶜ : Set B) := unitsEquivNeZero.trans (Equiv.subtypeEquivRight fun x => by simp)
  have hs : Summable (fun ξ : ({0}ᶜ : Set B) => F ξ) := hF.subtype _
  have h1 : Summable (fun ξ : Bˣ => F ξ) := (Equiv.summable_iff eU (f := fun ξ : ({0}ᶜ : Set B) => F ξ)).2 hs
  refine ⟨h1, ?_⟩
  rw [← Summable.tsum_add_tsum_compl (s := {0}) (hF.subtype _) hs, tsum_singleton (0 : B) F]
  congr 1
  exact (Equiv.tsum_eq eU (fun ξ : ({0}ᶜ : Set B) => F ξ)).symm
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
  [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
  {S : Finset (Pl E)} (f : Fr A S)
theorem fourier_testFunction_eq_tensorFunction {Φ0 : RankinSelbergTheory.AdelicRowVector E ι → ℂ} {H : RankinSelbergTheory.AdelicRowVector E ι → ℂ} (μ : ∀ w : S, Measure (LocalAlgebraAt B w.1)) {m : S → ℕ}
    (hfac : ∀ y : DivisionAlgebraAdelicUnits A, RankinSelbergTheory.FT (PhV e S Φ0 m) (cf A e hn hd (u A y) ᵥ* AdelicTraceGramMatrix A e hn hd) =
        H (ka e hn hd f (f.e y).1 ᵥ* AdelicTraceGramMatrix A e hn hd) *
          ∏ w : S, BoundedConductorFiniteness.FT (localTraceAddChar A e hn hd w.1) (μ w) ((BoundedConductorFiniteness.PrincipalUnitSet w.1 (m w)).indicator 1)
            (((f.e y).2 w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1)) (z : DivisionAlgebraAdelicUnits A) :
    RankinSelbergTheory.FT (PhV e S Φ0 m) (cf A e hn hd (u A z⁻¹) ᵥ* AdelicTraceGramMatrix A e hn hd) =
      PoissonOperatorIdentity.Pm' f (fun w => localTraceAddChar A e hn hd w.1) μ (fun g => H (ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd)) m z := by
  rw [hfac z⁻¹]
  unfold PoissonOperatorIdentity.Pm'
  simp only [map_inv, Prod.fst_inv, Prod.snd_inv, Pi.inv_apply]
theorem ident {Φ0 H : RankinSelbergTheory.AdelicRowVector E ι → ℂ} (μ : ∀ w : S, Measure (LocalAlgebraAt B w.1)) {m : S → ℕ}
    (hSi : ∀ y t : RankinSelbergTheory.AdelicRowVector E ι, (∀ j, (t j).1 = 0 ∧ ∀ v ∉ S, DefiniteUnitaryGroup.ev v (t j).2 = 0) → Φ0 (y + t) = Φ0 y)
    (hSB : RankinSelbergTheory.RapidDecayWithFourier (PhV e S Φ0 m))
    (hfac : ∀ y : DivisionAlgebraAdelicUnits A, RankinSelbergTheory.FT (PhV e S Φ0 m) (cf A e hn hd (u A y) ᵥ* AdelicTraceGramMatrix A e hn hd) =
        H (ka e hn hd f (f.e y).1 ᵥ* AdelicTraceGramMatrix A e hn hd) *
          ∏ w : S, BoundedConductorFiniteness.FT (localTraceAddChar A e hn hd w.1) (μ w) ((BoundedConductorFiniteness.PrincipalUnitSet w.1 (m w)).indicator 1)
            (((f.e y).2 w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1)) (x y : DivisionAlgebraAdelicUnits A) :
    Summable (fun ξ : Bˣ => PoissonOperatorIdentity.PrincipalUnitTensorFunction f (fun g => Φ0 (ka e hn hd f g)) m (x⁻¹ * rationalUnits A ξ * y)) ∧
    Summable (fun ξ : Bˣ => PoissonOperatorIdentity.Pm' f (fun w => localTraceAddChar A e hn hd w.1) μ
      (fun g => H (ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd)) m (x⁻¹ * rationalUnits A ξ * y)) ∧
    ∑' ξ : Bˣ, PoissonOperatorIdentity.PrincipalUnitTensorFunction f (fun g => Φ0 (ka e hn hd f g)) m (x⁻¹ * rationalUnits A ξ * y) =
      ((ab A e hn hd (x⁻¹ * y) : ℝ) : ℂ)⁻¹ * ∑' ξ : Bˣ, PoissonOperatorIdentity.Pm' f (fun w => localTraceAddChar A e hn hd w.1) μ
        (fun g => H (ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd)) m (x⁻¹ * rationalUnits A ξ * y) +
      RankinSelbergTheory.FT (PhV e S Φ0 m) 0 * ((ab A e hn hd (x⁻¹ * y) : ℝ) : ℂ)⁻¹ + -PhV e S Φ0 m 0 := by
  obtain ⟨s1, s2, hid⟩ := poisson_summation_divisionAlgebra A e hn hd (PhV e S Φ0 m) hSB x y
  obtain ⟨t1, e1⟩ := split_units _ s1
  obtain ⟨t2, e2⟩ := split_units _ s2
  have k1 : ∀ ξ : Bˣ, PhV e S Φ0 m (cf A e hn hd (u A x⁻¹ * rB A (ξ : B) * u A y)) =
      PoissonOperatorIdentity.PrincipalUnitTensorFunction f (fun g => Φ0 (ka e hn hd f g)) m (x⁻¹ * rationalUnits A ξ * y) := fun ξ => by
    rw [← toAlgebra_rationalUnits, ← map_mul, ← map_mul, testFunction_coords_eq_tensorFunction A e hn hd f hSi]
  have k2 : ∀ ξ : Bˣ, RankinSelbergTheory.FT (PhV e S Φ0 m) (cf A e hn hd (u A y⁻¹ * rB A ((ξ⁻¹ : Bˣ) : B) * u A x) ᵥ* AdelicTraceGramMatrix A e hn hd) =
      PoissonOperatorIdentity.Pm' f (fun w => localTraceAddChar A e hn hd w.1) μ (fun g => H (ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd)) m
        (x⁻¹ * rationalUnits A ξ * y) := fun ξ => by
    rw [← toAlgebra_rationalUnits, ← map_mul, ← map_mul, ← fourier_testFunction_eq_tensorFunction A e hn hd f μ hfac]
    congr 4
    simp [mul_assoc, map_inv]
  have z1 : PhV e S Φ0 m (cf A e hn hd (u A x⁻¹ * rB A 0 * u A y)) = PhV e S Φ0 m 0 := by simp
  have z2 : RankinSelbergTheory.FT (PhV e S Φ0 m) (cf A e hn hd (u A y⁻¹ * rB A 0 * u A x) ᵥ* AdelicTraceGramMatrix A e hn hd) =
      RankinSelbergTheory.FT (PhV e S Φ0 m) 0 := by simp
  have t2' := (Equiv.summable_iff (Equiv.inv Bˣ)).2 t2
  have e3 := Equiv.tsum_eq (Equiv.inv Bˣ) (fun ξ : Bˣ => RankinSelbergTheory.FT (PhV e S Φ0 m)
    (cf A e hn hd (u A y⁻¹ * rB A (ξ : B) * u A x) ᵥ* AdelicTraceGramMatrix A e hn hd))
  simp only [Equiv.inv_apply, Function.comp_def] at t2' e3
  simp only [k1] at t1 e1
  simp only [k2] at t2' e3
  refine ⟨t1, t2', ?_⟩
  rw [z1] at e1
  rw [z2] at e2
  rw [e3]
  rw [e1, e2] at hid
  linear_combination hid
end SimpleTraceFormula.DivisionAlgebraPoissonSum
end
end
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField MeasureTheory
open AutomorphicRepresentationsGL (RP CP GA)
open AutomorphyLiftingStatement (Ad)
open AdelicSymplecticBasics (Pl)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped SimpleTraceFormula.BoundedConductorFiniteness
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
theorem poissonOperatorIdentity_of_inputs (so : AdelicGroupProperties) (hJ : ModulusEqDetPow) (hS : ModulusRamifiedNorm) (hP : LocalTraceCharactersBoundedConductor) (hT : PoissonTestFunctions) (hG : GodementJacquetIntegrable) (hF : FourierTransformFactorisation) (hA : AdelicModulusProperties) : PoissonOperatorIdentity.AdelicModulusPoissonSummation := by
  intro n E _ _ _ B _ _ _ A S h1 hc hd hdiv hspl _ _ μ' _ D' hD' f
  have := hc
  have := (so E n).lgI
  have := (so E n).lgS S
  have hn : 0 < n := by omega
  set e := Module.finBasis E B
  have hA' := hA n E B A S _ e hn hd h1 hdiv hspl f
  have hJ' := hJ n E B A S _ e hn hd h1 hdiv hspl f
  refine ⟨ab A e hn hd, fun w => localTraceAddChar A e hn hd w.1, hA'.1, fun x => RankinSelbergTheory.ad_pos _, hA'.2.1, hA'.2.2,
    fun g hg => by rw [hJ', hg, one_pow], hS n E B A S _ e hn hd h1 hdiv hspl f,
    fun w => hP n E B A S _ e hn hd h1 hdiv hspl f w.1 w.2, ?_⟩
  intro μ hμ U hU
  obtain ⟨Φ0, ε, hε, hSi, hSB, hcont, hpos, h1ne, hsupp, N, hN, hbd⟩ := hT n E B A S _ e hn hd h1 hdiv hspl f U hU
  obtain ⟨H, hHc, ⟨NH, hNH, hHb⟩, hfac⟩ := hF n E B A S _ e hn hd h1 hdiv hspl f Φ0 hSi hSB μ hμ
  have kc : Continuous fun g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S => ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd :=
    ((continuous_frameCoords_testFunction A e hn hd f).comp continuous_inv).matrix_vecMul continuous_const
  refine ⟨fun g => Φ0 (ka e hn hd f g), fun g => H (ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd), ε, hε, hcont,
    hHc.comp kc, hpos, h1ne, fun g hg hl => hsupp g hg (by rwa [hJ'] at hl), ?_, ?_⟩
  · intro m₀ hm₀
    obtain ⟨⟨k₀, hk₀⟩, -⟩ := hG n E B A S _ e hn hd h1 hdiv hspl f m₀ hm₀ N hN
    obtain ⟨-, σ₀, hσ⟩ := hG n E B A S _ e hn hd h1 hdiv hspl f m₀ hm₀ NH hNH
    refine ⟨fun c d hc0 => ?_, σ₀, fun σ hσ' => ?_⟩
    · obtain ⟨C, hC⟩ := hbd k₀
      have hi := (hk₀ k₀ le_rfl c d hc0).const_mul C
      simp only [hJ']
      refine hi.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
      obtain ⟨hb1, hb2⟩ := hC (ka e hn hd f g)
      by_cases hl : RankinSelbergTheory.Lev N (zeroAtPlaces₂ S (ka e hn hd f g))
      · simpa [hl] using hb1
      · have : Φ0 (ka e hn hd f g) = 0 := by_contra fun h => hl (hb2 h)
        simp [this, hl]
    · obtain ⟨k, hk⟩ := hσ σ hσ'
      obtain ⟨C, hC⟩ := hHb k
      have hi := hk.const_mul C
      have hab : Continuous fun g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S => ab A e hn hd (f.j g) :=
        hA'.1.comp (continuous_frameInclusion A f)
      refine hi.mono' ((hHc.comp kc).mul (Complex.continuous_ofReal.comp
        (hab.rpow_const fun g => Or.inl (RankinSelbergTheory.ad_pos _).ne'))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun g => ?_)
      obtain ⟨hb1, hb2⟩ := hC (ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd)
      have hp : 0 ≤ (ab A e hn hd (f.j g)) ^ (-σ) := Real.rpow_nonneg (RankinSelbergTheory.ad_pos _).le _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp, hJ']
      by_cases hl : RankinSelbergTheory.Lev NH (zeroAtPlaces₂ S (ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd))
      · simp only [hl, if_true, mul_one]
        rw [← hJ', ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hb1 hp
      · have : H (ka e hn hd f g⁻¹ ᵥ* AdelicTraceGramMatrix A e hn hd) = 0 := by_contra fun h => hl (hb2 h)
        simp [this, hl]
  · intro m hm
    refine ⟨RankinSelbergTheory.FT (PhV e S Φ0 m) 0, -PhV e S Φ0 m 0, fun x y => ?_⟩
    exact ident A e hn hd f μ hSi (hSB m hm) (hfac m hm) x y
end SimpleTraceFormula.DivisionAlgebraPoissonSum
end
end
