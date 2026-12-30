import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.Existence
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.SpectralComparison
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Matrix
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI coE)
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGalois.ArchimedeanStandardDatum
structure Arc {E : Type} [Field E] (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] (N : ℕ) where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  φ : I → E →+* ℂ
  bij : Function.Bijective fun i => InfinitePlace.mk (φ i)
  ψ : I → 𝔅 →+* Matrix (Fin N) (Fin N) ℂ
  scal : ∀ i a, ψ i (algebraMap E 𝔅 a) = Matrix.scalar (Fin N) (φ i a)
  sg : I → Fin N → ℤˣ
  central : Algebra.IsCentral E 𝔅
  simple : IsSimpleRing 𝔅
  dim : Module.finrank E 𝔅 = N ^ 2
attribute [instance] Arc.fin Arc.dec
section arc
variable {E : Type} [Field E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
abbrev Arc.ArchGeneralLinear : Type := A.I → GL (Fin N) ℂ
def Arc.S (i : A.I) : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun a => ((A.sg i a : ℤ) : ℂ)
abbrev Arc.ArchUnitaryGroup : Type := ∀ i, UnitaryWhittaker.UC (A.S i)
scoped instance (priority := high) measurableSpace_archGroup : MeasurableSpace A.ArchGeneralLinear := borel _
scoped instance (priority := high) instMeasGI : MeasurableSpace A.ArchUnitaryGroup := borel _
def Arc.gl (i : A.I) : 𝔅ˣ →* GL (Fin N) ℂ := Units.map (A.ψ i).toMonoidHom
end arc
section coord
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] {N : ℕ}
  (A : Arc (E := E) 𝔅 N)
def wI (i : A.I) : CP E := ⟨InfinitePlace.mk (A.φ i), IsTotallyComplex.isComplex _⟩
def ix (w : CP E) : A.I := (A.bij.2 w.1).choose
theorem placeIndex_indexedPlace (i : A.I) : ix A (wI A i) = i := A.bij.1 ((A.bij.2 (wI A i).1).choose_spec)
theorem indexedPlace_placeIndex (w : CP E) : wI A (ix A w) = w := Subtype.ext (A.bij.2 w.1).choose_spec
def conjAtIndex (i : A.I) : GL (Fin N) ℂ →* GL (Fin N) ℂ := if A.φ i = coE (wI A i) then MonoidHom.id _ else UnitaryBaseChange.MatrixLatticeDatum.cj
theorem conjAtIndex_conjAtIndex (i : A.I) (g : GL (Fin N) ℂ) : conjAtIndex A i (conjAtIndex A i g) = g := by
  unfold conjAtIndex; split_ifs <;> simp [UnitaryBaseChange.MatrixLatticeDatum.conjGL_conjGL₅]
theorem continuous_sw₅ (i : A.I) : Continuous (conjAtIndex A i (N := N)) := by
  unfold conjAtIndex; split_ifs; exacts [continuous_id, UnitaryBaseChange.MatrixLatticeDatum.continuous_conjGL₂]
def eI (gi : A.I → GL (Fin N) ℂ) : SimpleTraceFormula.ArchimedeanGL₄ E N ≃ₜ* A.ArchGeneralLinear where
  toFun x i := gi i * conjAtIndex A i (x.2 (wI A i)) * (gi i)⁻¹
  invFun y := (fun w => absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2),
    fun w => conjAtIndex A (ix A w) ((gi (ix A w))⁻¹ * y (ix A w) * gi (ix A w)))
  left_inv x := by
    refine Prod.ext (funext fun w => absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2))
      (funext fun w => ?_)
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, conjAtIndex_conjAtIndex, indexedPlace_placeIndex]
  right_inv y := by
    funext i
    simp only [placeIndex_indexedPlace, conjAtIndex_conjAtIndex, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
  map_mul' x y := by
    funext i
    simp only [Prod.snd_mul, Pi.mul_apply, map_mul, mul_assoc, inv_mul_cancel_left]
  continuous_toFun := continuous_pi fun i => (continuous_const.mul ((continuous_sw₅ A i).comp
    ((continuous_apply _).comp continuous_snd))).mul continuous_const
  continuous_invFun := Continuous.prodMk (continuous_pi fun w => absurd (IsTotallyComplex.isComplex w.1)
    (InfinitePlace.not_isComplex_iff_isReal.2 w.2)) (continuous_pi fun w => (continuous_sw₅ A _).comp
      ((continuous_const.mul (continuous_apply _)).mul continuous_const))
theorem archimedeanConjugation_apply (gi : A.I → GL (Fin N) ℂ) (x : SimpleTraceFormula.ArchimedeanGL₄ E N) (i : A.I) :
    eI A gi x i = gi i * conjAtIndex A i (x.2 (wI A i)) * (gi i)⁻¹ := rfl
end coord
section std
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
def A0 (n : ℕ) : Arc (E := E) (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1)) (n + 1) where
  I := AutomorphicRepresentationsGL.CP E
  φ := AutomorphicRepresentationsGL.coE
  bij := ⟨fun _ _ h => Subtype.ext (by simpa [AutomorphicRepresentationsGL.coE] using h), fun w =>
    ⟨⟨w, IsTotallyComplex.isComplex w⟩, by simp [AutomorphicRepresentationsGL.coE]⟩⟩
  ψ i := (AutomorphicRepresentationsGL.coE i).mapMatrix
  scal i a := by ext j k; by_cases h : j = k <;> simp [Matrix.algebraMap_matrix_apply, h, Matrix.diagonal]
  sg _ _ := 1
  central := inferInstance
  simple := inferInstance
  dim := by simp [Module.finrank_matrix, sq]
end std
section dt
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
variable (E n) in
def eH : GA E (Fin (n + 1)) ≃ₜ* (A0 E n).ArchGeneralLinear × FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1)) where
  toFun x := (eI (A0 E n) 1 x.1, (UnitaryTraceFormula.e0 E (n + 1)).symm x.2)
  invFun y := ((eI (A0 E n) 1).symm y.1, UnitaryTraceFormula.e0 E (n + 1) y.2)
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by simp
  continuous_toFun := ((eI (A0 E n) 1).continuous.comp continuous_fst).prodMk
    ((UnitaryTraceFormula.e0 E (n + 1)).symm.continuous.comp continuous_snd)
  continuous_invFun := ((eI (A0 E n) 1).symm.continuous.comp continuous_fst).prodMk
    ((UnitaryTraceFormula.e0 E (n + 1)).continuous.comp continuous_snd)
variable (E n) in
set_option synthInstance.maxHeartbeats 400000 in
structure LatticeDatumChoices₃ where
  hS : SimpleTraceFormula.Soft E (n + 1)
  secondHypothesis : SimpleTraceFormula.SmoothedCuspFormsBounded₂
  lgH : LG (A0 E n).ArchGeneralLinear
  lgF : LG (FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1)))
  μG : Measure (A0 E n).ArchGeneralLinear
  μf : Measure (FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1)))
  hG : IsTwoSidedHaarMeasure μG
  hf : IsTwoSidedHaarMeasure μf
  D : Set (GA E (Fin (n + 1)))
  hD : ∀ ν : Measure (GA E (Fin (n + 1))), IsFundamentalDomain (Gam E (n + 1) (Real.log 2)) D ν
namespace LatticeDatumChoices₃
variable (d : LatticeDatumChoices₃ E n)
def μ : Measure (GA E (Fin (n + 1))) := (d.μG.prod d.μf).map (eH E n).symm
theorem haar : d.μ.IsHaarMeasure := by
  have := d.lgH; have := d.lgF; have := d.hS.lgA; have := d.hG; have := d.hf
  exact (eH E n).symm.isHaarMeasure_map _
theorem map_μ : d.μ.map (eH E n) = d.μG.prod d.μf := by
  have := d.lgH; have := d.lgF; have := d.hS.lgA
  have m1 : Measurable (eH E n) := (map_continuous (eH E n)).measurable
  have m2 : Measurable (eH E n).symm := (map_continuous (eH E n).symm).measurable
  rw [μ, Measure.map_map m1 m2,
    show (eH E n ∘ (eH E n).symm : (A0 E n).ArchGeneralLinear × FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1)) → _) = id from funext fun x => by simp,
    Measure.map_id]
instance uh : IsTwoSidedHaarMeasure d.μ := d.hS.uhA _ d.haar
include d in
theorem cnt : Countable (Gam E (n + 1) (Real.log 2)) := d.hS.cnt _
theorem aut : Aut (Gam E (n + 1) (Real.log 2)) (AdelicUnipotentRadicals E (n + 1)) d.μ (ContinuousMulEquiv.refl _) := by
  refine ⟨?_, fun x => Iff.rfl, fun f _ hf => ⟨fun h => h, fun h => h⟩⟩
  exact Measure.map_id
abbrev g : Glob (A0 E n).ArchGeneralLinear (FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1))) :=
  haveI := d.hS.lgA
  haveI := d.cnt
  haveI := d.uh
  { H := GA E (Fin (n + 1))
    lg := d.hS.lgA
    Γ := Gam E (n + 1) (Real.log 2)
    cnt := d.cnt
    μ := d.μ
    uh := d.uh
    D := d.D
    𝒩 := AdelicUnipotentRadicals E (n + 1)
    hD := d.hD _
    vol := (d.hS.fd (Nat.succ_pos _) _ UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos d.μ d.haar).2 _ (d.hD _)
    disc := d.hS.disc (Nat.succ_pos _) _ UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos
    closed := d.hS.closed
    e := eH E n
    μG := d.μG
    μf := d.μf
    hG := d.hG
    hf := d.hf
    prod := d.map_μ
    θ := ContinuousMulEquiv.refl _
    aut := d.aut
    θθ := fun x => rfl
    compactApproximateIdentity₂ := compactApproximateIdentity_of_smoother _ (d.hD _) (d.hS.disc (Nat.succ_pos _) _ UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos)
      ((d.hS.fd (Nat.succ_pos _) _ UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos d.μ d.haar).2 _ (d.hD _))
      (CuspidalSpectrum.smoother d.hS (d.secondHypothesis E _ _ d.μ d.D (d.hD _) (Nat.succ_pos _) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos)) }
end LatticeDatumChoices₃
end dt
end ArtinGalois.ArchimedeanStandardDatum
