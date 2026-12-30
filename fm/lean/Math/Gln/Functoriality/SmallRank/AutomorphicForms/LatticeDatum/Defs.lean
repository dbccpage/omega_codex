import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.GeometricSums
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.TwistingAutomorphism
open scoped NumberField Matrix Topology Classical TensorProduct ComplexConjugate ENNReal
open NumberField MeasureTheory Matrix
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI coE)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace MatrixAlgebraLatticeDatum
variable (E) in
theorem tensorMatrixEquiv_tmul₂ (N : ℕ) (R : Type) [CommRing R] [Algebra E R] (a : R) (b : StandardMatrixAlgebra E N) :
    TensorMatrixEquiv E N R (a ⊗ₜ b) = a • b.map (algebraMap E R) := by
  show (matrixEquivTensor (Fin N) E R).symm (a ⊗ₜ b) = _
  rw [matrixEquivTensor_apply_symm]
theorem tensorMatrixEquiv_star₂ {N : ℕ} (t : FiniteAdelicAlgebra E (StandardMatrixAlgebra E N)) : TensorMatrixEquiv E N (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star t) = star (TensorMatrixEquiv E N (AutomorphicRepresentationsGL.FiniteAdeles₄ E) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]
  | tmul a b =>
    rw [TensorProduct.star_tmul, tensorMatrixEquiv_tmul₂, tensorMatrixEquiv_tmul₂]
    ext c d
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      star_mul', algebraMap_star_comm]
theorem e0_val {N : ℕ} (x : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E N)) : (e0 E N x).val = TensorMatrixEquiv E N (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val := rfl
theorem e0_star {N : ℕ} (x : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E N)) : e0 E N (star x) = star (e0 E N x) :=
  Units.ext (tensorMatrixEquiv_star₂ x.val)
theorem e0_rat {N : ℕ} (b : (StandardMatrixAlgebra E N)ˣ) : (e0 E N (rat b)).val = b.val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  rw [e0_val]
  show TensorMatrixEquiv E N (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (1 ⊗ₜ b.val) = _
  rw [tensorMatrixEquiv_tmul₂, one_smul]
def rr0 (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : GA E (Fin (n + 1)) := rationalToAdelicGL₄ E _ (w0 E (n + 1))
end MatrixAlgebraLatticeDatum
open MatrixAlgebraLatticeDatum
variable (E n) in
def thH : GA E (Fin (n + 1)) ≃ₜ* GA E (Fin (n + 1)) := (AutomorphicRepresentationsGL.cjE (sg E)).trans (AutomorphicRepresentationsGL.adelicOuterInvolutionEquiv.trans (adH (rr0 E n)))
theorem adelicInvolution_apply (x : GA E (Fin (n + 1))) : thH E n x = rr0 E n * AutomorphicRepresentationsGL.adelicOuterInvolution (AutomorphicRepresentationsGL.cjG (sg E) x) * (rr0 E n)⁻¹ := rfl
theorem adelicInvolution_snd (x : GA E (Fin (n + 1))) : (thH E n x).2 = (star x.2)⁻¹ := by
  have hr : (rr0 E n).2 = w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (n + 1) := w0_map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
  have h2 : (thH E n x).2 = (rr0 E n).2 * SymplecticTransfer.starGL (GeneralLinearGroup.map (AutomorphicRepresentationsGL.afH (sg E)) x.2) * ((rr0 E n).2)⁻¹ := rfl
  rw [h2, hr]
  refine Units.ext ?_
  rw [w0_inv, Units.val_mul, Units.val_mul, starGL_val, ← map_inv]
  show ReversalMatrix₆ _ _ * (ReversalMatrix₆ _ _ * _ * ReversalMatrix₆ _ _) * ReversalMatrix₆ _ _ = _
  rw [antidiagonal_conj_conj]
  show ((x.2⁻¹).val.map (AutomorphicRepresentationsGL.afH (sg E)))ᵀ = _
  rw [finiteAdeleConj_eq_star]; rfl
theorem symm_adelicInvolution_snd (x : GA E (Fin (n + 1))) :
    (e0 E (n + 1)).symm (thH E n x).2 = (star ((e0 E (n + 1)).symm x.2))⁻¹ := by
  rw [ContinuousMulEquiv.symm_apply_eq, map_inv, e0_star, adelicInvolution_snd]
  simp
theorem galoisConj_complexComponent (x : GA E (Fin (n + 1))) (w : CP E) : (AutomorphicRepresentationsGL.cjG (sg E) x).1.2 w = cj (x.1.2 w) := by
  show GeneralLinearGroup.map (AutomorphicRepresentationsGL.tau (sg E) w) (x.1.2 (AutomorphicRepresentationsGL.cpE (sg E) w)) = _
  rw [complexConj_infinitePlace_eq, localConj_eq_starRingEnd]; rfl
theorem A0_S (i : (A0 E n).I) : (A0 E n).S i = 1 := by
  simp [Arc.S, A0]
theorem adelicInvolution_infinite (x : GA E (Fin (n + 1))) (i : (A0 E n).I) :
    eI (A0 E n) 1 (thH E n x).1 i = (star (eI (A0 E n) 1 x.1 i))⁻¹ := by
  let A := A0 E n
  let w := wI A i
  let c := sw A i (x.1.2 w)
  have h1 : (thH E n x).1.2 w = GeneralLinearGroup.map (coE w) (w0 E (n + 1)) *
      SymplecticTransfer.starGL ((AutomorphicRepresentationsGL.cjG (sg E) x).1.2 w) * (GeneralLinearGroup.map (coE w) (w0 E (n + 1)))⁻¹ := rfl
  have h2 : sw A i ((thH E n x).1.2 w) = (star c)⁻¹ := by
    have hw : ∀ y : GL (Fin (n + 1)) ℂ, w0 ℂ (n + 1) * (w0 ℂ (n + 1) * y) = y := fun y => by
      rw [← mul_assoc, w0_mul_self, one_mul]
    have hT : sw A i (star (x.1.2 w))⁻¹ = (star c)⁻¹ := by rw [map_inv, sw_map_star]
    rw [h1, w0_map, galoisConj_complexComponent, starGL_conjGL]
    simp only [map_mul, hT, sw_w0_eq_self, w0_inv, mul_assoc, hw]
    rw [w0_mul_self, mul_one]
  simp only [archCoordinates_apply, Pi.one_apply, one_mul, inv_one, mul_one]
  exact h2
theorem adelicInvolution_adelicInvolution₂ (x : GA E (Fin (n + 1))) : thH E n (thH E n x) = x := by
  refine Prod.ext ((eI (A0 E n) 1).injective (funext fun i => ?_)) ?_
  · rw [adelicInvolution_infinite, adelicInvolution_infinite, star_inv, star_star, inv_inv]
  · rw [adelicInvolution_snd, adelicInvolution_snd, star_inv, star_star, inv_inv]
theorem conjugatingElement_mem_lattice (c : ℝ) : rr0 E n ∈ Gam E (n + 1) c := Subgroup.mem_sup_left ⟨_, rfl⟩
theorem star_mem (c : ℝ) {x : GA E (Fin (n + 1))} (h : x ∈ Gam E (n + 1) c) :
    AutomorphicRepresentationsGL.adelicOuterInvolution x ∈ Gam E (n + 1) c := by
  obtain ⟨p, rfl⟩ := Soft.mem_Gam.1 h
  refine Soft.mem_Gam.2 ⟨(SymplecticTransfer.starGL p.1, -p.2), ?_⟩
  change AutomorphicRepresentationsGL.adelicOuterInvolutionEquiv _ = _
  rw [map_mul, map_zpow]
  change AutomorphicRepresentationsGL.adelicOuterInvolution _ * AutomorphicRepresentationsGL.adelicOuterInvolution _ ^ p.2 = _
  have h1 : (scA (1 : AutomorphicRepresentationsGL.IdeleGroup₃ E) : GA E (Fin (n + 1))) = 1 :=
    Prod.ext (Prod.ext (funext fun _ => map_one _) (funext fun _ => map_one _)) (map_one _)
  have h : (scA (aI c)⁻¹ : GA E (Fin (n + 1))) = (scA (aI c))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← AutomorphicRepresentationsGL.adelicScalar_mul, inv_mul_cancel, h1])
  rw [AutomorphicRepresentationsGL.adelicOuterInvolution_rational, AutomorphicRepresentationsGL.adelicOuterInvolution_adelicScalar, h, _root_.inv_zpow]
  exact congrArg (_ * ·) (_root_.zpow_neg _ _).symm
theorem adelicInvolution_mem_lattice (c : ℝ) (x : GA E (Fin (n + 1))) (h : x ∈ Gam E (n + 1) c) : thH E n x ∈ Gam E (n + 1) c := by
  rw [adelicInvolution_apply]
  exact mul_mem (mul_mem (conjugatingElement_mem_lattice c) (star_mem c (Soft.galoisConj_mem_rationalLattice _ c h))) (inv_mem (conjugatingElement_mem_lattice c))
theorem adelicInvolution_mem_lattice_iff (c : ℝ) (x : GA E (Fin (n + 1))) :
    thH E n x ∈ Gam E (n + 1) c ↔ x ∈ Gam E (n + 1) c :=
  ⟨fun h => by simpa [adelicInvolution_adelicInvolution₂ x] using adelicInvolution_mem_lattice c _ h, adelicInvolution_mem_lattice c x⟩
variable (E n) in
def rhoH : GA E (Fin (n + 1)) ≃ₜ* GA E (Fin (n + 1)) := (AutomorphicRepresentationsGL.cjE (sg E)).trans AutomorphicRepresentationsGL.adelicOuterInvolutionEquiv
theorem rho_rad : ∀ U ∈ AdelicUnipotentRadicals E (n + 1), ∃ U' ∈ AdelicUnipotentRadicals E (n + 1), ∀ u, u ∈ U ↔ rhoH E n u ∈ U' := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨c', hc', h⟩ := AutomorphicRepresentationsGL.adelicOuterInvolution_mem_unipotentRadical_iff (K := E) c hc
  exact ⟨_, ⟨c', hc', rfl⟩, fun u => (Soft.rad_iff _ u).trans (h _).1⟩
theorem rho_lat (c : ℝ) (x : GA E (Fin (n + 1))) : x ∈ Gam E (n + 1) c ↔ rhoH E n x ∈ Gam E (n + 1) c :=
  ⟨fun h => star_mem c (Soft.galoisConj_mem_rationalLattice _ c h), fun h => by
    have e := star_mem c h
    rw [show AutomorphicRepresentationsGL.adelicOuterInvolution (rhoH E n x) = AutomorphicRepresentationsGL.cjG (sg E) x from AutomorphicRepresentationsGL.adelicOuterInvolution_involutive _] at e
    exact (Soft.gam_iff _ c x).2 e⟩
theorem cuspidal_comp_adelicInvolution (c : ℝ) (f : GA E (Fin (n + 1)) → ℂ)
    (hf : ∀ γ ∈ Gam E (n + 1) c, ∀ g, f (γ * g) = f g) (h : SymplecticTransfer.Cuspidal (Gam E (n + 1) c) (AdelicUnipotentRadicals E (n + 1)) f) :
    SymplecticTransfer.Cuspidal (Gam E (n + 1) c) (AdelicUnipotentRadicals E (n + 1)) (f ∘ thH E n) := by
  have e : f ∘ thH E n = (fun y => f (y * (rr0 E n)⁻¹)) ∘ rhoH E n := funext fun x => by
    show f (rr0 E n * _ * (rr0 E n)⁻¹) = _
    rw [mul_assoc, hf _ (conjugatingElement_mem_lattice c)]
    rfl
  rw [e]
  refine AutomorphicRepresentationsGL.cuspidal_iso (rhoH E n) (rho_lat c) rho_rad ?_
  intro U hU ν D hq g
  simpa only [mul_assoc] using h U hU ν D hq (g * (rr0 E n)⁻¹)
variable (E n) in
def eH : GA E (Fin (n + 1)) ≃ₜ* (A0 E n).ArchimedeanGLProduct × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) where
  toFun x := (eI (A0 E n) 1 x.1, (e0 E (n + 1)).symm x.2)
  invFun y := ((eI (A0 E n) 1).symm y.1, e0 E (n + 1) y.2)
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by simp
  continuous_toFun := ((eI (A0 E n) 1).continuous.comp continuous_fst).prodMk ((e0 E (n + 1)).symm.continuous.comp continuous_snd)
  continuous_invFun := ((eI (A0 E n) 1).symm.continuous.comp continuous_fst).prodMk ((e0 E (n + 1)).continuous.comp continuous_snd)
theorem adelicEquiv_fst (x : GA E (Fin (n + 1))) : (eH E n x).1 = eI (A0 E n) 1 x.1 := rfl
theorem adelicEquiv_snd (x : GA E (Fin (n + 1))) : (eH E n x).2 = (e0 E (n + 1)).symm x.2 := rfl
theorem adelicEquiv_rational (b : (StandardMatrixAlgebra E (n + 1))ˣ) : eH E n (rationalToAdelicGL₄ E _ b) = (fun i => (A0 E n).gl i b, rat b) := by
  refine Prod.ext (funext fun i => Units.ext ?_) ?_
  · rw [adelicEquiv_fst, archCoordinates_rational]
    simp [A0, Arc.gl]
  · rw [adelicEquiv_snd, ContinuousMulEquiv.symm_apply_eq]
    exact Units.ext (e0_rat b).symm
variable (E n) in
set_option synthInstance.maxHeartbeats 400000 in
structure LatticeDatumChoices where
  hS : SimpleTraceFormula.Soft E (n + 1)
  secondHypothesis : SimpleTraceFormula.SmoothedCuspFormsBounded₂
  lgH : LG (A0 E n).ArchimedeanGLProduct
  lgF : LG (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))
  μG : Measure (A0 E n).ArchimedeanGLProduct
  μf : Measure (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))
  hG : IsTwoSidedHaarMeasure μG
  hf : IsTwoSidedHaarMeasure μf
  D : Set (GA E (Fin (n + 1)))
  hD : ∀ ν : Measure (GA E (Fin (n + 1))), IsFundamentalDomain (Gam E (n + 1) (Real.log 2)) D ν
namespace LatticeDatumChoices
variable (d : LatticeDatumChoices E n)
def μ : Measure (GA E (Fin (n + 1))) := (d.μG.prod d.μf).map (eH E n).symm
theorem haar : d.μ.IsHaarMeasure := by
  have := d.lgH; have := d.lgF; have := d.hS.lgA; have := d.hG; have := d.hf
  exact (eH E n).symm.isHaarMeasure_map _
theorem map_μ : d.μ.map (eH E n) = d.μG.prod d.μf := by
  have := d.lgH; have := d.lgF; have := d.hS.lgA
  have m1 : Measurable (eH E n) := (map_continuous (eH E n)).measurable
  have m2 : Measurable (eH E n).symm := (map_continuous (eH E n).symm).measurable
  rw [μ, Measure.map_map m1 m2,
    show (eH E n ∘ (eH E n).symm : (A0 E n).ArchimedeanGLProduct × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → _) = id from funext fun x => by simp, Measure.map_id]
instance uh : IsTwoSidedHaarMeasure d.μ := d.hS.uhA _ d.haar
include d in
theorem cnt : Countable (Gam E (n + 1) (Real.log 2)) := d.hS.cnt _
theorem aut : Aut (Gam E (n + 1) (Real.log 2)) (AdelicUnipotentRadicals E (n + 1)) d.μ (thH E n) := by
  have := d.haar
  refine ⟨meas_lat (Nat.succ_pos _) _ UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos _ _ fun x => (adelicInvolution_mem_lattice_iff _ x).symm, adelicInvolution_mem_lattice_iff _,
    fun f _ hf => ⟨fun h => ?_, cuspidal_comp_adelicInvolution _ f hf⟩⟩
  have h2 := cuspidal_comp_adelicInvolution _ (f ∘ thH E n) (fun γ hγ g => by
    simp only [Function.comp, map_mul]
    exact hf _ ((adelicInvolution_mem_lattice_iff _ γ).2 hγ) _) h
  convert h2 using 1
  funext x
  simp [fun x => adelicInvolution_adelicInvolution₂ x]
abbrev g : Glob (A0 E n).ArchimedeanGLProduct (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) :=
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
    θ := thH E n
    aut := d.aut
    θθ := fun x => adelicInvolution_adelicInvolution₂ x
    compactApproximateIdentity₂ := compactApproximateIdentity_of_smoother _ (d.hD _) (d.hS.disc (Nat.succ_pos _) _ UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos)
      ((d.hS.fd (Nat.succ_pos _) _ UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos d.μ d.haar).2 _ (d.hD _))
      (CuspidalSpectrum.smoother d.hS (d.secondHypothesis E _ _ d.μ d.D (d.hD _) (Nat.succ_pos _) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos)) }
end LatticeDatumChoices
end UnitaryTraceFormula
