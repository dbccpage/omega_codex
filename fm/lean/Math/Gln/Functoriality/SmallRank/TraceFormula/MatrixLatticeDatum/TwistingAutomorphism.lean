import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.ArchimedeanCoordinates
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Main
section
open scoped NumberField Matrix Topology Classical TensorProduct ComplexConjugate ENNReal
open NumberField MeasureTheory Matrix
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI coE)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.MatrixLatticeDatum
section sw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
theorem conjGL_star (y : GL (Fin N) ℂ) : cj (star y) = star (cj y) := Units.ext (Matrix.ext fun a b => rfl)
theorem sw_map_star (i : A.I) (y : GL (Fin N) ℂ) : sw A i (star y) = star (sw A i y) := by
  unfold sw; split_ifs
  · rfl
  · exact conjGL_star y
theorem sw_w0_eq_self (i : A.I) : sw A i (w0 ℂ N) = w0 ℂ N := by
  unfold sw; split_ifs
  · rfl
  · exact w0_map _
theorem starGL_conjGL (y : GL (Fin N) ℂ) : SymplecticTransfer.starGL (cj y) = w0 ℂ N * (star y)⁻¹ * w0 ℂ N := Units.ext (by
  rw [starGL_val, ← map_inv]; rfl)
def s0 (i : A.I) : GL (Fin N) ℂ := ⟨A.S i, A.S i, by
  simp only [Arc.S, Matrix.diagonal_mul_diagonal, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp, by
  simp only [Arc.S, Matrix.diagonal_mul_diagonal, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp⟩
theorem s0_inv (i : A.I) : (s0 A i)⁻¹ = s0 A i := rfl
theorem s0_star (i : A.I) : star (s0 A i) = s0 A i := Units.ext (by
  show (A.S i)ᴴ = A.S i
  simp [Arc.S, Matrix.diagonal_conjTranspose])
end sw
section st
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅} (q : MatFr A Z)
theorem gi_star (i : A.I) : star (q.gi i) = (q.gi i)⁻¹ :=
  eq_inv_of_mul_eq_one_left (Units.ext (q.gi_unit i))
theorem twistingAut_infinite (x : GA E (Fin (2 * n + 1))) (i : A.I) :
    eI A q.gi (thH q x).1 i = s0 A i * (star (eI A q.gi x.1 i))⁻¹ * (s0 A i)⁻¹ := by
  set w := wI A i
  set c := sw A i (x.1.2 w) with hc
  have h1 : (thH q x).1.2 w = GeneralLinearGroup.map (coE w) (gam q * w0 E (2 * n + 1)) *
      SymplecticTransfer.starGL ((AutomorphicRepresentationsGL.cjG (sg E) x).1.2 w) * (GeneralLinearGroup.map (coE w) (gam q * w0 E (2 * n + 1)))⁻¹ := rfl
  have h2 : sw A i ((thH q x).1.2 w) = GeneralLinearGroup.map (A.φ i) (gam q) * (star c)⁻¹ *
      (GeneralLinearGroup.map (A.φ i) (gam q))⁻¹ := by
    have hw : ∀ y : GL (Fin (2 * n + 1)) ℂ, w0 ℂ (2 * n + 1) * (w0 ℂ (2 * n + 1) * y) = y := fun y => by
      rw [← mul_assoc, w0_mul_self, one_mul]
    have hT : sw A i (star (x.1.2 w))⁻¹ = (star c)⁻¹ := by rw [map_inv, sw_map_star]
    rw [h1, map_mul, map_mul, map_inv, archSwap_map_embedding, adelicConj_infinite, starGL_conjGL]
    simp only [map_mul, hT, sw_w0_eq_self, w0_map, _root_.mul_inv_rev, w0_inv, mul_assoc, hw]
  have h3 : (star (eI A q.gi x.1 i))⁻¹ = q.gi i * (star c)⁻¹ * (q.gi i)⁻¹ := by
    rw [archCoordinates_apply, star_mul, star_mul, star_inv, gi_star]
    group
    rfl
  rw [archCoordinates_apply, h2, h3, s0_inv]
  refine Units.ext ?_
  have := ad_gam q i ((star c)⁻¹).val
  simp only [Matrix.mul_assoc] at this
  simp only [Units.val_mul, Matrix.mul_assoc]
  exact this
theorem twistingAut_involutive (hS : SimpleTraceFormula.Soft E (2 * n + 1)) (x : GA E (Fin (2 * n + 1))) : thH q (thH q x) = x := by
  refine Prod.ext ((eI A q.gi).injective (funext fun i => ?_)) (q.e.symm.injective ?_)
  · have hs : ∀ y : GL (Fin (2 * n + 1)) ℂ, s0 A i * (s0 A i * y) = y := fun y => by
      rw [← mul_assoc, show s0 A i * s0 A i = 1 from Units.ext (s0 A i).val_inv, one_mul]
    rw [twistingAut_infinite, twistingAut_infinite, star_mul, star_mul, s0_inv, s0_star, star_inv, star_star]
    simp only [_root_.mul_inv_rev, inv_inv, s0_inv, mul_assoc, hs]
    rw [show s0 A i * s0 A i = 1 from Units.ext (s0 A i).val_inv, mul_one]
  · rw [twistingAut_finite q hS, twistingAut_finite q hS, star_inv, star_star, inv_inv]
theorem twistingElement_mem_lattice (c : ℝ) : rr q ∈ Gam E (2 * n + 1) c := Subgroup.mem_sup_left ⟨_, rfl⟩
theorem star_mem (c : ℝ) {x : GA E (Fin (2 * n + 1))} (h : x ∈ Gam E (2 * n + 1) c) :
    AutomorphicRepresentationsGL.adelicOuterInvolution x ∈ Gam E (2 * n + 1) c := by
  obtain ⟨p, rfl⟩ := Soft.mem_Gam.1 h
  refine Soft.mem_Gam.2 ⟨(SymplecticTransfer.starGL p.1, -p.2), ?_⟩
  change AutomorphicRepresentationsGL.adelicOuterInvolutionEquiv _ = _
  rw [map_mul, map_zpow]
  change AutomorphicRepresentationsGL.adelicOuterInvolution _ * AutomorphicRepresentationsGL.adelicOuterInvolution _ ^ p.2 = _
  have h1 : (scA (1 : AutomorphicRepresentationsGL.IdeleGroup₃ E) : GA E (Fin (2 * n + 1))) = 1 :=
    Prod.ext (Prod.ext (funext fun _ => map_one _) (funext fun _ => map_one _)) (map_one _)
  have h : (scA (aI c)⁻¹ : GA E (Fin (2 * n + 1))) = (scA (aI c))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← AutomorphicRepresentationsGL.adelicScalar_mul, inv_mul_cancel, h1])
  rw [AutomorphicRepresentationsGL.adelicOuterInvolution_rational, AutomorphicRepresentationsGL.adelicOuterInvolution_adelicScalar, h, _root_.inv_zpow]
  exact congrArg (_ * ·) (_root_.zpow_neg _ _).symm
theorem twistingAut_mem_lattice (c : ℝ) (x : GA E (Fin (2 * n + 1))) (h : x ∈ Gam E (2 * n + 1) c) : thH q x ∈ Gam E (2 * n + 1) c := by
  rw [twistingAut_apply]
  exact mul_mem (mul_mem (twistingElement_mem_lattice q c) (star_mem c (Soft.galoisConj_mem_rationalLattice _ c h))) (inv_mem (twistingElement_mem_lattice q c))
theorem twistingAut_mem_lattice_iff (hS : SimpleTraceFormula.Soft E (2 * n + 1)) (c : ℝ) (x : GA E (Fin (2 * n + 1))) :
    thH q x ∈ Gam E (2 * n + 1) c ↔ x ∈ Gam E (2 * n + 1) c :=
  ⟨fun h => by simpa [twistingAut_involutive q hS x] using twistingAut_mem_lattice q c _ h, twistingAut_mem_lattice q c x⟩
def rhoH : GA E (Fin (2 * n + 1)) ≃ₜ* GA E (Fin (2 * n + 1)) := (AutomorphicRepresentationsGL.cjE (sg E)).trans AutomorphicRepresentationsGL.adelicOuterInvolutionEquiv
theorem rho_rad : ∀ U ∈ AdelicUnipotentRadicals E (2 * n + 1), ∃ U' ∈ AdelicUnipotentRadicals E (2 * n + 1), ∀ u, u ∈ U ↔ rhoH u ∈ U' := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨c', hc', h⟩ := AutomorphicRepresentationsGL.adelicOuterInvolution_mem_unipotentRadical_iff (K := E) c hc
  exact ⟨_, ⟨c', hc', rfl⟩, fun u => (Soft.rad_iff _ u).trans (h _).1⟩
theorem rho_lat (c : ℝ) (x : GA E (Fin (2 * n + 1))) : x ∈ Gam E (2 * n + 1) c ↔ rhoH x ∈ Gam E (2 * n + 1) c :=
  ⟨fun h => star_mem c (Soft.galoisConj_mem_rationalLattice _ c h), fun h => by
    have e := star_mem c h
    rw [show AutomorphicRepresentationsGL.adelicOuterInvolution (rhoH x) = AutomorphicRepresentationsGL.cjG (sg E) x from AutomorphicRepresentationsGL.adelicOuterInvolution_involutive _] at e
    exact (Soft.gam_iff _ c x).2 e⟩
theorem cuspidal_comp_twistingAut (hS : SimpleTraceFormula.Soft E (2 * n + 1)) (c : ℝ) (f : GA E (Fin (2 * n + 1)) → ℂ)
    (hf : ∀ γ ∈ Gam E (2 * n + 1) c, ∀ g, f (γ * g) = f g) (h : SymplecticTransfer.Cuspidal (Gam E (2 * n + 1) c) (AdelicUnipotentRadicals E (2 * n + 1)) f) :
    SymplecticTransfer.Cuspidal (Gam E (2 * n + 1) c) (AdelicUnipotentRadicals E (2 * n + 1)) (f ∘ thH q) := by
  have e : f ∘ thH q = (fun y => f (y * (rr q)⁻¹)) ∘ rhoH := funext fun x => by
    show f (rr q * _ * (rr q)⁻¹) = _
    rw [mul_assoc, hf _ (twistingElement_mem_lattice q c)]
    rfl
  rw [e]
  refine AutomorphicRepresentationsGL.cuspidal_iso rhoH (rho_lat c) rho_rad ?_
  intro U hU ν D hq g
  simpa only [mul_assoc] using h U hU ν D hq (g * (rr q)⁻¹)
end st
end UnitaryBaseChange.MatrixLatticeDatum
end
end
section
open scoped NumberField Matrix Topology Classical TensorProduct ComplexConjugate ENNReal
open NumberField MeasureTheory Matrix
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI coE)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.MatrixLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅} (q : MatFr A Z)
def eH : GA E (Fin (2 * n + 1)) ≃ₜ* A.ArchimedeanGLProduct × FiniteAdelicUnits₃ E 𝔅 where
  toFun x := (eI A q.gi x.1, q.e.symm x.2)
  invFun y := ((eI A q.gi).symm y.1, q.e y.2)
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by simp
  continuous_toFun := ((eI A q.gi).continuous.comp continuous_fst).prodMk (q.e.symm.continuous.comp continuous_snd)
  continuous_invFun := ((eI A q.gi).symm.continuous.comp continuous_fst).prodMk (q.e.continuous.comp continuous_snd)
theorem adelicCoordinates_fst (x : GA E (Fin (2 * n + 1))) : (eH q x).1 = eI A q.gi x.1 := rfl
theorem adelicCoordinates_snd (x : GA E (Fin (2 * n + 1))) : (eH q x).2 = q.e.symm x.2 := rfl
theorem productIso_rationalPoint (b : 𝔅ˣ) : eH q (rationalToAdelicGL₄ E _ (Units.map q.α.toRingEquiv.toRingHom.toMonoidHom b)) =
    (fun i => A.gl i b, rat b) := by
  refine Prod.ext (funext fun i => Units.ext ?_) ?_
  · rw [adelicCoordinates_fst, archCoordinates_rational]
    exact (q.arc i b.val).symm
  · rw [adelicCoordinates_snd, ContinuousMulEquiv.symm_apply_eq]
    exact Units.ext (q.rat_e b).symm
theorem productIso_scalar_two_zpow (k : ℤ) : eH q ((scA (aI (Real.log 2)) : GA E (Fin (2 * n + 1))) ^ k) =
    (fun _ => GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ k, 1) := by
  refine Prod.ext (funext fun i => archCoordinates_scalar_two_zpow A q.gi k i) ?_
  rw [adelicCoordinates_snd, ContinuousMulEquiv.symm_apply_eq, map_one]
  have h : ((scA (aI (Real.log 2)) : GA E (Fin (2 * n + 1)))).2 = 1 :=
    map_one (GeneralLinearGroup.scalar (Fin (2 * n + 1)))
  show ((scA (aI (Real.log 2)) : GA E (Fin (2 * n + 1)))).2 ^ k = 1
  rw [h, _root_.one_zpow]
theorem mem_G (hN : 0 < 2 * n + 1) (x : GA E (Fin (2 * n + 1))) : x ∈ Gam E (2 * n + 1) (Real.log 2) ↔ ∃ (b : 𝔅ˣ) (k : ℤ), eH q x =
    (fun i => A.gl i b * GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ k, rat b) := by
  have key : ∀ (b : 𝔅ˣ) (k : ℤ), eH q (rationalToAdelicGL₄ E _ (Units.map q.α.toRingEquiv.toRingHom.toMonoidHom b) *
      scA (aI (Real.log 2)) ^ k) =
      (fun i => A.gl i b * GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ k, rat b) := fun b k => by
    rw [map_mul, productIso_rationalPoint, productIso_scalar_two_zpow]
    exact Prod.ext rfl (mul_one _)
  constructor
  · intro h
    obtain ⟨p, rfl⟩ := Soft.mem_Gam.1 h
    refine ⟨Units.map q.α.symm.toRingEquiv.toRingHom.toMonoidHom p.1, p.2, ?_⟩
    rw [← key]
    congr 3
    exact Units.ext (by simp)
  · rintro ⟨b, k, h⟩
    rw [← key] at h
    rw [(eH q).injective h]
    exact Soft.mem_Gam.2 ⟨(_, k), rfl⟩
end UnitaryBaseChange.MatrixLatticeDatum
end
end
section
open scoped NumberField Matrix Topology Classical TensorProduct ComplexConjugate ENNReal
open NumberField MeasureTheory Matrix
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI coE)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.MatrixLatticeDatum
theorem unimodularHaar_map {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G']
    [MeasurableSpace G'] [LG G'] (e : G ≃ₜ* G') (μ : Measure G) [IsTwoSidedHaarMeasure μ] : IsTwoSidedHaarMeasure (μ.map e) := by
  have me : Measurable e := e.continuous.measurable
  have h1 : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  have h2 : (μ.map e).IsMulRightInvariant := ⟨fun g => by
    rw [Measure.map_map (measurable_mul_const g) me,
      show (· * g) ∘ (e : G → G') = e ∘ (· * e.symm g) from funext fun x => by simp,
      ← Measure.map_map me (measurable_mul_const _), map_mul_right_eq_self]⟩
  have h3 : (μ.map e).IsInvInvariant := ⟨by
    rw [Measure.inv_def, Measure.map_map measurable_inv me,
      show (·⁻¹) ∘ (e : G → G') = e ∘ (·⁻¹) from funext fun x => by simp,
      ← Measure.map_map me measurable_inv, ← Measure.inv_def, Measure.inv_eq_self]⟩
  exact { toIsHaarMeasure := h1, toIsMulRightInvariant := h2, toIsInvInvariant := h3 }
instance cntG {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ} : Countable (Gam K n c) := Soft.countable_rationalLattice c
instance lgG {K : Type} [Field K] [NumberField K] {n : ℕ} : LG (GA K (Fin n)) := Soft.locallyCompactGroup_adelicGL
theorem meas_lat {K : Type} [Field K] [NumberField K] {n : ℕ} (hn : 0 < n) (c : ℝ) (hc : 0 < c)
    (μ : Measure (GA K (Fin n))) [μ.IsHaarMeasure] (θ : GA K (Fin n) ≃ₜ* GA K (Fin n))
    (hΓ : ∀ x, x ∈ Gam K n c ↔ θ x ∈ Gam K n c) : μ.map θ = μ := by
  have := Soft.locallyCompactGroup_adelicGL (K := K) (n := n)
  haveI := Soft.countable_rationalLattice (K := K) (n := n) c
  obtain ⟨D, hD, fin⟩ := Soft.fd_fin hn c hc μ
  have me : MeasurableEmbedding (θ : GA K (Fin n) → GA K (Fin n)) := θ.toHomeomorph.measurableEmbedding
  have me' : Measurable (θ.symm : GA K (Fin n) → GA K (Fin n)) := θ.symm.continuous.measurable
  have hθD : IsFundamentalDomain (Gam K n c) (θ '' D) μ := by
    have := AutomorphicRepresentationsGL.fd_iso θ hΓ (hD (μ.map θ.symm))
    rwa [Measure.map_map me.measurable me',
      show (θ ∘ θ.symm : GA K (Fin n) → GA K (Fin n)) = id from funext θ.apply_symm_apply, Measure.map_id] at this
  have e1 : μ (θ '' D) = μ D := hθD.measure_eq (hD μ)
  have : (μ.map θ).IsHaarMeasure := θ.isHaarMeasure_map μ
  have e2 : (μ.map θ) (θ '' D) = μ D := by
    rw [me.map_apply]
    exact congrArg μ (θ.injective.preimage_image D)
  have hs := Measure.isMulLeftInvariant_eq_smul (μ.map θ) μ
  rw [hs, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, e1] at e2
  have p0 := Soft.fd_pos μ (hD μ)
  have s1 : ((Measure.haarScalarFactor (μ.map θ) μ : NNReal) : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj p0 fin.ne).1 (by rw [e2, one_mul])
  rw [hs, show Measure.haarScalarFactor (μ.map θ) μ = 1 from by exact_mod_cast s1, one_smul]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅)
set_option synthInstance.maxHeartbeats 400000 in
structure LatticeDatumChoices₂ where
  q : MatFr A Z
  hS : SimpleTraceFormula.Soft E (2 * n + 1)
  secondHypothesis : SimpleTraceFormula.SmoothedCuspFormsBounded₂
  lgH : LG A.ArchimedeanGLProduct
  lgF : LG (FiniteAdelicUnits₃ E 𝔅)
  μG : Measure A.ArchimedeanGLProduct
  μf : Measure (FiniteAdelicUnits₃ E 𝔅)
  hG : IsTwoSidedHaarMeasure μG
  hf : IsTwoSidedHaarMeasure μf
  D : Set (GA E (Fin (2 * n + 1)))
  hD : ∀ ν : Measure (GA E (Fin (2 * n + 1))), IsFundamentalDomain (Gam E (2 * n + 1) (Real.log 2)) D ν
namespace LatticeDatumChoices₂
variable {A Z} (d : LatticeDatumChoices₂ A Z)
def μ : Measure (GA E (Fin (2 * n + 1))) := (d.μG.prod d.μf).map (eH d.q).symm
theorem two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
theorem haar : d.μ.IsHaarMeasure := by
  have := d.lgH; have := d.lgF; have := d.hS.lgA; have := d.hG; have := d.hf
  exact (eH d.q).symm.isHaarMeasure_map _
theorem map_μ : d.μ.map (eH d.q) = d.μG.prod d.μf := by
  have := d.lgH; have := d.lgF; have := d.hS.lgA
  have m1 : Measurable (eH d.q) := (map_continuous (eH d.q)).measurable
  have m2 : Measurable (eH d.q).symm := (map_continuous (eH d.q).symm).measurable
  rw [μ, Measure.map_map m1 m2,
    show (eH d.q ∘ (eH d.q).symm : A.ArchimedeanGLProduct × FiniteAdelicUnits₃ E 𝔅 → _) = id from funext fun x => by simp, Measure.map_id]
instance uh : IsTwoSidedHaarMeasure d.μ := d.hS.uhA _ d.haar
include d in
theorem cnt : Countable (Gam E (2 * n + 1) (Real.log 2)) := d.hS.cnt _
theorem aut : Aut (Gam E (2 * n + 1) (Real.log 2)) (AdelicUnipotentRadicals E (2 * n + 1)) d.μ (thH d.q) := by
  have := d.haar
  refine ⟨meas_lat (Nat.succ_pos _) _ two_pos _ _ fun x => (twistingAut_mem_lattice_iff d.q d.hS _ x).symm, twistingAut_mem_lattice_iff d.q d.hS _,
    fun f _ hf => ⟨fun h => ?_, cuspidal_comp_twistingAut d.q d.hS _ f hf⟩⟩
  have h2 := cuspidal_comp_twistingAut d.q d.hS _ (f ∘ thH d.q) (fun γ hγ g => by
    simp only [Function.comp, map_mul]
    exact hf _ ((twistingAut_mem_lattice_iff d.q d.hS _ γ).2 hγ) _) h
  convert h2 using 1
  funext x
  simp [twistingAut_involutive d.q d.hS]
abbrev g : Glob A.ArchimedeanGLProduct (FiniteAdelicUnits₃ E 𝔅) :=
  haveI := d.hS.lgA
  haveI := d.cnt
  haveI := d.uh
  { H := GA E (Fin (2 * n + 1))
    lg := d.hS.lgA
    Γ := Gam E (2 * n + 1) (Real.log 2)
    cnt := d.cnt
    μ := d.μ
    uh := d.uh
    D := d.D
    𝒩 := AdelicUnipotentRadicals E (2 * n + 1)
    hD := d.hD _
    vol := (d.hS.fd (Nat.succ_pos _) _ two_pos d.μ d.haar).2 _ (d.hD _)
    disc := d.hS.disc (Nat.succ_pos _) _ two_pos
    closed := d.hS.closed
    e := eH d.q
    μG := d.μG
    μf := d.μf
    hG := d.hG
    hf := d.hf
    prod := d.map_μ
    θ := thH d.q
    aut := d.aut
    θθ := twistingAut_involutive d.q d.hS
    compactApproximateIdentity₂ := compactApproximateIdentity_of_smoother _ (d.hD _) (d.hS.disc (Nat.succ_pos _) _ two_pos)
      ((d.hS.fd (Nat.succ_pos _) _ two_pos d.μ d.haar).2 _ (d.hD _))
      (CuspidalSpectrum.smoother d.hS (d.secondHypothesis E _ _ d.μ d.D (d.hD _) (Nat.succ_pos _) two_pos)) }
end LatticeDatumChoices₂
end UnitaryBaseChange.MatrixLatticeDatum
end
end
