import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.PlacesPointsBijection
noncomputable section
open Classical Polynomial
open scoped nonZeroDivisors
namespace PadicSections.G.LegendreFunctionField
open PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine
open PadicSections.B

variable {K L L' : Type} [Field K] [Field L] [Algebra K L] [Field L'] [Algebra K L']

theorem alg_mem [IsAlgClosed K] {z : L'} (h : IsAlgebraic K z) : z ∈ Set.range (algebraMap K L') := by
  have hi := h.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
  exact minpoly.natDegree_eq_one_iff.mp (natDegree_eq_of_degree_eq_some hd)

theorem transcendental_coord_of_nonconstant [IsAlgClosed K] {a : K} (ha : IsLegendreParameter a) {v : PtL a L'} (hv : PadicSections.G.LocalCurveModels.IsNonconstantPoint a v) {x' y' : L'}
    (hc : HasAffineCoordinates₂ v x' y') : Transcendental K x' := by
  intro halg
  obtain ⟨c, rfl⟩ := alg_mem halg
  obtain ⟨g, e⟩ := hc
  have q := ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).mp g).1
  have hy : IsAlgebraic K y' := ⟨X ^ 2 - C (c * (c - 1) * (c - a)), X_pow_sub_C_ne_zero (by norm_num) _, by
    rw [map_sub, map_pow, aeval_X, aeval_C, q]; simp only [map_mul, map_sub, map_one]; ring⟩
  obtain ⟨d, rfl⟩ := alg_mem hy
  have eq0 : d ^ 2 = c * (c - 1) * (c - a) := (algebraMap K L').injective (by
    simp only [map_pow, map_mul, map_sub, map_one]; exact q)
  have h0 := PadicSections.G.LegendreReduction.legendre_nonsingular_of_equation₄ ha eq0
  obtain ⟨h', e'⟩ := exists_ct_some (L := L') ha h0
  apply hv
  refine ⟨Point.some c d h0, ?_⟩
  rw [e', e]

theorem F_deg (a : K) : (X * (X - 1) * (X - C a) : K[X]).natDegree = 3 := by
  have h1 : (X - 1 : K[X]) = X - C 1 := by rw [map_one]
  rw [h1, natDegree_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1)) (X_sub_C_ne_zero a),
    natDegree_mul X_ne_zero (X_sub_C_ne_zero 1), natDegree_X, natDegree_X_sub_C, natDegree_X_sub_C]

theorem not_sq {a : K} {x y : L} (hx : Transcendental K x) (hy : y ∈ IntermediateField.adjoin K {x})
    (q : y ^ 2 = x * (x - 1) * (x - algebraMap K L a)) : False := by
  obtain ⟨p, r, hr0, -, hpr⟩ := PadicSections.G.LegendreSpecialization.red_frac hx y hy
  have e : p ^ 2 = X * (X - 1) * (X - C a) * r ^ 2 := PadicSections.G.LegendreSpecialization.tr_inj hx (by
    simp only [map_pow, map_mul, map_sub, aeval_X, map_one, aeval_C]
    rw [← hpr, mul_pow, q])
  have hF0 : (X * (X - 1) * (X - C a) : K[X]) ≠ 0 := by
    intro h; have := F_deg a; rw [h, natDegree_zero] at this; norm_num at this
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, mul_eq_zero] at e
    rcases e with e | e
    · exact hF0 e
    · exact hr0 (pow_eq_zero_iff two_ne_zero |>.mp e)
  have d := congrArg natDegree e
  rw [natDegree_pow, natDegree_mul hF0 (pow_ne_zero 2 hr0), natDegree_pow, F_deg] at d
  omega

theorem ext_hom [IsAlgClosed K] {a : K} {x y : L} (hx : Transcendental K x)
    (hadj : IntermediateField.adjoin K {x, y} = ⊤) (q : y ^ 2 = x * (x - 1) * (x - algebraMap K L a))
    {x' y' : L'} (hx' : Transcendental K x') (q' : y' ^ 2 = x' * (x' - 1) * (x' - algebraMap K L' a)) :
    ∃ e : L →ₐ[K] L', e x = x' ∧ e y = y' := by
  have hinj : K[X]⁰ ≤ L'⁰.comap (aeval x' : K[X] →ₐ[K] L') :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (fun f g h => PadicSections.G.LegendreSpecialization.tr_inj hx' h)
  let φ0 : IntermediateField.adjoin K {x} →ₐ[K] L' :=
    (RatFunc.liftAlgHom (aeval x') hinj).comp (RatFunc.algEquivOfTranscendental x hx).symm.toAlgHom
  have hφ0 : φ0 (IntermediateField.AdjoinSimple.gen K x) = x' := by
    simp only [φ0, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      RatFunc.algEquivOfTranscendental_symm_gen]
    rw [RatFunc.liftAlgHom_apply]; simp
  let _ : Algebra (IntermediateField.adjoin K {x}) L' := φ0.toRingHom.toAlgebra
  have : IsScalarTower K (IntermediateField.adjoin K {x}) L' := IsScalarTower.of_algebraMap_eq (fun c => (φ0.commutes c).symm)
  have hφ : ∀ g : (IntermediateField.adjoin K {x}), algebraMap (IntermediateField.adjoin K {x}) L' g = φ0 g := fun g => rfl
  let gx : (IntermediateField.adjoin K {x}) := IntermediateField.AdjoinSimple.gen K x
  let fx : (IntermediateField.adjoin K {x}) := gx * (gx - 1) * (gx - algebraMap K (IntermediateField.adjoin K {x}) a)
  have hfx : algebraMap (IntermediateField.adjoin K {x}) L fx = x * (x - 1) * (x - algebraMap K L a) := by
    simp only [fx, map_mul, map_sub, map_one, IsScalarTower.algebraMap_apply K (IntermediateField.adjoin K {x}) L]; rfl
  have hfx' : algebraMap (IntermediateField.adjoin K {x}) L' fx = x' * (x' - 1) * (x' - algebraMap K L' a) := by
    rw [hφ]; simp only [fx, map_mul, map_sub, map_one, AlgHom.commutes, gx, hφ0]
  let P : (IntermediateField.adjoin K {x})[X] := X ^ 2 - C fx
  have hPm : P.Monic := monic_X_pow_sub_C _ two_ne_zero
  have hPy : aeval y P = 0 := by
    simp only [P, map_sub, map_pow, aeval_X, aeval_C, hfx, q, sub_self]
  have hint : IsIntegral (IntermediateField.adjoin K {x}) y := ⟨P, hPm, by rw [← aeval_def]; exact hPy⟩
  have hmin : minpoly (IntermediateField.adjoin K {x}) y = P := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hPm (minpoly.dvd (IntermediateField.adjoin K {x}) y hPy) ?_).symm
    rw [natDegree_X_pow_sub_C]
    by_contra hlt
    push Not at hlt
    have hpos := minpoly.natDegree_pos hint
    have h1 : (minpoly (IntermediateField.adjoin K {x}) y).natDegree = 1 := by omega
    obtain ⟨w, hw⟩ := minpoly.natDegree_eq_one_iff.mp h1
    exact not_sq hx (by rw [← hw]; exact w.2) q
  have hroot : y' ∈ (minpoly (IntermediateField.adjoin K {x}) y).aroots L' := by
    rw [hmin, mem_aroots]
    refine ⟨hPm.ne_zero, ?_⟩
    simp only [P, map_sub, map_pow, aeval_X, aeval_C, hfx', q', sub_self]
  let ψ := (IntermediateField.algHomAdjoinIntegralEquiv (IntermediateField.adjoin K {x}) hint).symm ⟨y', hroot⟩
  have hψ : ψ (IntermediateField.AdjoinSimple.gen (IntermediateField.adjoin K {x}) y) = y' :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen (IntermediateField.adjoin K {x}) hint _
  have htop : IntermediateField.adjoin (IntermediateField.adjoin K {x}) {y} = ⊤ := by
    have hh := IntermediateField.adjoin_adjoin_left (F := K) (S := {x}) ({y} : Set L)
    rw [Set.singleton_union, hadj] at hh
    ext z
    simp only [IntermediateField.mem_top, iff_true]
    have : z ∈ (IntermediateField.adjoin (IntermediateField.adjoin K {x}) {y}).restrictScalars K := by rw [hh]; trivial
    exact this
  let e0 : L →ₐ[(IntermediateField.adjoin K {x})] L' := ψ.comp ((IntermediateField.equivOfEq htop).symm.toAlgHom.comp
    IntermediateField.topEquiv.symm.toAlgHom)
  refine ⟨e0.restrictScalars K, ?_, ?_⟩
  · show e0 x = x'
    calc e0 x = e0 (algebraMap (IntermediateField.adjoin K {x}) L gx) := rfl
      _ = algebraMap (IntermediateField.adjoin K {x}) L' gx := e0.commutes gx
      _ = x' := hφ0
  · show e0 y = y'
    rw [← hψ]
    rfl

theorem exists_algHom_map_generic_eq [IsAlgClosed K] {a : K} (ha : IsLegendreParameter a) {u : PtL a L} (hG : PadicSections.G.LocalCurveModels.H.IsGenericLegendrePoint a u) (v : PtL a L')
    (hv : PadicSections.G.LocalCurveModels.IsNonconstantPoint a v) : ∃ e : L →ₐ[K] L', PadicSections.G.LocalCurveModels.H.mp a e u = v := by
  have hG' := hG
  obtain ⟨hF, x, y, ⟨h, hu⟩, hadj⟩ := hG'
  have hv0 : v ≠ 0 := by
    rintro rfl; apply hv; exact ⟨0, by unfold PadicSections.G.LocalCurveModels.ct; exact PadicSections.G.LegendreSpecialization.im_of_zero _⟩
  obtain ⟨x', y', h', hv'⟩ := PadicSections.G.LegendreReduction.ex_some v hv0
  have hx := transcendental_coord_of_generic hG ⟨h, hu⟩
  have hx' := transcendental_coord_of_nonconstant ha hv ⟨h', hv'⟩
  have q := ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).mp h).1
  have q' := ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).mp h').1
  obtain ⟨e, ex, ey⟩ := ext_hom hx hadj q hx' q'
  refine ⟨e, ?_⟩
  obtain ⟨h'', e''⟩ := PadicSections.G.LegendreSpecialization.mp_some e ha h
  rw [hu, e'', hv']
  exact PadicSections.G.LegendreNegation.some_eq _ _ ex ey

end PadicSections.G.LegendreFunctionField
