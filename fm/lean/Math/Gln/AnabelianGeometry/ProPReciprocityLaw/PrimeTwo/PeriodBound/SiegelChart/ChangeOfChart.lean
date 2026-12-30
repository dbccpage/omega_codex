import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Disc
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SiegelChart.PrimitiveElement

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Chart

open MvPolynomial ProP.Family

variable {g : ℕ}

def baseChange {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (C : Family.Chart g R) :
    Family.Chart g R' where
  e := φ ∘ C.e
  o j := φ ∘ C.o j
  t j := map φ (C.t j)
  e_neg a := by simp [C.e_neg]
  o_neg j a := by simp [C.o_neg]
  a := map φ C.a
  d := map φ C.d
  A := C.A.map (map φ)
  P i := (C.P i).map (map φ)
  monic := C.monic.map _
  separable := by
    obtain ⟨u, w, h⟩ := C.separable
    exact ⟨u.map (map φ), w.map (map φ), by simpa using congrArg (Polynomial.map (map φ)) h⟩
  spec k _ f θ hθ he hd := by
    have comp (y : Fin (siegelDim g) → k) : (eval₂Hom f y).comp (map φ) = eval₂Hom (f.comp φ) y :=
      RingHom.ext (eval₂Hom_map_hom _ _ _)
    simp only [eval₂_map, eval₂Hom_map_hom, Polynomial.eval₂_map, comp] at hd ⊢
    obtain ⟨h, rest⟩ := C.spec k (f.comp φ) θ hθ he hd
    exact ⟨⟨h.nondegenerate, h.tangent, fun q hq hqe ht =>
      h.deformation q hq hqe (by simpa only [pderiv_map, eval₂_map] using ht)⟩, rest⟩

variable {R R' : Subring ℂ} (C : Family.Chart g R) (Ω : Matrix (Fin g) (Fin g) ℂ)

def primitiveAt : ℂ := aeval (C.normalise (thetaSeries 16 Ω 0)) C.a

def evalCoordinatesAt : MvPolynomial (Fin (siegelDim g)) R →+* ℂ := (aeval (C.y (thetaSeries 16 Ω 0))).toRingHom

def sheets : Set ℂ := {x | C.A.eval₂ (evalCoordinatesAt C Ω) x = 0}

theorem sheets_finite : (sheets C Ω).Finite :=
  (C.A.map (evalCoordinatesAt C Ω)).roots.finite_toSet.subset fun _ hx =>
    (Polynomial.mem_roots (C.monic.map _).ne_zero).2 ((Polynomial.eval_map _ _).trans hx)

theorem exists_baseChange (h : R ≤ R') : ∃ C' : Family.Chart g R', C'.domain = C.domain ∧
    primitiveAt C' Ω = primitiveAt C Ω ∧ sheets C' Ω = sheets C Ω := by
  have e {σ : Type} (x : σ → ℂ) (F : MvPolynomial σ R) :
      aeval x (map (Subring.inclusion h) F) = aeval x F := eval₂Hom_map_hom _ _ _ _
  let C' := baseChange (Subring.inclusion h) C
  have y : C'.y = C.y := funext₂ fun θ j => e _ _
  have base (Ω) : (evalCoordinatesAt C' Ω).comp (map (Subring.inclusion h)) = evalCoordinatesAt C Ω := by
    rw [evalCoordinatesAt, y]
    exact RingHom.ext (e _)
  refine ⟨C', Set.ext fun Ω => and_congr_right' (and_congr_right' ?_), e _ _, Set.ext fun x => ?_⟩
  · exact (RingHom.congr_fun (base Ω) C.d).congr_left.not
  · exact ((Polynomial.eval₂_map _ _ _).trans (congrArg (C.A.eval₂ · x) (base Ω))).congr_left

variable {C Ω}

theorem primitiveAt_mem_sheets (h : Ω ∈ C.domain) : primitiveAt C Ω ∈ sheets C Ω :=
  (C.spec ℂ R.subtype (C.normalise _) ((isNull_thetaSeries h.1).smul _)
    ((Series.scale_smul _).trans (inv_mul_cancel₀ h.2.1)) h.2.2).2.1

theorem separable_map_evalCoordinatesAt (h : Ω ∈ C.domain) : (C.A.map (evalCoordinatesAt C Ω)).Separable := by
  obtain ⟨u, w, e⟩ := C.separable
  refine ⟨.C (evalCoordinatesAt C Ω C.d)⁻¹ * u.map (evalCoordinatesAt C Ω), .C (evalCoordinatesAt C Ω C.d)⁻¹ * w.map (evalCoordinatesAt C Ω), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, Polynomial.derivative_map, ← Polynomial.map_mul,
    ← Polynomial.map_mul, ← Polynomial.map_add, e, Polynomial.map_C, ← Polynomial.C_mul,
    inv_mul_cancel₀ (show evalCoordinatesAt C Ω C.d ≠ 0 from h.2.2), Polynomial.C_1]

theorem exists_change (h : Ω ∈ C.domain) (Q : Polynomial R)
    (hQ : Set.InjOn (Polynomial.aeval · Q) (sheets C Ω)) :
    ∃ C' : Family.Chart g R, Ω ∈ C'.domain ∧ C'.domain ⊆ C.domain ∧ C'.y = C.y ∧
      ∀ Ω', primitiveAt C' Ω' = Polynomial.aeval (primitiveAt C Ω') Q := by
  have const {k : Type} [Field k] (f : R →+* k) (y : Fin (siegelDim g) → k) (x : k) :
      (Q.map MvPolynomial.C).eval₂ (eval₂Hom f y) x = Q.eval₂ f x := by
    rw [Polynomial.eval₂_map, eval₂Hom_comp_C]
  obtain ⟨e, B, he, monic, ⟨u, w, bezout⟩, root, generates⟩ := exists_presentation
    (Q := Q.map MvPolynomial.C) C.monic (separable_map_evalCoordinatesAt h)
    (hQ.congr fun x _ => by exact (const (algebraMap R ℂ) (C.y (thetaSeries 16 Ω 0)) x).symm)
  choose G hG using fun i => generates (C.P i)
  refine ⟨⟨C.toFrame, Polynomial.aeval C.a Q, e * C.d, B, G, monic,
    ⟨u * .C C.d, w * .C C.d, by rw [Polynomial.C_mul, ← bezout]; ring⟩, fun k _ f θ hθ h1 hd => ?_⟩,
    ⟨h.1, h.2.1, (map_mul _ _ _).trans_ne (mul_ne_zero he h.2.2)⟩,
    fun Ω' h' => ⟨h'.1, h'.2.1, right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne h'.2.2)⟩, rfl,
    fun Ω' => (Polynomial.aeval_algHom_apply _ _ _).symm⟩
  rw [map_mul] at hd
  obtain ⟨unramified, hA, hP⟩ := C.spec k f θ hθ h1 (right_ne_zero_of_mul hd)
  rw [Charts.eval₂_polynomial_aeval]
  refine ⟨unramified, ?_, fun i => ?_⟩
  · have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ root hA
    rwa [Polynomial.eval₂_comp, const] at this
  · have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (hG i) hA
    rwa [Polynomial.eval₂_sub, sub_eq_zero, Polynomial.eval₂_comp, const, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, ← hP, ← mul_assoc, ← map_mul] at this

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Chart
