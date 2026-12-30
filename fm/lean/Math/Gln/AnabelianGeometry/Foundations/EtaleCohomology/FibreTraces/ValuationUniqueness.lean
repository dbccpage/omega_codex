import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.ResidueSurjectivity
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.PlaceResidueUniqueness
open SpecializationResidueSurjectivity
variable {k M : Type} [Field k] [Field M] [Algebra k M] (ht : Algebra.trdeg k M = 1)
include ht
theorem alg {w : M} (hw : Transcendental k w) : Algebra.IsAlgebraic (Algebra.adjoin k {w}) M := by
  have h : AlgebraicIndependent k fun _ : Unit => w := algebraicIndependent_unique_type_iff.2 hw
  have := (h.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [ht])).isAlgebraic
  rwa [Set.range_const] at this
theorem prim {w : M} (hw : Transcendental k w) (y : M) : ∃ P : k[X][X], (P.map (aeval w).toRingHom).eval y = 0 ∧ ∃ j, (P.coeff j).coeff 0 ≠ 0 := by
  obtain ⟨Q, hQ, e⟩ := (alg ht hw).1 y
  obtain ⟨P, hP⟩ : Q.map (algebraMap _ M) ∈ lifts (aeval (R := k) w).toRingHom := (lifts_iff_coeff_lifts _).2 fun n => by
    have := (Q.coeff n).2
    rw [coeff_map]
    exact (Algebra.adjoin_singleton_eq_range_aeval k w).le this
  have h0 : P ≠ 0 := by
    rintro rfl
    exact (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hQ (by simpa using hP.symm)
  have h1 : (P.map (aeval w).toRingHom).eval y = 0 := by
    rw [coe_mapRingHom] at hP; rw [hP, eval_map]; exact e
  refine ⟨P.primPart, ?_, by_contra fun h => ?_⟩
  · rw [P.eq_C_content_mul_primPart, Polynomial.map_mul, map_C, eval_mul, eval_C] at h1
    exact (mul_eq_zero.1 h1).resolve_left fun h => hw ⟨_, fun h => h0 (content_eq_zero_iff.1 h), h⟩
  · push Not at h
    exact not_isUnit_X (P.isPrimitive_primPart X ((C_dvd_iff_dvd_coeff _ _).2 fun i => X_dvd_iff.2 (h i)))
omit ht
theorem ev_mem {V : ValuationSubring M} {P : M[X]} {y : M} (h : ∀ i, P.coeff i ∈ V) (hy : y ∈ V) : P.eval y ∈ V := by
  rw [eval_eq_sum_range]; exact sum_mem fun i _ => mul_mem (h i) (pow_mem hy i)
theorem ae_mem {V : ValuationSubring M} (hk : ∀ c, algebraMap k M c ∈ V) (P : k[X]) {y : M} (hy : y ∈ V) : aeval y P ∈ V := by
  rw [← eval_map_algebraMap]; exact ev_mem (fun i => by rw [coeff_map]; exact hk _) hy
theorem mul_lt {V : ValuationSubring M} {a y : M} (ha : a ∈ V) (hy : V.valuation y < 1) : V.valuation (a * y) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff a).2 ha) zero_le hy
theorem mem_lt {V : ValuationSubring M} {y : M} (hy : V.valuation y < 1) : y ∈ V := (V.valuation_le_one_iff y).1 hy.le
theorem ae_lt {V : ValuationSubring M} (hk : ∀ c, algebraMap k M c ∈ V) (P : k[X]) {y : M} (hy : V.valuation y < 1) :
    V.valuation (aeval y P - algebraMap k M (P.coeff 0)) < 1 := by
  conv_lhs => rw [← congrArg (aeval y) (divX_mul_X_add P)]
  simpa using mul_lt (ae_mem hk P.divX (mem_lt hy)) hy
theorem cz {V : ValuationSubring M} (hk : ∀ c, algebraMap k M c ∈ V) {c : k} (h : V.valuation (algebraMap k M c) < 1) : c = 0 := by
  rw [SpecializationValuationComparison.lt_iff, ← map_inv₀] at h
  simpa using h.resolve_right (not_not.2 (hk _))
variable [IsAlgClosed k]
theorem transcendental_of_not_mem_range {w : M} (h : w ∉ Set.range (algebraMap k M)) : Transcendental k w := fun h' =>
  h (minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h'.isIntegral)))
theorem transcendental_of_valuation_lt_one {V : ValuationSubring M} (hk : ∀ c, algebraMap k M c ∈ V) {w : M} (h0 : w ≠ 0) (h : V.valuation w < 1) : Transcendental k w :=
  transcendental_of_not_mem_range (by rintro ⟨c, rfl⟩; exact h0 (by simp [cz hk h]))
include ht
theorem res {V : ValuationSubring M} (hk : ∀ c, algebraMap k M c ∈ V) (hV : V ≠ ⊤) : ∃ r : V →+* k, ∀ y : V, V.valuation (y - algebraMap k M (r y)) < 1 := by
  obtain ⟨w, hw⟩ : ∃ w, w ∉ V := by by_contra h; push Not at h; exact hV (eq_top_iff.2 fun x _ => h x)
  have h1 : V.valuation w⁻¹ < 1 := (SpecializationValuationComparison.lt_iff _ _).2 (Or.inr (by rwa [inv_inv]))
  have h2 := transcendental_of_valuation_lt_one hk (inv_ne_zero fun h : w = 0 => hw (h ▸ V.zero_mem)) h1
  let i : k →+* V := (algebraMap k M).codRestrict V hk
  letI := ((IsLocalRing.residue V).comp i).toAlgebra
  have : Algebra.IsAlgebraic k (IsLocalRing.ResidueField V) := ⟨fun t => by
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective t
    obtain ⟨P, e, j, hj⟩ := prim ht h2 y.1
    refine ⟨P.map constantCoeff, fun h => hj (by simpa using congrArg (coeff · j) h), ?_⟩
    let a : k[X] →+* V := (aeval w⁻¹).toRingHom.codRestrict V fun Q => ae_mem hk Q (mem_lt h1)
    have h3 : (algebraMap k _).comp constantCoeff = (IsLocalRing.residue V).comp a := RingHom.ext fun Q =>
      (Ideal.Quotient.eq.2 ((V.valuation_lt_one_iff _).2 (ae_lt hk Q h1))).symm
    have h4 : P.eval₂ a y = 0 := V.subtype_injective (by rw [hom_eval₂, ← eval_map]; exact e)
    rw [aeval_def, eval₂_map, h3, ← hom_eval₂, h4, map_zero]⟩
  let E := RingEquiv.ofBijective _ (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := IsLocalRing.ResidueField V))
  exact ⟨E.symm.toRingHom.comp (IsLocalRing.residue V), fun y => (V.valuation_lt_one_iff (y - i _)).1 (Ideal.Quotient.eq.1 (E.apply_symm_apply _).symm)⟩
theorem uniq {V W : ValuationSubring M} (hk : ∀ c, algebraMap k M c ∈ V) (hk' : ∀ c, algebraMap k M c ∈ W) {w : M} (h0 : w ≠ 0) (h : V.valuation w < 1) (h' : w ∈ W)
    (hc : ∀ t, (∀ U : ValuationSubring M, (∀ c, algebraMap k M c ∈ U) → w ∈ U → t ∈ U) → W.valuation t < 1 → V.valuation t < 1) : V ≤ W := by
  have hV : V ≠ ⊤ := by rintro rfl; exact ((SpecializationValuationComparison.lt_iff _ _).1 h).elim h0 fun h => h trivial
  obtain ⟨r, hr⟩ := res ht hk hV
  suffices ∀ y, V.valuation y < 1 → y ∈ W from fun y hy => by simpa using W.add_mem _ _ (this _ (hr ⟨y, hy⟩)) (hk' (r ⟨y, hy⟩))
  intro y hy
  by_contra hn
  have y0 : y ≠ 0 := fun h => hn (h ▸ W.zero_mem)
  obtain ⟨P, e, j, hj⟩ := prim ht (transcendental_of_valuation_lt_one hk h0 h) y
  set Q := P.map (aeval w).toRingHom with hQ
  have c1 : ∀ j i, (divX^[j] Q).coeff i = aeval w (P.coeff (i + j)) := fun j => by
    induction j with
    | zero => intro i; simp [hQ]
    | succ j ih => intro i; rw [Function.iterate_succ_apply', coeff_divX, ih]; congr 2; omega
  have c2 : ∀ j, (divX^[j] Q).eval y = (divX^[j + 1] Q).eval y * y + aeval w (P.coeff j) := fun j => by
    conv_lhs => rw [← divX_mul_X_add (divX^[j] Q)]
    rw [Function.iterate_succ_apply', c1]; simp
  have c3 : ∀ j, (divX^[j + 1] Q).eval y = ((divX^[j] Q).eval y - aeval w (P.coeff j)) * y⁻¹ := fun j => by rw [c2 j]; field_simp; ring
  have c4 : ∀ j (U : ValuationSubring M), (∀ c, algebraMap k M c ∈ U) → w ∈ U → (divX^[j] Q).eval y ∈ U := fun j U a b => by
    rcases U.mem_or_inv_mem y with c | c
    · exact ev_mem (fun i => c1 j i ▸ ae_mem a _ b) c
    induction j with
    | zero => exact (show Q.eval y ∈ U from e ▸ U.zero_mem)
    | succ j ih => rw [c3]; exact mul_mem (sub_mem ih (ae_mem a _ b)) c
  have c5 := hc _ (c4 j) (by
    cases j with
    | zero => simp [e]
    | succ j => rw [c3]; exact mul_lt (sub_mem (c4 j W hk' h') (ae_mem hk' _ h')) ((SpecializationValuationComparison.lt_iff _ _).2 (Or.inr (by rwa [inv_inv]))))
  have c6 := Valuation.map_sub_lt _ (Valuation.map_sub_lt _ c5 (mul_lt (c4 (j + 1) V hk (mem_lt h)) hy)) (ae_lt hk (P.coeff j) h)
  rw [c2 j] at c6
  exact hj (cz hk (by simpa using c6))
end PadicSections.G.FunctionFieldLanglands.PlaceResidueUniqueness
