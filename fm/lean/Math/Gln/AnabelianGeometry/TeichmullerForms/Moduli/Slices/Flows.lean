import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Slices.Lifts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial Hurwitz Slices

variable {k B : Type} [Field k] [CommRing B] [Algebra k B] {g n : ℕ} {G : Type} [Group G] [Fintype G]

theorem Slices.pairing_eq_zero_iff [CharZero k] {W : Cover G n k} {Δ p Q : k[X]} (hW : W.IsStable g Δ) {a : k}
    (h₁ : Δ ∣ (X - C a) * p) (h₂ : ¬Δ ∣ p) {q : Series G n k} (hq : q ∈ W.dualizing ^ 2)
    (hQ : poly Δ * sheetTrace q = poly Q) : pairing p q = 0 ↔ Q.eval a = 0 := by
  have i : G × Fin n := (1, ⟨0, hW.pos⟩)
  have hd (r : k[X]) : Δ ∣ r * p - r.eval a • p := by
    rw [smul_eq_C_mul, ← sub_mul]
    exact h₁.trans (mul_dvd_mul_right X_sub_C_dvd_sub_C_eval p)
  have e : poly (Q * p) = poly Δ * sheetTrace (poly p * q) := by rw [sheetTrace_poly_mul, map_mul, ← hQ]; ring
  refine ⟨fun h => by_contra fun h₀ => h₂ ?_, fun h => ?_⟩
  · rw [sheetTrace_eq_poly fun j => by
      have := pairing_congr hW.toIsAdmissible (hd (X ^ j)) hq
      rwa [map_smul, LinearMap.smul_apply, h, smul_zero, pairing_apply, map_mul poly, map_pow, aeval_X, mul_assoc] at this,
      ← map_mul] at e
    rw [← dvd_C_mul h₀, ← smul_eq_C_mul, ← dvd_iff_dvd_of_dvd_sub (hd Q)]
    exact ⟨_, Polynomial.ext fun j => by rw [← coeff_poly_neg i, e, coeff_poly_neg]⟩
  · obtain ⟨r, hr⟩ : Δ ∣ Q * p := by simpa [h] using hd Q
    rw [hr, map_mul, (isUnit_poly hW.monic).mul_right_inj] at e
    rw [pairing_apply, residue_apply, ← coeff_sheetTrace i, ← e, coeff_poly_pos i one_pos]

namespace Chart
variable (U : Chart k g G n)

theorem isCoordinates_coordinate : IsCoordinates k U.coordinate := U.etale

theorem isStable_cover : U.cover.IsStable g U.branchPolynomial := U.isStable

theorem factors_branchPolynomial :
    Factors U.branchPolynomial U.branchPoint U.nodePoint fun e => U.parameter e ^ U.index e :=
  ⟨by rw [Fintype.prod_sum_type]; rfl, U.isCoprime⟩

def logFactor : U.Index → U.A := Sum.elim 1 (Sum.elim 1 U.parameter)

def localField (c : U.Index → U.A) : Fin U.simple ⊕ Fin U.nodes → U.A[X] :=
  Sum.elim (fun j => C (c (.inl j))) fun e =>
    C (c (.inr (.inl e))) + C (algebraMap k _ (U.index e / 2) * c (.inr (.inr e))) * (X - C (U.nodePoint e))

def flowPolynomial (i : U.Index) : U.A[X] := (U.factors_branchPolynomial.exists_dvd_sub (U.localField (Pi.single i 1))).choose

theorem dvd_flowPolynomial (i l) : factor U.branchPoint U.nodePoint (fun e => U.parameter e ^ U.index e) l ∣
    U.flowPolynomial i - U.localField (Pi.single i 1) l := (U.factors_branchPolynomial.exists_dvd_sub _).choose_spec l

variable [CharZero k]

theorem isStable_fibre_map [Nontrivial B] (t : U.A →ₐ[k] B) :
    (U.fibre t).IsStable g (U.branchPolynomial.map (t : U.A →+* B)) :=
  letI := ratAlgebra k U.A
  U.isStable.map _

theorem separable_map_iff (t : U.A →ₐ[k] B) : (U.branchPolynomial.map (t : U.A →+* B)).Separable ↔ IsUnit (t U.boundary) := by
  have H := U.factors_branchPolynomial.map (t : U.A →+* B)
  rw [boundary, map_prod, IsUnit.prod_univ_iff]
  refine ⟨fun h e => ?_, fun h => H.eq_prod ▸ separable_prod H.isCoprime ?_⟩
  · simpa [Hurwitz.factor, derivative_pow, isCoprime_zero_right, isUnit_pow_iff (U.index_pos e).ne'] using
      IsCoprime.map (h.of_dvd (H.dvd (.inr e))) (evalRingHom (t (U.nodePoint e)))
  rintro (j | e)
  · exact separable_X_sub_C
  obtain ⟨b, hb⟩ := ((isUnit_natCast k two_ne_zero).mul ((h e).pow (U.index e))).exists_left_inv
  refine ⟨-2 * C b, C b * (X - C (t (U.nodePoint e))), ?_⟩
  have := congrArg C hb
  simp [Hurwitz.factor, derivative_pow, map_ofNat] at this ⊢
  linear_combination this

theorem isSmooth_fibre_iff [Nontrivial B] (t : U.A →ₐ[k] B) : (U.fibre t).IsSmooth g ↔ IsUnit (t U.boundary) := by
  let := ratAlgebra k B
  rw [← separable_map_iff]
  exact ⟨fun ⟨Δ, h, hΔ⟩ => h.toIsAdmissible.unique (U.isStable_fibre_map t).toIsAdmissible ▸ hΔ,
    fun h => ⟨_, U.isStable_fibre_map t, h⟩⟩

theorem boundary_ne_zero_of_separable (T : Trait k) {ψ : U.A →ₐ[k] T.O} {Δ : T.O[X]} (h : (U.fibre ψ).IsStable g Δ)
    (hΔ : (Δ.map (algebraMap T.O T.K)).Separable) : ψ U.boundary ≠ 0 := by
  let := ratAlgebra k T.O
  rw [h.toIsAdmissible.unique (U.isStable_fibre_map ψ).toIsAdmissible, Polynomial.map_map] at hΔ
  simpa using (U.separable_map_iff ((IsScalarTower.toAlgHom k T.O T.K).comp ψ)).1 hΔ

theorem exists_isFlow (i : U.Index) : ∃ D : Derivation k U.A U.A, IsFlow U.cover D (U.flowPolynomial i) ∧
    ∀ j, D (U.coordinate j) = (Pi.single i 1 : U.Index → U.A) j * U.logFactor j := by
  obtain ⟨D, hK, hD⟩ := U.isUniversal.exists_derivation U.isStable_cover.toIsAdmissible 0 0 (U.flowPolynomial i)
  have node (e) := (hK.factor U.factors_branchPolynomial (.inr e)).node (q₀ := 0) (by simp) (U.dvd_flowPolynomial i (.inr e))
  refine ⟨D, fun w hw => by simpa using hD w hw, ?_⟩
  rintro (j | e | e)
  · simpa [coordinate, logFactor] using
      (hK.factor U.factors_branchPolynomial (.inl j)).simple (q₀ := 0) (by simp) (U.dvd_flowPolynomial i (.inl j))
  · simpa [coordinate, logFactor] using (node e).1
  · have h := (node e).2
    beta_reduce at h
    have h₀ : U.parameter e ≠ 0 := U.isCoordinates_coordinate.algebraicIndependent.ne_zero (.inr (.inr e))
    rw [← mul_assoc 2, ← map_ofNat (algebraMap k U.A) 2, ← map_mul, mul_div_cancel₀ _ two_ne_zero, map_natCast,
      D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← pow_sub_one_mul (U.index_pos e).ne'] at h
    refine mul_left_cancel₀ (mul_ne_zero (isUnit_natCast k (U.index_pos e).ne').ne_zero (pow_ne_zero (U.index e - 1) h₀)) ?_
    simp only [coordinate, logFactor, Sum.elim_inr]
    linear_combination h

omit [Algebra k B] in
theorem exists_dvd_sub_sum (t : U.A →+* B) (p : B[X]) :
    ∃ c : U.Index → B, U.branchPolynomial.map t ∣ p - ∑ i, c i • (U.flowPolynomial i).map t := by
  have key (p : U.A[X]) : ∃ c : U.Index → U.A, U.branchPolynomial ∣ p - ∑ i, c i • U.flowPolynomial i := by
    have (e : Fin U.nodes) : ∃ α β, (X - C (U.nodePoint e)) ^ 2 - C (U.parameter e ^ U.index e) ∣
        p - (C α + C β * (X - C (U.nodePoint e))) := by
      induction p using Polynomial.induction_on with
      | C a => exact ⟨a, 0, by simp⟩
      | add p q hp hq =>
        obtain ⟨⟨a, b, r, h⟩, a', b', r', h'⟩ := And.intro hp hq
        exact ⟨a + a', b + b', r + r', by simp only [C_add]; linear_combination h + h'⟩
      | monomial m c ih =>
        obtain ⟨a, b, r, h⟩ := ih
        exact ⟨a * U.nodePoint e + b * U.parameter e ^ U.index e, a + b * U.nodePoint e, X * r + C b, by
          simp only [C_add, C_mul]; linear_combination X * h⟩
    choose α β h using this
    obtain ⟨c, hc⟩ : ∃ c, ∀ l, factor U.branchPoint U.nodePoint (fun e => U.parameter e ^ U.index e) l ∣ p - U.localField c l := by
      refine ⟨Sum.elim (fun j => p.eval (U.branchPoint j)) (Sum.elim α fun e => algebraMap k _ (U.index e / 2)⁻¹ * β e), ?_⟩
      rintro (j | e)
      · exact X_sub_C_dvd_sub_C_eval
      · simp only [localField, Sum.elim_inr, Sum.elim_inl]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (by simp [(U.index_pos e).ne']), map_one, one_mul]
        exact h e
    refine ⟨c, U.factors_branchPolynomial.eq_prod ▸ Fintype.prod_dvd_of_coprime U.isCoprime fun l => ?_⟩
    have : ∑ i, C (c i) * U.localField (Pi.single i 1) l = U.localField c l := by
      obtain j | e := l <;> simp [localField, Pi.single_apply, apply_ite C, mul_add, Finset.sum_add_distrib]
      ring
    convert dvd_sub (hc l) (Finset.dvd_sum (s := .univ) fun i _ => (U.dvd_flowPolynomial i l).mul_left (C (c i))) using 1
    simp only [mul_sub, Finset.sum_sub_distrib, this, smul_eq_C_mul]; ring
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨⟨c, h⟩, c', h'⟩ := And.intro hp hq
    exact ⟨c + c', by simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_sub_add_comm] using dvd_add h h'⟩
  | monomial m b =>
    obtain ⟨c, h⟩ := key (X ^ m)
    refine ⟨fun i => b * t (c i), ?_⟩
    simpa only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_smul, Polynomial.map_pow, map_X, smul_sub,
      Finset.smul_sum, mul_smul, smul_X_eq_monomial] using dvd_smul_of_dvd b (Polynomial.map_dvd t h)

theorem lifts_iff {t : U.A →ₐ[k] B} {δ : U.A →+ B} (hδ : IsTangent t δ) {p : B[X]} {c : U.Index → B}
    (hp : U.branchPolynomial.map (t : U.A →+* B) ∣ p - ∑ i, c i • (U.flowPolynomial i).map (t : U.A →+* B)) :
    U.cover.Lifts (t : U.A →+* B) δ (poly p) ↔ ∀ i, δ (U.coordinate i) = c i * t (U.logFactor i) := by
  let := ratAlgebra k U.A
  let := ratAlgebra k B
  choose D hD hx using U.exists_isFlow
  obtain ⟨l, hl, rfl⟩ := hδ.exists_mem
  obtain ⟨l', hl', e⟩ : ∃ l' ∈ tangent t, ∀ a, l' a = ∑ i, c i * t (D i a) :=
    ⟨_, sum_mem (t := .univ) fun i _ => Submodule.smul_mem _ (c i) (comp_mem_tangent t (D i)), by simp⟩
  have h : U.cover.Lifts (t : U.A →+* B) l'.toAddMonoidHom (poly p) :=
    lifts_congr (lifts_sum hD _ c e) fun q => pairing_congr (U.isStable_cover.toIsAdmissible.map _) hp
  have hc (i) : l' (U.coordinate i) = c i * t (U.logFactor i) := by simp [e, hx, Pi.single_apply, apply_ite t]
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · rwa [sub_eq_zero.1 (U.isUniversal.tangent_eq_zero (sub_mem hl hl') fun w hw => ?_)]
    convert sub_mem (h' w hw) (h w hw) using 1
    ext; simp
  · rwa [sub_eq_zero.1 (U.isCoordinates_coordinate.separates t _ (sub_mem hl hl') fun i =>
      sub_eq_zero.2 ((h' i).trans (hc i).symm))]

theorem isFlow_fibre (t : U.A →ₐ[k] B) {D : Derivation k B B} (c : U.Index → B)
    (h : ∀ i, D (t (U.coordinate i)) = c i * t (U.logFactor i)) :
    IsFlow (U.fibre t) D (∑ i, c i • (U.flowPolynomial i).map (t : U.A →+* B)) :=
  (isFlow_map_iff _).2 ((U.lifts_iff (t := t) ((IsTangent.derivation D).comp t) (c := c) (by simp)).2 h)

theorem exists_components (t : U.A →ₐ[k] B) {D : Derivation k B B} {p : B[X]} (h : IsFlow (U.fibre t) D p) :
    ∃ c : U.Index → B, U.branchPolynomial.map (t : U.A →+* B) ∣ p - ∑ i, c i • (U.flowPolynomial i).map (t : U.A →+* B) ∧
      ∀ i, D (t (U.coordinate i)) = c i * t (U.logFactor i) :=
  (U.exists_dvd_sub_sum _ p).imp fun _ hc =>
    ⟨hc, (U.lifts_iff (t := t) ((IsTangent.derivation D).comp t) hc).1 ((isFlow_map_iff _).1 h)⟩

theorem dvd_sub_of_isFlow [IsDomain B] {t : U.A →ₐ[k] B} (ht : ∀ e, t (U.parameter e) ≠ 0) {D : Derivation k B B}
    {p p' : B[X]} (h : IsFlow (U.fibre t) D p) (h' : IsFlow (U.fibre t) D p') :
    U.branchPolynomial.map (t : U.A →+* B) ∣ p - p' := by
  obtain ⟨c, h, e⟩ := U.exists_components t h
  obtain ⟨c', h', e'⟩ := U.exists_components t h'
  obtain rfl : c = c' := funext fun i => mul_right_cancel₀ (by obtain _ | _ | e := i <;> simp [logFactor, ht])
    ((e i).symm.trans (e' i))
  simpa using dvd_sub h h'

variable [IsAlgClosed k]

theorem exists_pairing_parameter (e : Fin U.nodes) : ∃ q ∈ (U.fibre U.centre).quadratic,
    ∀ e', pairing ((U.flowPolynomial (.inr (.inr e'))).map (U.centre : U.A →+* k)) q = 0 ↔ e' ≠ e := by
  classical
  have H := U.factors_branchPolynomial.map (U.centre : U.A →+* k)
  have h₀ (e) : (U.centre : U.A →+* k) (U.parameter e ^ U.index e) = 0 := by simp [U.centre_parameter, (U.index_pos e).ne']
  obtain ⟨q, hq, Q, hQ, h⟩ := (U.isStable_fibre_map U.centre).exists_quadratic (Pi.single (U.centre (U.nodePoint e)) 1)
  refine ⟨q, hq, fun e' => ?_⟩
  have hP (l) := Polynomial.map_dvd (U.centre : U.A →+* k) (U.dvd_flowPolynomial (.inr (.inr e')) l)
  simp only [factor_map, h₀, Polynomial.map_sub] at hP H
  have h₁ := hP (.inr e')
  have h₂ := H.dvd (.inr e')
  simp [Hurwitz.factor, localField] at h₁ h₂
  rw [pairing_eq_zero_iff (U.isStable_fibre_map U.centre) (a := U.centre (U.nodePoint e')) ?_ (fun h => ?_) hq.1.1 hQ, h]
  · obtain rfl | hne := eq_or_ne e' e
    · simp
    refine iff_of_true (Pi.single_eq_of_ne (fun h => ?_) _) hne
    simpa [Hurwitz.factor, h] using (H.isCoprime (Sum.inr_injective.ne hne)).map (evalRingHom (U.centre (U.nodePoint e)))
  · obtain ⟨r, hr⟩ := h₂; simp [hr]
  · obtain ⟨r, hr⟩ := h₂; simp [hr, derivative_pow]
  · rw [H.eq_prod]
    refine Fintype.prod_dvd_of_coprime H.isCoprime fun l => ?_
    obtain rfl | hl := eq_or_ne l (.inr e')
    · obtain ⟨r, hr⟩ := h₁
      exact ⟨(X - C (U.centre (U.nodePoint e'))) * r + C (U.index e' / 2 : k), by
        simp [Hurwitz.factor, eq_add_of_sub_eq hr]; ring⟩
    have : U.localField (Pi.single (.inr (.inr e')) 1) l = 0 := by
      obtain j | l := l
      · simp [localField]
      · simp [localField, ne_of_apply_ne _ hl]
    exact Dvd.dvd.mul_left (by simpa [this] using hP l) _
  · obtain ⟨r, hr⟩ := (dvd_iff_dvd_of_dvd_sub h₁).1 (h₂.trans h)
    simpa [derivative_pow, (U.index_pos e').ne'] using congr((derivative $hr).eval (U.centre (U.nodePoint e')))

theorem exists_moduli : ∃ (ι : Fin (3 * g - 3) ↪ U.Index) (node : Fin U.nodes ↪ Fin (3 * g - 3)),
    (∀ e, ι (node e) = .inr (.inr e)) ∧ ∀ j, ∃ q ∈ (U.fibre U.centre).quadratic,
      ∀ i, pairing ((U.flowPolynomial (ι i)).map (U.centre : U.A →+* k)) q = if i = j then 1 else 0 := by
  classical
  have hW := U.isStable_fibre_map U.centre
  have := (hW.quadratic_map (.id k)).1
  let l (i : U.Index) : Module.Dual k (U.fibre U.centre).quadratic :=
    pairing ((U.flowPolynomial i).map (U.centre : U.A →+* k)) ∘ₗ Submodule.subtype _
  have h₁ : LinearIndepOn k l (.range fun e => .inr (.inr e)) := by
    refine (linearIndepOn_range_iff (Sum.inr_injective.comp Sum.inr_injective) _).2
      (Fintype.linearIndependent_iff.2 fun c hc e => ?_)
    obtain ⟨q, hq, h⟩ := U.exists_pairing_parameter e
    have := congr($hc ⟨q, hq⟩)
    rw [LinearMap.sum_apply, Fintype.sum_eq_single e fun e' he => by simp [l, h, he]] at this
    simpa [l, h] using this
  have h₂ : Submodule.span k (.range l) = ⊤ := Submodule.span_eq_top_of_ne_zero fun q hq => by
    by_contra! h
    have h₀ (p : k[X]) : pairing p q.1 = 0 := by
      obtain ⟨c, hc⟩ := U.exists_dvd_sub_sum (U.centre : U.A →+* k) p
      rw [pairing_congr hW.toIsAdmissible hc q.2.1.1, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul]; exact mul_eq_zero_of_right (c i) (h (l i) ⟨i, rfl⟩)
    refine hq (Subtype.ext (hW.eq_zero_of_trace q.2 ?_))
    rw [← sheet_sheetTrace (1, ⟨0, hW.pos⟩), sheetTrace_eq_poly fun j => by simpa [pairing_apply] using h₀ (X ^ j),
      tracePoly_eq_zero (degreeLE_mono (by norm_num) q.2.1.2), map_zero, map_zero]
  obtain ⟨s, -, hs, h₃, h₄⟩ := exists_linearIndepOn_extension h₁ (Set.subset_univ _)
  let b := Module.Basis.mk h₄ (by rwa [← h₂, Submodule.span_le, ← Set.image_univ, ← Set.image_eq_range])
  have σ : s ≃ Fin (3 * g - 3) := Fintype.equivFinOfCardEq (by
    rw [← Module.finrank_eq_card_basis b, Subspace.dual_finrank_eq, hW.finrank_quadratic])
  refine ⟨σ.symm.toEmbedding.trans (.subtype _), ⟨fun e => σ ⟨_, hs ⟨e, rfl⟩⟩, fun _ _ h => by simpa using h⟩,
    fun e => congrArg Subtype.val (σ.symm_apply_apply _), fun j => ?_⟩
  obtain ⟨q, hq⟩ := (Module.bijective_dual_eval k _).2 (b.coord (σ.symm j))
  have e (i) : b (σ.symm i) q = if i = j then 1 else 0 := by simpa [Finsupp.single_apply] using congr($hq (b (σ.symm i)))
  exact ⟨q, q.2, fun i => Eq.trans (by rw [show b _ = _ from Module.Basis.mk_apply ..]; rfl) (e i)⟩

end Chart
end MainClauses.AnabelianReciprocity.Forms.Moduli
