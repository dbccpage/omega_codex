import Gln.AnabelianGeometry.TeichmullerForms.Moduli.ChartExistence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open MulAction Series Polynomial Nodal Hurwitz

variable {k : Type} [Field k] {g : ℕ} {G : Type} [Group G] [Fintype G] {n : ℕ} (U : Chart k g G n)

namespace Hurwitz

def parameterField (e : Fin U.nodes) : Derivation k U.A U.A := (chart_isCoordinates U).field (.inr (.inr e))

@[simp] theorem parameterField_apply (e f) : parameterField U e (U.parameter f) = if e = f then 1 else 0 :=
  ((chart_isCoordinates U).field_apply _ (.inr (.inr f))).trans (by simp)

def nodeFactor (e : Fin U.nodes) : U.A[X] := (X - C (U.nodePoint e)) ^ 2 - C (U.parameter e ^ U.index e)

variable {U} in
theorem nodeFactor_map {t : U.A →ₐ[k] k} {e} (he : t (U.parameter e) = 0) :
    (nodeFactor U e).map (t : U.A →+* k) = (X - C (t (U.nodePoint e))) ^ 2 := by
  simp [nodeFactor, he, (U.index_pos e).ne']

variable [CharZero k]

variable {U} in
theorem Keeps.parameter {D D' : Derivation k U.A U.A} {p q} (H : Keeps U.branchPolynomial D' q D p) (e) {q₀ p₀ p₁}
    (hq : nodeFactor U e ∣ q - C q₀) (hp : nodeFactor U e ∣ p - (C p₀ + C p₁ * (X - C (U.nodePoint e)))) :
    D' (U.nodePoint e) + q₀ * D (U.nodePoint e) = p₀ ∧
      U.index e * (D' (U.parameter e) + q₀ * D (U.parameter e)) = 2 * p₁ * U.parameter e := by
  obtain ⟨h1, h2⟩ := (H.factor (chart_factors U) (.inr e)).node hq hp
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (U.index_pos e).ne'
  refine ⟨h1, mul_left_cancel₀ (pow_ne_zero m (chart_parameter_ne_zero U e)) ?_⟩
  simp [hm, -mul_eq_mul_left_iff] at h2 ⊢
  linear_combination h2

theorem exists_field_at_node (e) (D : Derivation k U.A U.A) (q₀ p₁ u : U.A)
    (hu : U.index e * (u + q₀ * D (U.parameter e)) = 2 * p₁ * U.parameter e) :
    ∃ q p, nodeFactor U e ∣ q - C q₀ ∧
      nodeFactor U e ∣ p - (C (q₀ * D (U.nodePoint e)) + C p₁ * (X - C (U.nodePoint e))) ∧
      ∀ w ∈ U.cover.ring, u • mapCoeff (parameterField U e).toLinearMap.toAddMonoidHom w +
        (poly q * mapCoeff D.toLinearMap.toAddMonoidHom w + poly p * deriv w) ∈ U.cover.ring := by
  have crt (r) : ∃ p, nodeFactor U e ∣ p - r ∧ (∀ j, X - C (U.branchPoint j) ∣ p) ∧ ∀ f ≠ e, nodeFactor U f ∣ p :=
    ((chart_factors U).exists_dvd_sub (Pi.single (.inr e) r)).imp fun p h =>
      ⟨by simpa [factor, nodeFactor] using h (.inr e), fun j => by simpa [factor] using h (.inl j),
        fun f hf => by simpa [factor, nodeFactor, hf] using h (.inr f)⟩
  obtain ⟨q, hq, hq1, hq2⟩ := crt (C q₀)
  obtain ⟨p, hp, hp1, hp2⟩ := crt (C (q₀ * D (U.nodePoint e)) + C p₁ * (X - C (U.nodePoint e)))
  obtain ⟨D', H, h⟩ := U.isUniversal.exists_derivation (Δ := U.branchPolynomial) U.isStable.toIsAdmissible q D p
  have hm (f) : (U.index f : U.A) ≠ 0 := (isUnit_natCast k (U.index_pos f).ne').ne_zero
  have h1 (j) : D' (U.branchPoint j) = 0 := by
    simpa using (H.factor (chart_factors U) (.inl j)).simple (q₀ := 0) (p₀ := 0) (by simp [hq1]) (by simp [hp1])
  have h2 (f) : D' (U.nodePoint f) = 0 ∧ D' (U.parameter f) = if f = e then u else 0 := by
    by_cases hf : f = e
    · simpa [hf, ← hu, hm] using H.parameter e hq hp
    · simpa [hf, hm] using H.parameter f (q₀ := 0) (p₀ := 0) (p₁ := 0) (by simp [hq2 f hf]) (by simp [hp2 f hf])
  have h3 (a) : D' a = u * parameterField U e a := by
    rw [(chart_isCoordinates U).derivation_apply, Finset.sum_eq_single (.inr (.inr e))]
    · exact congrArg (· * _) ((h2 e).2.trans (by simp))
    · rintro (j | f | f) - hf <;> refine mul_eq_zero_of_left ?_ _
      exacts [h1 j, (h2 f).1, (h2 f).2.trans (ite_eq_right (by simpa using hf))]
    · simp
  refine ⟨q, p, hq, hp, fun w hw => ?_⟩
  convert h w hw using 2
  ext; simp [h3]

end Hurwitz

namespace Chart

structure Deforms (t : U.A →ₐ[k] k) (δ : U.A →ₗ[k] k) (c : Series G n k →ₗ[k] Series G n k) : Prop where
  leibniz : ∀ a b, δ (a * b) = δ a * t b + t a * δ b
  isDeformation : (U.fibre t).IsDeformation c
  sub_mem : ∀ w ∈ U.cover.ring, mapCoeff δ.toAddMonoidHom w - c (Series.map (t : U.A →+* k) w) ∈ (U.fibre t).ring

variable {t : U.A →ₐ[k] k} {δ : U.A →ₗ[k] k} {c : Series G n k →ₗ[k] Series G n k}

theorem exists_deforms (hδ : ∀ a b, δ (a * b) = δ a * t b + t a * δ b) : ∃ c, U.Deforms t δ c :=
  (U.cover.exists_isDeformation (t := (t : U.A →+* k)) (δ := δ.toAddMonoidHom) hδ).imp fun _ h => ⟨hδ, h.1, h.2⟩

theorem existsUnique_deforms (hc : (U.fibre t).IsDeformation c) : ∃! δ, U.Deforms t δ c := by
  obtain ⟨δ, h1, h2⟩ := U.isUniversal.exists_tangent t hc
  refine ⟨δ, ⟨h1, hc, h2⟩, fun δ' h => sub_eq_zero.1
    (U.isUniversal.tangent_eq_zero ((tangent t).sub_mem h.leibniz h1) fun w hw => ?_)⟩
  convert sub_mem (h.sub_mem w hw) (h2 w hw) using 1
  ext; simp

variable [CharZero k] {e : Fin U.nodes}

variable {U} in
theorem Deforms.apply_parameter_eq_zero_iff (hc : U.Deforms t δ c) (he : t (U.parameter e) = 0) :
    δ (U.parameter e) = 0 ↔ ∃ p q : k[X], q.eval (t (U.nodePoint e)) ≠ 0 ∧
      ∀ w ∈ (U.fibre t).ring, poly q * c w - poly p * deriv w ∈ (U.fibre t).ring := by
  have hy := chart_isCoordinates U
  obtain ⟨D, hD, hD'⟩ : ∃ D : Derivation k U.A U.A, (∀ f, δ f = t (D f)) ∧
      ∀ i, D (U.coordinate i) = δ (U.coordinate i) • 1 :=
    ⟨∑ i, δ (U.coordinate i) • hy.field i, fun f => by simpa using hy.tangent_apply (t := t) hc.leibniz f, by
      simp [-Fintype.sum_sum_type]⟩
  have key (q p w) (hw : w ∈ U.cover.ring) :
      Series.map (t : U.A →+* k) (poly q * mapCoeff D.toLinearMap.toAddMonoidHom w + poly p * deriv w) ∈ (U.fibre t).ring ↔
      poly (q.map (t : U.A →+* k)) * c (Series.map (t : U.A →+* k) w) -
        poly (-p.map (t : U.A →+* k)) * deriv (Series.map (t : U.A →+* k) w) ∈ (U.fibre t).ring := by
    refine Iff.trans (iff_of_eq (congrArg _ ?_))
      (add_mem_cancel_left (mul_mem ((U.fibre t).poly_mem (q.map (t : U.A →+* k))) (hc.sub_mem w hw)))
    rw [show mapCoeff δ.toAddMonoidHom w = Series.map (t : U.A →+* k) (mapCoeff D.toLinearMap.toAddMonoidHom w) from
      Series.ext fun _ _ => hD _]
    simp only [map_add, map_mul, map_poly, map_deriv, map_neg]; ring
  constructor
  · intro h0
    have h1 : D (U.parameter e) = δ (U.parameter e) • 1 := hD' (.inr (.inr e))
    obtain ⟨q, p, ⟨r, hr⟩, -, h⟩ := exists_field_at_node U e D 1 0 0 (by simp [h1, h0])
    refine ⟨-p.map (t : U.A →+* k), q.map (t : U.A →+* k), by simp [eq_add_of_sub_eq hr, nodeFactor_map he], fun w hw => ?_⟩
    induction hw using ring_induction with
    | add f h _ _ hf hh => convert add_mem hf hh using 1; simp only [map_add]; ring
    | smul b f _ hf => simpa [smul_sub] using Subalgebra.smul_mem _ hf b
    | base w hw => exact (key q p w hw).1 (U.cover.map_mem _ (by simpa using h w hw))
  rintro ⟨p, q, hq, h⟩
  obtain ⟨u, v, huv⟩ := ((irreducible_X_sub_C _).coprime_iff_not_dvd.2 (mt dvd_iff_isRoot.1 hq)).pow_left (m := 2)
  have surj := Polynomial.map_surjective (t : U.A →+* k) fun a => ⟨_, t.commutes a⟩
  obtain ⟨u, rfl⟩ := surj u
  obtain ⟨P, hP⟩ := surj (-(v * p))
  obtain ⟨D', H, h1⟩ := U.isUniversal.exists_derivation (Δ := U.branchPolynomial) U.isStable.toIsAdmissible
    (1 - u * nodeFactor U e) D P
  have h2 : t (D' (U.parameter e)) = 0 := by
    refine LinearMap.congr_fun (U.isUniversal.tangent_eq_zero (comp_mem_tangent t D') fun w hw => ?_) _
    have := U.cover.map_mem (t : U.A →+* k) (h1 w hw)
    rw [map_add] at this
    refine (add_mem_cancel_right ((key _ _ w hw).2 ?_)).1 this
    rw [hP, Polynomial.map_sub, Polynomial.map_mul, nodeFactor_map he, Polynomial.map_one, ← eq_sub_of_add_eq' huv]
    simpa [mul_sub, mul_assoc] using mul_mem ((U.fibre t).poly_mem v) (h _ (U.cover.map_mem _ hw))
  have hF : IsMonicOfDegree (nodeFactor U e) 2 := isMonicOfDegree_node ..
  obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one (Nat.le_of_lt_succ
    ((natDegree_modByMonic_lt P hF.monic fun h => by simpa [h] using hF.natDegree_eq).trans_eq hF.natDegree_eq))
  have h3 := (H.parameter e (q₀ := 1) (p₀ := a * U.nodePoint e + b) (p₁ := a) (by simp) ⟨P /ₘ nodeFactor U e, by
    rw [map_add, map_mul]; linear_combination hab - modByMonic_add_div P (nodeFactor U e)⟩).2
  simpa [h2, he, (U.index_pos e).ne', hD] using congrArg t h3

variable [IsAlgClosed k] {E : Type} [CommRing E] [Algebra k E] [IsFunctionRing k E] [MulSemiringAction G E]
  [SMulCommClass G k E] {Y : Gluing k E} {j : Coordinate k G n E}
  (h : Y.Models j (U.fibre t) (U.branchPolynomial.map (t : U.A →+* k))) {P : Point k E}
include h

theorem exists_branch (he : t (U.parameter e) = 0) : ∃ P ∈ Y.branches, P.eval j.x = t (U.nodePoint e) := by
  have h1 := (le_rootMultiplicity_iff h.branch.monic.ne_zero).2
    (nodeFactor_map he ▸ Polynomial.map_dvd (x := nodeFactor U e) _ ((chart_factors U).dvd (.inr e)))
  obtain ⟨P, h2, h3⟩ := h.branch.exists_point _ (rootMultiplicity_pos'.1 (two_pos.trans_le h1)).2
  refine ⟨P, by_contra fun hP => ?_, h3⟩
  have := h3 ▸ h.branch.smooth P hP (by simpa [Gluing.canonical, hP] using h2)
  omega

theorem exists_parameter_eq_zero (hP : P ∈ Y.branches) :
    ∃ e, t (U.parameter e) = 0 ∧ P.eval j.x = t (U.nodePoint e) := by
  classical
  obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot h.branch.monic.ne_zero).1
    (one_lt_two.trans_eq (h.branch.node P hP).symm)
  obtain ⟨h3, h4⟩ := (chart_factors U).map (t : U.A →+* k)
  rw [h3] at h1 h2
  obtain ⟨i, hi, h1⟩ := (isRoot_prod ..).1 h1
  have h5 := (IsCoprime.prod_right (t := Finset.univ.erase i) fun l hl => h4 (Finset.ne_of_mem_erase hl).symm).map
    (evalRingHom (P.eval j.x))
  rw [coe_evalRingHom, h1.eq_zero, isCoprime_zero_left] at h5
  rw [← Finset.mul_prod_erase _ _ hi, derivative_mul, IsRoot, eval_add, eval_mul, eval_mul, h1.eq_zero, zero_mul, add_zero,
    h5.mul_left_eq_zero] at h2
  obtain i | e := i
  · simp [Hurwitz.factor] at h2
  have h6 : P.eval j.x = t (U.nodePoint e) := by simpa [Hurwitz.factor, derivative_pow, sub_eq_zero] using h2
  exact ⟨e, by simpa [Hurwitz.factor, h6, (U.index_pos e).ne'] using h1, h6⟩

variable (he : t (U.parameter e) = 0) (hP : P ∈ Y.branches) (hx : P.eval j.x = t (U.nodePoint e))
include he hP hx

theorem smoothing_eq_zero_iff (hc : U.Deforms t δ c) : h.smoothing P c = 0 ↔ δ (U.parameter e) = 0 := by
  rw [h.smoothing_eq_zero_iff hc.isDeformation hP, hx, hc.apply_parameter_eq_zero_iff he]

theorem card_stabilizer : Nat.card (stabilizer G P) = U.index e := by
  obtain ⟨c, hc⟩ := U.exists_deforms (comp_mem_tangent t (parameterField U e))
  obtain ⟨q, p, -, ⟨v, hv⟩, H⟩ := exists_field_at_node U e 0 0 (U.index e) (2 * U.parameter e) (by ring)
  have h0 (w : Series G n U.A) : mapCoeff (0 : Derivation k U.A U.A).toLinearMap.toAddMonoidHom w = 0 := by ext; rfl
  simp only [h0, mul_zero, zero_add] at H
  have hp (w) (hw : w ∈ (U.fibre t).ring) : poly (p.map (t : U.A →+* k)) * deriv w ∈ (U.fibre t).ring := by
    induction hw using ring_induction with
    | add f h _ _ hf hh => simpa [mul_add] using add_mem hf hh
    | smul b f _ hf => simpa using Subalgebra.smul_mem _ hf b
    | base w hw => simpa [he, map_poly, map_deriv] using U.cover.map_mem (t : U.A →+* k) (H w hw)
  let d := (t.toLinearMap ∘ₗ (parameterField U e).toLinearMap).toAddMonoidHom
  obtain ⟨r, hr⟩ : ∃ r, mapCoeff d (poly p : Series G n U.A) = poly r := ⟨_, mapCoeff_poly d p⟩
  have hd (w) (hw : w ∈ U.cover.ring) : mapCoeff d w - c (Series.map (t : U.A →+* k) w) ∈ (U.fibre t).ring := hc.sub_mem w hw
  have := h.smoothing_weight (P := P) (μ := 2) (r := r) hc.isDeformation hp (fun w hw => ?_)
    (by simp [U.smoothing_eq_zero_iff h he hP hx hc])
  · rw [eq_add_of_sub_eq hv, Polynomial.map_add, Polynomial.map_mul, nodeFactor_map he, hx] at this
    simpa [derivative_sq] using this
  induction hw using ring_induction with
  | add f h _ _ hf hh => convert add_mem hf hh using 1; simp only [map_add, mul_add, smul_add]; ring
  | smul b f _ hf => simpa [smul_sub, smul_comm b (2 : k)] using Subalgebra.smul_mem _ hf b
  | base w hw =>
    have h1 : mapCoeff d ((2 * U.parameter e) • mapCoeff (parameterField U e).toLinearMap.toAddMonoidHom w) =
        (2 : k) • mapCoeff d w := by ext; simp [d, two_mul, add_mul, he]
    convert sub_mem (add_mem (hp _ (hd w hw)) (Subalgebra.smul_mem _ (hd w hw) 2)) (hd _ (H w hw)) using 1
    rw [map_add, h1, mapCoeff_mul (t : U.A →+* k) d hc.leibniz, hr]
    simp [he, map_poly, map_deriv, mapCoeff_deriv, smul_sub]; ring

omit he hx in
theorem balanced {γ : G} (hγ : γ • P = P) :
    P.coeff (-1) (γ • P.parameter.1) * (Y.partner P).coeff (-1) (γ • (Y.partner P).parameter.1) = 1 := by
  obtain ⟨e, he, hx⟩ := U.exists_parameter_eq_zero h hP
  obtain ⟨c, hc⟩ := U.exists_deforms (comp_mem_tangent t (parameterField U e))
  have := h.smoothing_smul hc.isDeformation γ P
  rw [← h.admissible.partner_smul, hγ, mul_assoc] at this
  exact (mul_eq_left₀ (by simp [U.smoothing_eq_zero_iff h he hP hx hc])).1 this

end Chart

end MainClauses.AnabelianReciprocity.Forms.Moduli
