import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rescaling.GaussSmallDiscPolynomials

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Rescale

open Filter MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing.L

section away

variable {A : Type} [CommRing A] {R S : Subring A} {f : A}

def away (R : Subring A) : Subring A where
  carrier := {f | ∃ k : ℕ, 2 ^ k * f ∈ R}
  mul_mem' := by
    rintro f f' ⟨k, h⟩ ⟨k', h'⟩
    exact ⟨k + k', by convert mul_mem h h' using 1; ring⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f f' ⟨k, h⟩ ⟨k', h'⟩
    have two := pow_mem (ofNat_mem R 2)
    exact ⟨k + k', by convert add_mem (mul_mem (two k') h) (mul_mem (two k) h') using 1; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨k, h⟩ => ⟨k, by simpa using h⟩

theorem le_away : R ≤ away R := fun _ h => ⟨0, by simpa using h⟩

theorem away_mono (h : R ≤ S) : away R ≤ away S := fun _ ⟨k, hk⟩ => ⟨k, h hk⟩

theorem away_le (h : R ≤ S) {u : A} (hu : u ∈ S) (one : u * 2 = 1) : away R ≤ S := fun _ ⟨k, hk⟩ => by
  simpa only [← mul_assoc, ← mul_pow, one, one_pow, one_mul] using mul_mem (pow_mem hu k) (h hk)

theorem pow_mul_mem_of_le {k m : ℕ} (h : 2 ^ k * f ∈ R) (le : k ≤ m) : 2 ^ m * f ∈ R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [pow_add, mul_assoc]
  exact mul_mem (pow_mem (ofNat_mem R 2) r) h

theorem eventually_pow_mul_mem (h : f ∈ away R) : ∀ᶠ k : ℕ in atTop, 2 ^ k * f ∈ R :=
  h.elim fun k hk => (eventually_ge_atTop k).mono fun _ => pow_mul_mem_of_le hk

end away

variable {ι : ℂ →+* ℂ_[2]} {K : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K n g}

theorem localizedIntegers_le_integers {b : ℕ} (hb : Odd b) : IntegersAwayFrom₂ K b ≤ W ι := by
  refine Subring.closure_le.2 (Set.insert_subset (mem_W.2 ?_) fun _ h => integers_le_valuationSubring (mem_localizedIntegers_one_iff.2 h))
  rw [map_inv₀, map_natCast, norm_inv, ← map_natCast (algebraMap ℚ_[2] ℂ_[2]), norm_algebraMap',
    Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_two_left.2 hb), inv_one]

theorem pow_div_factorial_mem (m : ℕ) : (2 ^ m / m.factorial : ℂ) ∈ W ι := by
  obtain ⟨k, b, hb, e⟩ := Nat.exists_eq_two_pow_mul_odd m.factorial_ne_zero
  refine pow_mul_mem_of_le (k := k) (f := (m.factorial : ℂ)⁻¹) ?_
    (((padicValNat_dvd_iff_le m.factorial_ne_zero).1 ⟨b, e⟩).trans (padicValNat_factorial_le 2 m))
  convert localizedIntegers_le_integers (ι := ι) (K := ⊥) hb (Subring.subset_closure (.inl rfl)) using 1
  rw [e]
  push_cast
  field_simp

theorem aeval_mem_integers {S : Subring ℂ} (hS : S ≤ W ι) {x : Fin n → ℂ} (hx : ∀ i, x i ∈ W ι)
    (Q : MvPolynomial (Fin n) S) : MvPolynomial.aeval x Q ∈ W ι :=
  MvPolynomial.eval₂_mem (fun μ _ => hS (Q.coeff μ).2) hx

theorem norm_aeval_sub_lt {S : Subring ℂ} (hS : S ≤ W ι) {x x' : Fin n → ℂ} (hx : ∀ i, ‖ι (x i)‖ < 1)
    (hx' : ∀ i, ‖ι (x' i)‖ < 1) (Q : MvPolynomial (Fin n) S) :
    ‖ι (MvPolynomial.aeval x Q) - ι (MvPolynomial.aeval x' Q)‖ < 1 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    simp only [map_add, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hP hQ)
  | mul_X P i _ =>
    have small {x : Fin n → ℂ} (hx : ∀ i, ‖ι (x i)‖ < 1) : ‖ι (MvPolynomial.aeval x (P * .X i))‖ < 1 := by
      rw [map_mul, map_mul, norm_mul, MvPolynomial.aeval_X]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (aeval_mem_integers hS (fun i => (hx i).le) P)).trans_lt (hx i)
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (small hx) ((norm_neg _).trans_lt (small hx')))

theorem norm_aeval_eq_one {S : Subring ℂ} (hS : S ≤ W ι) {x x' : Fin n → ℂ} (hx : ∀ i, ‖ι (x i)‖ < 1)
    (hx' : ∀ i, ‖ι (x' i)‖ < 1) {Q : MvPolynomial (Fin n) S} (h : ‖ι (MvPolynomial.aeval x' Q)‖ = 1) :
    ‖ι (MvPolynomial.aeval x Q)‖ = 1 := by
  have lt := (norm_aeval_sub_lt hS hx hx' Q).trans_eq h.symm
  rw [← h, ← max_eq_right lt.le, ← IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne, sub_add_cancel]

theorem const_mem_regularFunctions_of_mem_localizedIntegers {c : ℂ} (hc : c ∈ IntegersAwayFrom₂ K Φ.b) : cst Φ c ∈ RegK Φ K :=
  (Subring.closure_le (t := (RegK Φ K).comap (cst Φ))).2
    (Set.insert_subset bi_mem fun _ h => pol_le (cst_pol (mem_localizedIntegers_one_iff.2 h))) hc

theorem aeval_mem_regularFunctions (Q : MvPolynomial (Fin n) (IntegersAwayFrom₂ K Φ.b)) :
    (fun τ : Φ.T => MvPolynomial.aeval (Φ.y τ) Q) ∈ RegK Φ K :=
  mem_eq (MvPolynomial.eval₂_mem (f := (cst Φ).comp (IntegersAwayFrom₂ K Φ.b).subtype) (p := Q)
    (fun μ _ => const_mem_regularFunctions_of_mem_localizedIntegers (Q.coeff μ).2) twistedConjugate_mem) fun τ => (evalHom_coordinate_apply_eq_aeval Q τ).symm

theorem regularFunctions_apply_mem_integers (hb : Odd Φ.b) {A : Polynomial (MvPolynomial (Fin n) (IntegersAwayFrom₂ K Φ.b))} (monic : A.Monic)
    {τ : Φ.T} (root : A.eval₂ (MvPolynomial.aeval (Φ.y τ)).toRingHom (Φ.a τ) = 0) (hy : ∀ i, Φ.y τ i ∈ W ι)
    (hd : ‖ι (MvPolynomial.aeval (Φ.y τ) Φ.d)‖ = 1) {f : BaseFunction Φ} (hf : f ∈ RegK Φ K) : f τ ∈ W ι := by
  refine regK_le ((W ι).comap (Pi.evalRingHom _ τ)) (fun _ h => localizedIntegers_le_integers hb h) hy ?_ ?_ hf
  · have integral : IsIntegral (W ι) (Φ.a τ) :=
      ⟨A.map ((MvPolynomial.aeval (Φ.y τ)).toRingHom.codRestrict (W ι)
        (aeval_mem_integers (localizedIntegers_le_integers hb) hy)), monic.map _, by rwa [Polynomial.eval₂_map]⟩
    exact int_norm ι (fun r : W ι => r.2) integral
  · change ‖ι (MvPolynomial.aeval (Φ.y τ) Φ.d)⁻¹‖ ≤ 1
    rw [map_inv₀, norm_inv, hd, inv_one]

open NumberField in
variable (ι K) in
theorem exists_only_place [FiniteDimensional ℚ K] : ∃ X : Set ℂ, X.Finite ∧ (∀ x ∈ X, x ∈ K ∧ x ∈ W ι) ∧
    ∀ O : Subring ℂ, IntegersAwayFrom₂ K 1 ≤ O → X ⊆ O → ∀ c ∈ IntegersAwayFrom₂ K 1, ‖ι c‖ < 1 → ∃ k : ℕ, c ^ k / 2 ∈ O := by
  have : NumberField K := {}
  let j : 𝓞 K →+* ℂ := (algebraMap K ℂ).comp (algebraMap (𝓞 K) K)
  have hj (z) : j z ∈ IntegersAwayFrom₂ K 1 := mem_localizedIntegers_one_iff.2 ⟨(z : K).2, (RingOfIntegers.isIntegral z).map j.toIntAlgHom⟩
  obtain ⟨G, small, span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := 𝓞 K)
    {z | ‖ι (j z)‖ < 1}).1 (IsNoetherian.noetherian _)
  have pos : 0 < ‖ι 2‖ := norm_pos_iff.2 ((map_ne_zero ι).2 two_ne_zero)
  choose k hk using fun z : G => exists_pow_lt_of_lt_one pos (small z.2)
  refine ⟨Set.range fun z : G => j z ^ k z / 2, Set.finite_range _, ?_, fun O le hX c hc lt => ?_⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨div_mem (pow_mem (mem_localizedIntegers_one_iff.1 (hj z)).1 _) (ofNat_mem K 2), ?_⟩
    rw [mem_W, map_div₀, norm_div, map_pow, norm_pow, div_le_one pos]
    exact (hk z).le
  · have radical : Submodule.span (𝓞 K) G ≤
        (Ideal.span {(2 : O)}).radical.comap (j.codRestrict O fun z => le (hj z)) :=
      Submodule.span_le.2 fun z hz => ⟨k ⟨z, hz⟩, Ideal.mem_span_singleton'.2
        ⟨⟨_, hX ⟨⟨z, hz⟩, rfl⟩⟩, Subtype.ext (div_mul_cancel₀ _ two_ne_zero)⟩⟩
    obtain ⟨hK, integral⟩ := mem_localizedIntegers_one_iff.1 hc
    let z : 𝓞 K := ⟨⟨c, hK⟩, (isIntegral_algebraMap_iff (B := ℂ)).1 integral⟩
    obtain ⟨m, hm⟩ := radical (span.le (Submodule.subset_span (show z ∈ _ from lt)))
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 hm
    have eq : q.1 * 2 = c ^ m := congrArg Subtype.val hq
    exact ⟨m, eq_div_of_mul_eq two_ne_zero eq ▸ q.2⟩

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Rescale
