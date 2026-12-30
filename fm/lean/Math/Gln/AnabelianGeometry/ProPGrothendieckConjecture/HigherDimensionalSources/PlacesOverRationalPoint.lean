import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.BelyiMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources
open Polynomial IntermediateField
theorem irreducible_minpoly_map_of_conj {R S Ω : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra R S] [Algebra S Ω] [Algebra R Ω]
    [IsScalarTower R S Ω] [FaithfulSMul R Ω] [FaithfulSMul S Ω] [Algebra.IsAlgebraic R Ω] {y : Ω} (h : IsIntegral R y) (H : ∀ γ : Ω ≃ₐ[R] Ω, ∃ τ : Ω →ₐ[S] Ω, τ y = γ y) :
    Irreducible ((minpoly R y).map (algebraMap R S)) := by
  classical
  let := FractionRing.liftAlgebra R Ω
  have : CharZero (FractionRing R) := RingHom.charZero (algebraMap _ Ω)
  have : IsAlgClosure (FractionRing R) Ω := ⟨‹_›, IsFractionRing.comap_isAlgebraic_iff.1 ‹_›⟩
  have m := minpoly.monic (h.tower_top (A := S))
  rw [eq_of_monic_of_dvd_of_natDegree_le m ((minpoly.monic h).map _) (minpoly.isIntegrallyClosed_dvd h.tower_top (by rw [aeval_map_algebraMap, minpoly.aeval])) ?_]
  · exact minpoly.irreducible h.tower_top
  rw [(minpoly.monic h).natDegree_map, ← (minpoly.monic h).natDegree_map (algebraMap R (FractionRing R)), ← minpoly.isIntegrallyClosed_eq_field_fractions' _ h,
    ← card_rootSet_eq_natDegree (K := Ω) (minpoly.irreducible h.tower_top).separable (IsAlgClosed.splits _), ← Set.toFinset_card, ← m.natDegree_map (algebraMap S Ω)]
  refine card_le_degree_of_subset_roots fun z o => (mem_roots (m.map _).ne_zero).2 ?_
  obtain ⟨γ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic y) (aeval_eq_zero_of_mem_rootSet (Set.mem_toFinset.1 o))
  obtain ⟨τ, e⟩ := H (γ.restrictScalars R)
  rw [IsRoot, eval_map_algebraMap, ← show τ y = γ y from e, aeval_algHom_apply, minpoly.aeval, map_zero]
theorem exists_ringEquiv_fixing_inverse_on_constants {T N Ω : Type} [Field T] [CharZero T] [Field N] [Field Ω] [IsAlgClosed Ω] [Algebra T N] [Algebra N Ω] [Algebra T Ω] [IsScalarTower T N Ω] [Algebra.IsAlgebraic N Ω]
    (h : algebraicClosure T N = ⊥) (γ : Ω ≃ₐ[T] Ω) : ∃ s : Ω ≃+* Ω, (∀ z, s (algebraMap N Ω z) = algebraMap N Ω z) ∧ ∀ c : algebraicClosure T Ω, γ (s c) = c := by
  let ε := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom T N Ω)
  have : Algebra.IsAlgebraic (IsScalarTower.toAlgHom T N Ω).fieldRange Ω := ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := N) x).ringHom_of_comp_eq ε (RingHom.id Ω) ε.injective rfl⟩
  obtain ⟨s, e⟩ := restrictToConstants_surjective₂ (IsScalarTower.toAlgHom T N Ω).fieldRange ((algebraicClosure.map_eq_of_algEquiv ε).symm.trans (by rw [h, IntermediateField.map_bot])) γ.symm.algebraicClosure
  exact ⟨s.toRingEquiv, fun z => s.commutes ⟨_, z, rfl⟩, fun c => (congrArg (fun σ => γ (σ c).1) e).trans (γ.apply_symm_apply c)⟩
theorem irreducible_optionEquivLeft_symm_map_iff {σ A B : Type} [CommRing A] [CommRing B] (u : A →+* B) (f : (MvPolynomial σ A)[X]) :
    Irreducible (((MvPolynomial.optionEquivLeft A σ).symm f).map u) ↔ Irreducible (f.map (MvPolynomial.map u)) := by
  obtain ⟨g, rfl⟩ := (MvPolynomial.optionEquivLeft A σ).surjective f
  rw [← MulEquiv.irreducible_iff (MvPolynomial.optionEquivLeft B σ), AlgEquiv.symm_apply_apply]
  exact iff_of_eq (congrArg _ (RingHom.congr_fun (f := (MvPolynomial.optionEquivLeft B σ).toRingEquiv.toRingHom.comp (MvPolynomial.map u)) (g := (mapRingHom (MvPolynomial.map u)).comp (MvPolynomial.optionEquivLeft A σ).toRingEquiv.toRingHom)
    (MvPolynomial.ringHom_ext (by simp [MvPolynomial.optionEquivLeft_C]) (by rintro (_ | i) <;> simp [MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some])) g))
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {W : ValuationSubring Ω} (h : ∀ c, algebraMap E Ω c ∈ W)
include h
theorem aeval_mem_valuationSubring₅ {t : Ω} (m : t ∈ W) (q : E[X]) : aeval t q ∈ W := by
  rw [aeval_eq_sum_range]; exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (h _) (pow_mem m i)
theorem eq_zero_of_valuation_algebraMap_lt_one₂ {c : E} (l : W.valuation (algebraMap E Ω c) < 1) : c = 0 := ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).elim (map_eq_zero _).1 (· (map_inv₀ (algebraMap E Ω) c ▸ h _) |>.elim)
theorem coeffs_eq_zero_of_valuation_sum_pow_lt_one {y : Ω} (m : y ∈ W) {g : E[X]} (i : Irreducible g) (l : W.valuation (aeval y g) < 1) (e : Fin g.natDegree → E) (o : W.valuation (∑ i, algebraMap E Ω (e i) * y ^ i.1) < 1) : e = 0 := by
  classical
  refine injective_ofFn _ (.trans (by_contra fun n => ?_) (map_zero _).symm)
  obtain ⟨a, b, c⟩ := (i.coprime_iff_not_dvd).2 (not_dvd_of_degree_lt n (degree_eq_natDegree i.ne_zero ▸ ofFn_degree_lt e))
  have := W.valuation.map_add_lt (x := aeval y g * aeval y a) (y := aeval y (ofFn _ e) * aeval y b) (by rw [map_mul]; exact mul_lt_one_of_lt_of_le l (W.valuation_le_one ⟨_, aeval_mem_valuationSubring₅ h m a⟩))
    (by rw [map_mul]; exact mul_lt_one_of_lt_of_le (by simpa only [ofFn_eq_sum_monomial, map_sum, aeval_monomial] using o) (W.valuation_le_one ⟨_, aeval_mem_valuationSubring₅ h m b⟩))
  rw [← map_mul, ← map_mul, ← map_add, mul_comm, mul_comm _ b, c, map_one, map_one] at this
  exact this.false
variable {t : Ω} {a : E} (l : W.valuation (t - algebraMap E Ω a) < 1)
include l
theorem coordinate_mem_valuationSubring : t ∈ W := by simpa using add_mem ((W.valuation_le_one_iff _).1 l.le) (h a)
theorem valuation_aeval_sub_eval_lt_one₆ (q : E[X]) : W.valuation (aeval t q - algebraMap E Ω (q.eval a)) < 1 := by
  obtain ⟨r, e⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := q)
  rw [← aeval_C t, ← map_sub, e, map_mul, map_mul, map_sub, aeval_X, aeval_C]
  exact mul_lt_one_of_lt_of_le l (W.valuation_le_one ⟨_, aeval_mem_valuationSubring₅ h (coordinate_mem_valuationSubring h l) r⟩)
theorem valuation_aeval_lt_one_iff (q : E[X]) : W.valuation (aeval t q) < 1 ↔ q.eval a = 0 :=
  ⟨fun o => eq_zero_of_valuation_algebraMap_lt_one₂ h (by simpa using W.valuation.map_sub_lt o (valuation_aeval_sub_eval_lt_one₆ h l q)), fun e => by simpa [e] using valuation_aeval_sub_eval_lt_one₆ h l q⟩
variable (n : Transcendental E t)
include n
theorem exists_valuation_sub_algebraMap_lt_one₆ {w} (b : w ∈ E⟮t⟯) (m : w ∈ W) : ∃ c, W.valuation (w - algebraMap E Ω c) < 1 := by
  obtain ⟨y, e⟩ := (RatFunc.algEquivOfTranscendental t n).surjective ⟨w, b⟩
  obtain rfl := (RatFunc.algEquivOfTranscendental_apply t n y).symm.trans (congrArg Subtype.val e)
  have d0 : aeval t y.denom ≠ 0 := fun z => n ⟨_, y.denom_ne_zero, z⟩
  have d : y.denom.eval a ≠ 0 := fun o => not_isUnit_X_sub_C a (y.isCoprime_num_denom.isUnit_of_dvd' (dvd_iff_isRoot.2 ((valuation_aeval_lt_one_iff h l _).1 (by
    rw [← mul_div_cancel₀ (aeval t y.num) d0, map_mul]; exact mul_lt_one_of_lt_of_le ((valuation_aeval_lt_one_iff h l _).2 o) (W.valuation_le_one ⟨_, m⟩)))) (dvd_iff_isRoot.2 o))
  refine ⟨y.num.eval a / y.denom.eval a, ?_⟩
  rw [div_sub' d0, map_div₀, ((W.valuation_le_one_iff _).2 (aeval_mem_valuationSubring₅ h (coordinate_mem_valuationSubring h l) _)).eq_of_not_lt (mt (valuation_aeval_lt_one_iff h l y.denom).1 d), div_one, ← aeval_C t, ← map_mul, ← map_sub, valuation_aeval_lt_one_iff h l]
  simp [mul_div_cancel₀ _ d]
variable {ι : Type} [Fintype ι] {z c : ι → Ω} (m : ∀ i, z i ∈ W) (d : ∀ e : ι → E, W.valuation (∑ i, algebraMap E Ω (e i) * z i) < 1 → e = 0) (b : ∀ i, c i ∈ E⟮t⟯)
include m d b
theorem sum_mul_mem_valuationSubring_iff : ∑ i, c i * z i ∈ W ↔ ∀ i, c i ∈ W := ⟨fun o i => by
  obtain ⟨j, -, w⟩ := Finset.univ.exists_max_image (fun j => W.valuation (c j)) ⟨i, Finset.mem_univ i⟩
  refine (W.valuation_le_one_iff _).1 ((w i (Finset.mem_univ i)).trans (not_lt.1 fun q => ?_))
  have c0 := zero_lt_one.trans q
  choose e v using fun i => exists_valuation_sub_algebraMap_lt_one₆ h l n (div_mem (b i) (b j)) ((W.valuation_le_one_iff _).1 (by rw [map_div₀, div_le_one₀ c0]; exact w i (Finset.mem_univ i)))
  have := v j
  rw [d e (by
    rw [show ∑ i, algebraMap E Ω (e i) * z i = (∑ i, c i * z i) / c j - ∑ i, (c i / c j - algebraMap E Ω (e i)) * z i by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
    exact W.valuation.map_sub_lt (by rw [map_div₀, div_lt_one₀ c0]; exact (W.valuation_le_one ⟨_, o⟩).trans_lt q) (W.valuation.map_sum_lt one_ne_zero fun i _ => by
      rw [map_mul]; exact mul_lt_one_of_lt_of_le (v i) (W.valuation_le_one ⟨_, m i⟩))), div_self (by simpa using c0.ne')] at this
  simp at this, fun o => sum_mem fun i _ => mul_mem (o i) (m i)⟩
theorem coeff_eq_zero_of_sum_mul_eq_zero (o : ∑ i, c i * z i = 0) (i) : c i = 0 := by_contra fun q => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).elim (fun e => n (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)) (· (by
  simpa [q] using (sum_mul_mem_valuationSubring_iff h l n m d (c := fun j => (t - algebraMap E Ω a)⁻¹ / c i * c j) fun j => mul_mem (div_mem (inv_mem (sub_mem (mem_adjoin_simple_self E t) (IntermediateField.algebraMap_mem _ a))) (b i)) (b j)).1
    (by simp only [mul_assoc, ← Finset.mul_sum, o, mul_zero, zero_mem]) i))
end ProPGrothendieck.HigherDimensionalSources
