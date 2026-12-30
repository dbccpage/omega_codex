import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamiliesDefs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.DomainFamilyAlgebra
open ArtinSoluble ArtinSoluble.L Gal IsLocalRing Topology Filter
open scoped NNReal

section
variable {O A : Type} [CommRing O] [CommRing A]

theorem finite_of_le [CA.IsCNL O] [CA.IsCNL A] [fin : Finite (ResidueField A)] [Algebra O A] [IsLocalHom (algebraMap O A)]
    (h : maximalIdeal A ≤ ((maximalIdeal O).map (algebraMap O A)).radical) : Module.Finite O A := by
  obtain ⟨n, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
  have : Finite (A ⧸ maximalIdeal A) := fin
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal A)) n
  have : IsHausdorff (maximalIdeal O) A := .of_map (J := maximalIdeal A) (map_maximalIdeal_le _)
  choose s e using Ideal.Quotient.mk_surjective (I := maximalIdeal A ^ n)
  have fg := Submodule.fg_span (R := O) (Set.finite_range s)
  refine ⟨CA.eq_top_of_complete (maximalIdeal O) fg ?_ ▸ fg⟩
  try rw [eq_top_iff]
  intro a _
  rw [← add_sub_cancel (s (Ideal.Quotient.mk _ a)) a, Ideal.smul_top_eq_map]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨_, rfl⟩) (le (Ideal.Quotient.eq.1 (e _).symm))

theorem finite_res [IsLocalRing O] [IsLocalRing A] [Finite (ResidueField O)] (f : O →+* A) [IsLocalHom f] (h : f.Finite) : Finite (ResidueField A) := by
  algebraize [f]
  have : IsLocalHom (algebraMap O A) := ‹_›
  exact ResidueField.finite_of_finite (R := O) ‹_›

theorem le_radical [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] {a : A} (a0 : a ≠ 0) (h : ∀ Q : Ideal A, Q.IsPrime → Q ≠ ⊥ → a ∈ Q) {I : Ideal A} (ne : I ≠ ⊥) :
    maximalIdeal A ≤ I.radical := by
  have min {Q I : Ideal A} [Q.IsPrime] (h : Q.height ≤ 1) (ne : I ≠ ⊥) (le : I ≤ Q) : Q ∈ I.minimalPrimes :=
    Ideal.mem_minimalPrimes_of_height_eq le (h.trans (by simpa [Order.one_le_iff_ne_zero, Ideal.height_eq_zero_iff_eq_bot]))
  have fin : {Q : Ideal A | Q.IsPrime ∧ Q.height ≤ 1}.Finite := ((Ideal.finite_minimalPrimes_of_isNoetherianRing A (.span {a})).insert ⊥).subset
    fun Q ⟨q, t⟩ => or_iff_not_imp_left.2 fun n => min t (by simpa) (by simpa using h Q q n)
  obtain ⟨Q, ⟨q, t⟩, le⟩ := (Ideal.subset_union_prime_finite (f := id) (I := maximalIdeal A) fin ⊥ ⊥ fun _ h _ _ => h.1).1 fun x m => by
    obtain ⟨Q, h, -⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem (maximalIdeal A)).2 m)
    exact Set.mem_biUnion (x := Q) ⟨h.1.1, Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ h⟩ (h.1.2 (Ideal.mem_span_singleton_self x))
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun P h => ?_
  have l := (le_maximalIdeal h.2.ne_top).trans le
  exact le.trans ((min t ne (h.1.trans l)).2 h.symm l)

theorem exists_extend {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra O A] [Algebra.IsIntegral O A] (inj : Function.Injective (algebraMap O A)) (f : O →+* Ω) :
    ∃ g : A →+* Ω, ∀ a, g (algebraMap O A a) = f a := by
  have := RingHom.ker_isPrime f
  obtain ⟨Q, -, q, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f) (⊥ : Ideal A) (Ideal.comap_bot_le_of_injective _ inj)
  have : Q.LiesOver (RingHom.ker f) := ⟨e.symm⟩
  let _ := f.kerLift.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (O ⧸ RingHom.ker f) Ω).2 f.kerLift_injective
  have : Algebra.IsIntegral (O ⧸ RingHom.ker f) (A ⧸ Q) := .tower_top O
  have : Module.IsTorsionFree (O ⧸ RingHom.ker f) (A ⧸ Q) := Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
  have : Module.IsTorsionFree (O ⧸ RingHom.ker f) Ω := Module.isTorsionFree_iff_faithfulSMul.2 ‹_›
  have : Algebra.IsAlgebraic (O ⧸ RingHom.ker f) (A ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let g : A ⧸ Q →ₐ[O ⧸ RingHom.ker f] Ω := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun a => g.commutes (Ideal.Quotient.mk _ a)⟩
end

variable {p : ℕ} [hp : Fact p.Prime] {E : PField p} {x : PadicAlgCl p}

theorem norm_algebraMap_padicInt₈ (a : ℤ_[p]) : ‖algebraMap ℤ_[p] (PadicAlgCl p) a‖ = ‖a‖ := PadicAlgCl.norm_extends p a

theorem norm_p : ‖(p : PadicAlgCl p)‖ < 1 := by rw [← map_natCast (algebraMap ℤ_[p] _), norm_algebraMap_padicInt₈]; exact Padic.norm_p_lt_one

theorem integral_iff : IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · let v := NormedField.valuation (K := PadicAlgCl p)
    exact (Valuation.integer.integers v).mem_of_integral
      (h.map_of_comp_eq ((algebraMap ℤ_[p] _).codRestrict v.integer fun a => (norm_algebraMap_padicInt₈ a).trans_le a.2) (.id _) rfl)
  have m := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  obtain ⟨q, e, -, m⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap ℤ_[p] ℚ_[p])
    ((Polynomial.lifts_iff_coeff_lifts (minpoly ℚ_[p] x)).2 fun n => ⟨⟨_, (spectralValue_le_one_iff m).1 h n⟩, rfl⟩) m
  exact ⟨q, m, by rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ_[p], e, minpoly.aeval]⟩

variable (E) in
def zp : ℤ_[p] →+* IntegerSubring₂ E := (algebraMap _ _).codRestrict (IntegerSubring₂ E) fun a : ℤ_[p] => ⟨E.algebraMap_mem a, (norm_algebraMap_padicInt₈ a).trans_le a.2⟩

variable (E) in
theorem integral (h : ‖x‖ ≤ 1) : IsIntegral (IntegerSubring₂ E) x := (integral_iff.2 h).map_of_comp_eq (zp E) (.id _) rfl

variable (E) in
theorem finite_padicInt_integers [FiniteDimensional ℚ_[p] E] : (zp E).Finite := by
  have := IsIntegralClosure.finite ℤ_[p] ℚ_[p] E (integralClosure ℤ_[p] E)
  have i (a : E) : IsIntegral ℤ_[p] a ↔ ‖a.1‖ ≤ 1 := (isIntegral_algHom_iff (E.val.restrictScalars ℤ_[p]) Subtype.val_injective).symm.trans integral_iff
  let f : integralClosure ℤ_[p] E →+* IntegerSubring₂ E := (E.val.toRingHom.comp (Subalgebra.val _).toRingHom).codRestrict (IntegerSubring₂ E) fun a => ⟨a.1.2, (i _).1 a.2⟩
  exact (RingHom.Finite.of_surjective f fun a => ⟨⟨⟨a, a.2.1⟩, (i _).2 a.2.2⟩, rfl⟩).comp (RingHom.finite_algebraMap.2 this)

theorem dvd_iff {a b : IntegerSubring₂ E} : a ∣ b ↔ ‖b.1‖ ≤ ‖a.1‖ := by
  refine ⟨fun ⟨c, e⟩ => by simpa [e] using mul_le_of_le_one_right (norm_nonneg a.1) c.2.2, fun h => ?_⟩
  exact ⟨⟨b / a, div_mem b.2.1 a.2.1, by simpa using div_le_one_of_le₀ h (norm_nonneg _)⟩, Subtype.ext (mul_div_cancel_of_imp' fun z => by simpa [z] using h).symm⟩

theorem not_isUnit {a : IntegerSubring₂ E} : ¬ IsUnit a ↔ ‖a.1‖ < 1 := by simp [isUnit_iff_dvd_one, dvd_iff]

variable (E) in
theorem p_nonunit : ¬ IsUnit (p : IntegerSubring₂ E) := not_isUnit.2 norm_p

instance : ValuationRing (IntegerSubring₂ E) := ValuationRing.iff_dvd_total.2 ⟨fun _ _ => by simp only [dvd_iff, le_total]⟩

instance : IsLocalRing (IntegerSubring₂ E) := ValuationRing.isLocalRing _

instance : IsLocalHom (zp E) := ⟨fun a => not_imp_not.1 fun h => not_isUnit.2 ((norm_algebraMap_padicInt₈ a).trans_lt (PadicInt.not_isUnit_iff.1 h))⟩

variable {T R : Type} [TopologicalSpace T] [CommRing R] {n : ℕ}

theorem isCont_mat {x : T → Mat n R} : IsCont R x ↔ ∀ i k, IsCont R (x · i k) :=
  ⟨fun h i k => (IsCont.apply (h := fun t i k => x t i k) h i).apply k, fun h => IsCont.pi (h := fun t i k => x t i k) fun i => .pi (h i)⟩

theorem isCont_map {R' : Type} [CommRing R'] [IsLocalRing R] [IsLocalRing R'] {x : T → Mat n R} (h : IsCont R x) (f : R →+* R') [IsLocalHom f] :
    IsCont R' fun t => (x t).map f := isCont_mat.2 fun i k => (isCont_mat.1 h i k).localHom f

theorem map_sub_one {R' : Type} [CommRing R'] (f : R →+* R') (m : Mat n R) (i k) : (m.map f - 1 : Mat n R') i k = f ((m - 1) i k) := by simp [Matrix.one_apply]

theorem res_map {R' : Type} [CommRing R'] (f : R →+* R') [IsLocalHom f] {m : Mat n R} (h : IsResiduallyTrivial m) : IsResiduallyTrivial (m.map f) := fun i k => by
  rw [map_sub_one, isUnit_map_iff]; exact h i k

theorem norm_le {m : Mat n (PadicAlgCl p)} (h : ∀ i k, ‖(m - 1) i k‖ < 1) (i k) : ‖m i k‖ ≤ 1 := by
  simpa using (IsUltrametricDist.norm_add_le_max _ ((1 : Mat n _) i k)).trans (max_le (h i k).le (by rw [Matrix.one_apply]; split <;> simp))

theorem isResiduallyTrivial_of_norm_lt_one {m : Mat n (IntegerSubring₂ E)} {m'} (e : m.map Subtype.val = m') (h : ∀ i k, ‖(m' - 1 : Mat n _) i k‖ < 1) : IsResiduallyTrivial m := fun i k =>
  not_isUnit.2 (by subst e; exact (congrArg norm (map_sub_one (IntegerSubring₂ E).subtype m i k)).symm.trans_lt (h i k))

theorem exists_continuous_integral_lift {x : T → Mat n (PadicAlgCl p)} (c : Continuous x) (m : ∀ t i k, x t i k ∈ IntegerSubring₂ E) :
    ∃ r : T → Mat n (IntegerSubring₂ E), IsCont (IntegerSubring₂ E) r ∧ ∀ t, (r t).map Subtype.val = x t := by
  refine ⟨fun t => .of fun i k => ⟨_, m t i k⟩, isCont_mat.2 fun i k => isCont_self_iff.2 fun j t => ?_, fun _ => rfl⟩
  filter_upwards [Metric.tendsto_nhds.1 ((c.matrix_elem i k).tendsto t) ‖(p : PadicAlgCl p) ^ j‖ (norm_pos_iff.2 (by simp [hp.1.ne_zero]))] with s h
  exact Ideal.mem_of_dvd _ (dvd_iff.2 (by simpa [dist_eq_norm] using h.le)) (Ideal.pow_mem_pow ((mem_maximalIdeal _).2 (p_nonunit E)) j)

theorem exists_fld {ι : Type} [Finite ι] (m : ι → Mat n (PadicAlgCl p)) (E : PField p) [FiniteDimensional ℚ_[p] E] :
    ∃ E' ≥ E, FiniteDimensional ℚ_[p] E' ∧ ∀ a i k, m a i k ∈ E' := by
  let s := Set.range fun a : ι × _ × _ => m a.1 a.2.1 a.2.2
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := s) fun _ _ => Algebra.IsIntegral.isIntegral _
  exact ⟨E ⊔ .adjoin _ s, le_sup_left, inferInstance, fun a i k => le_sup_right (a := E) (IntermediateField.subset_adjoin _ s ⟨(a, i, k), rfl⟩)⟩

end ArtinAllFields.EF.EveryFieldAutomorphy.DomainFamilyAlgebra
