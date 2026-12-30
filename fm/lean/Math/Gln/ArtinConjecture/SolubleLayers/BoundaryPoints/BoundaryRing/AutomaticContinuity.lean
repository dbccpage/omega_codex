import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Points
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscSeries
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main

noncomputable section

namespace ArtinSoluble.D.BoundaryPointRing

open Filter Topology P P.Disc IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime] {O R A C σ ι : Type} [CommRing O] [Algebra O (PadicAlgCl p)] [CommRing R] [Algebra O R]
  [CommRing A] [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [Fintype σ]

variable (p O) in
class IsInt : Prop where
  inj : Function.Injective (algebraMap O (PadicAlgCl p))
  range : ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
    Set.range (algebraMap O (PadicAlgCl p)) = {a | a ∈ E ∧ ‖a‖ ≤ 1}

theorem integral_of_norm_le (j : A →+* PadicAlgCl p) (hj : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap _ _ a ∈ Set.range j)
    {c : PadicAlgCl p} (h : ‖c‖ ≤ 1) : j.IsIntegralElem c := by
  have m := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) c)
  obtain ⟨Q, e, -, hQ⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := j) ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
    rw [Polynomial.coeff_map]; exact hj _ ((spectralValue_le_one_iff m).1 h n)) (m.map (algebraMap _ _))
  exact ⟨Q, hQ, by rw [← Polynomial.eval_map, e]; simp⟩

theorem hasSum_of_bdd (ψ : MvPowerSeries σ A →+ C) {M : ℝ} (hM : ∀ a, ‖ψ a‖ ≤ M) {χ : Chars p σ}
    (h : ∀ a s, ψ (a * .X s) = ψ a * algebraMap _ C (coord χ s)) (a : MvPowerSeries σ A) :
    HasSum (fun m => ψ (.C (a.coeff m)) * mon C χ m) (ψ a) := by
  classical
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  have h1 (a s) (n : ℕ) : ψ (a * .X s ^ n) = ψ a * algebraMap _ C (coord χ s) ^ n := by
    induction n <;> simp [pow_succ, ← mul_assoc, *]
  have h2 (c m) : ψ (.C c) * mon C χ m = ψ (.monomial m c) := by
    rw [MvPowerSeries.monomial_eq', Finsupp.prod_pow, mon]
    induction (Finset.univ : Finset σ) using Finset.induction with
    | empty => simp
    | insert s u hs ih => simp only [Finset.prod_insert hs, mul_comm (_ ^ m s), ← mul_assoc, h1, ih]
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  obtain ⟨q, hq⟩ := (eventually_all.2 fun s => ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (coord_lt χ s)).const_mul M).eventually_le_const ((mul_zero M).trans_lt hε)).exists
  refine (eventually_ge_atTop (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => q))).mono fun u hu => ?_
  have := (CA.mem_span_X_pow q .univ (a - ∑ m ∈ u, .monomial m (a.coeff m))).2 fun d hd => by
    have : d ∈ u := hu (Finset.mem_Iic.2 fun s => (hd s (by simp)).le)
    simp [MvPowerSeries.coeff_monomial, this]
  rw [Finset.coe_univ, Set.image_univ] at this
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 this
  simp only [h2]
  rw [mem_closedBall_iff_norm', ← map_sum, ← map_sub, ← hc, map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun s _ => by
    rw [h1]; exact (norm_mul_le_of_le (hM _) (by simp)).trans (hq s)

theorem eq_ev (ψ : MvPowerSeries σ A →+* C) (hM : ∀ a, ‖ψ a‖ ≤ 1) {χ : Chars p σ} {j : A →+* C} (hj : ∀ a, ψ (.C a) = j a)
    (h : ∀ s, ψ (.X s) = algebraMap _ C (coord χ s)) (a : MvPowerSeries σ A) : ψ a = ev (a.map j) χ := by
  simpa [ev_eq, hj] using (hasSum_of_bdd ψ.toAddMonoidHom hM (χ := χ) (by simp [h]) a).tsum_eq.symm

theorem exists_pow {χ : Chars p σ} (h : IsOfFinOrder χ) : ∃ n : ℕ, ∀ g, χ g ^ p ^ n = 1 := by
  obtain ⟨N, N0, h⟩ := h.exists_pow_eq_one
  obtain ⟨n, u, e⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := (N : ℤ_[p])) (by simpa using N0.ne') PadicInt.irreducible_p
  refine ⟨n, fun g => ?_⟩
  have : g ^ p ^ n = Multiplicative.ofAdd (u.1 • g.toAdd) ^ N :=
    Multiplicative.toAdd.injective (funext fun s => by simp [← e]; ring)
  rw [← map_pow, this, map_pow, ← ContinuousMonoidHom.pow_apply, h]; rfl

theorem exists_eval (x : R →+* PadicAlgCl p) {χ : Chars p σ} (h : IsOfFinOrder χ) :
    ∃ f : Iwasawa R (Multiplicative (σ → ℤ_[p])) →+* PadicAlgCl p, (∀ a, f (algebraMap R _ a) = x a) ∧ ∀ g, f (Iwasawa.of R g) = χ g := by
  obtain ⟨n, hn⟩ := exists_pow h
  exact ⟨Iwasawa.eval x ⊥ χ.toMonoidHom fun _ => ⟨⟨_, IsFiniteZpModule.isOpen_range_pow (p := p) _ n⟩, by rintro _ ⟨g, rfl⟩; simp [hn]⟩,
    by simp, by simp⟩

variable [hO : IsInt p O]

namespace IsInt

theorem norm_le (a : O) : ‖algebraMap O (PadicAlgCl p) a‖ ≤ 1 := let ⟨_, _, e⟩ := hO.range; (e.le ⟨a, rfl⟩).2

theorem dvd {a b : O} (h : ‖algebraMap O (PadicAlgCl p) b‖ ≤ ‖algebraMap O (PadicAlgCl p) a‖) : a ∣ b := by
  obtain ⟨E, -, e⟩ := hO.range
  obtain ⟨c, hc⟩ := e.ge ⟨div_mem (e.le ⟨b, rfl⟩).1 (e.le ⟨a, rfl⟩).1, (norm_div _ _).trans_le (div_le_one_of_le₀ h (norm_nonneg _))⟩
  exact ⟨c, hO.inj (by rw [map_mul, hc, mul_div_cancel_of_imp' fun z => by simpa [z] using h])⟩

theorem norm_unit {a : O} (h : IsUnit a) : 1 ≤ ‖algebraMap O (PadicAlgCl p) a‖ := by
  obtain ⟨b, e⟩ := h.exists_right_inv
  simpa only [← map_mul, e, map_one, norm_one, mul_one] using
    norm_mul_le_of_le (le_refl ‖algebraMap O (PadicAlgCl p) a‖) (hO.norm_le b)

theorem integral {c : PadicAlgCl p} (h : ‖c‖ ≤ 1) : IsIntegral O c :=
  let ⟨E, _, e⟩ := hO.range
  integral_of_norm_le _ (fun a ha => e.ge ⟨E.algebraMap_mem a, (norm_algebraMap' _ _).trans_le ha⟩) h

include hO in
theorem isPrincipalIdealRing_of_noetherian [IsDomain O] [IsNoetherianRing O] : IsPrincipalIdealRing O :=
  have : ValuationRing O := ValuationRing.iff_dvd_total.2 ⟨fun _ _ => (le_total _ _).imp hO.dvd hO.dvd⟩
  inferInstance

theorem fixed {c : PadicAlgCl p} (h : ‖c‖ ≤ 1) (k : ∀ g : PadicAlgCl p ≃ₐ[O] PadicAlgCl p, g c = c) :
    ∃ a, algebraMap O _ a = c := by
  obtain ⟨E, -, e⟩ := hO.range
  obtain ⟨c, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) c).2 fun g =>
    k { g with commutes' := fun a => g.commutes ⟨_, (e.le ⟨a, rfl⟩).1⟩ }
  exact e.ge ⟨c.2, h⟩

end IsInt

variable [CA.IsCNL O] [IsDomain O] [CA.IsCNL R] [aug : Nonempty (R →ₐ[O] O)] (x : R →ₐ[O] PadicAlgCl p)

theorem pt_norm_lt {a : R} (ha : a ∈ maximalIdeal R) : ‖x a‖ < 1 := by
  refine not_le.1 fun h => ?_
  obtain ⟨Q, hQ, e⟩ := hO.integral (c := (x a)⁻¹) ((norm_inv _).trans_le (inv_le_one_of_one_le₀ h))
  have := invertibleOfNonzero (inv_ne_zero (norm_pos_iff.1 (one_pos.trans_le h)))
  rw [← Polynomial.eval₂_reverse_eq_zero_iff, invOf_eq_inv, inv_inv, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply] at e
  refine (IsUnit.map x (.of_map (residue R) _ ?_)).ne_zero e
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, (residue_eq_zero_iff _).2 ha]
  simp [hQ]

variable (O) in
theorem exists_sub_mem (a : R) : ∃ o, a - algebraMap O R o ∈ maximalIdeal R :=
  let ⟨ε⟩ := aug; ⟨ε a, fun h => by simpa using h.map ε⟩

theorem pt_norm_le (a : R) : ‖x a‖ ≤ 1 := by
  obtain ⟨o, h⟩ := exists_sub_mem O a
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (pt_norm_lt x h).le (hO.norm_le o))

theorem pt_le_radical {I : Ideal R} (hI : RingHom.ker x ≤ I.radical) (h : (p : R) ∈ I.radical) : maximalIdeal R ≤ I.radical := by
  have := hO.isPrincipalIdealRing_of_noetherian
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun Q ⟨le, hQ⟩ => ?_
  have le := hQ.radical_le_iff.2 le
  have : Algebra.IsIntegral O (R ⧸ Q) := ⟨(Ideal.Quotient.mkₐ_surjective O Q).forall.2 fun a => by
    obtain ⟨P, hP, e⟩ := hO.integral (pt_norm_le x a)
    refine ⟨P, hP, ?_⟩
    rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply] at e ⊢
    exact Ideal.Quotient.eq_zero_iff_mem.2 (le (hI e))⟩
  exact (eq_maximalIdeal ((Ideal.bot_quotient_isMaximal_iff Q).1 (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := O) _
    (Ideal.IsPrime.isMaximal inferInstance ((Submodule.ne_bot_iff _).2 ⟨p, by simpa using Ideal.Quotient.eq_zero_iff_mem.2 (le h),
      ne_zero_of_map (f := algebraMap O (PadicAlgCl p)) (by simp [hp.out.ne_zero])⟩))))).ge

theorem pt_finite [Nontrivial A] (f : R →+* A) (hf : RingHom.ker x ≤ (RingHom.ker f).radical) :
    ∃ (n : ℕ) (e : Fin n → R), ∀ a, ∃ c : Fin n → O, f (∑ i, c i • e i) = f a := by
  have : Nontrivial (R ⧸ RingHom.ker f) := f.kerLift.domain_nontrivial
  have hq := Ideal.Quotient.mk_surjective (I := RingHom.ker f)
  have : IsLocalRing (R ⧸ RingHom.ker f) := .of_surjective' _ hq
  have := hq.isLocalHom
  have ⟨ε⟩ := aug
  have : IsLocalHom (algebraMap O R) := ⟨fun _ h => by simpa using h.map ε⟩
  let g := (Ideal.Quotient.mk (RingHom.ker f)).comp (algebraMap O R)
  have : Module.Finite O (R ⧸ RingHom.ker f) := by
    refine RingHom.finite_algebraMap.1 (CA.finite_of_radical (maximalIdeal _) g (le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2
      (Ideal.map_le_iff_le_comap.2 (map_nonunit g))) (hq.forall.2 fun a ha => ?_)) ((residue_surjective.comp hq).forall.2 fun a => ?_))
    · rw [← Ideal.mem_comap, Ideal.comap_radical]
      refine pt_le_radical x (hf.trans (Ideal.radical_mono (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)))) (Ideal.le_radical ?_)
        fun h => ha (h.map _)
      simpa using Ideal.mem_map_of_mem g (show (p : O) ∈ maximalIdeal O from fun h =>
        (norm_p_lt (p := p)).not_ge (by simpa using hO.norm_unit h))
    · obtain ⟨w, hw⟩ := exists_sub_mem O a
      exact ⟨w, (Ideal.Quotient.eq.2 (map_nonunit (Ideal.Quotient.mk (RingHom.ker f)) _ hw)).symm⟩
  obtain ⟨n, e, he⟩ := Module.Finite.exists_fin (R := O) (M := R ⧸ RingHom.ker f)
  obtain ⟨e, rfl⟩ := hq.comp_left e
  refine ⟨n, e, fun a => ((Submodule.mem_span_range_iff_exists_fun O).1 (he.ge (Submodule.mem_top (x := Ideal.Quotient.mk _ a)))).imp
    fun c hc => ?_⟩
  rw [← f.kerLift_mk, map_sum]
  exact congrArg f.kerLift hc

variable (p O) in
structure Lin (y : R → C) : Prop where
  add : ∀ a b, y (a + b) = y a + y b
  smul : ∀ (o : O) a, y (o • a) = algebraMap O (PadicAlgCl p) o • y a
  bdd : ∃ M, ∀ a, ‖y a‖ ≤ M
  cont : ∀ r > 0, ∃ n : ℕ, ∀ a ∈ maximalIdeal R ^ n, ‖y a‖ ≤ r

theorem lin_jet [Algebra (PadicAlgCl p) A] [IsLocalRing A] [Module.Finite (PadicAlgCl p) A] (r : A →ₐ[PadicAlgCl p] PadicAlgCl p)
    (f : R →+* A) (hf : ∀ o : O, f (algebraMap _ _ o) = algebraMap (PadicAlgCl p) A (algebraMap _ _ o))
    (l : A →ₗ[PadicAlgCl p] C) : Lin p O fun a => l (f a) := by
  let x : R →ₐ[O] PadicAlgCl p := ⟨r.toRingHom.comp f, by simp [hf]⟩
  have : IsArtinianRing A := .of_finite (PadicAlgCl p) A
  have le : RingHom.ker x ≤ (RingHom.ker f).radical := fun a ha =>
    let ⟨n, h⟩ := Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal (x := f a).2 fun h => (h.map r).ne_zero ha
    ⟨n, by simpa using h⟩
  have sm (o : O) (a) : l (f (o • a)) = algebraMap O (PadicAlgCl p) o • l (f a) := by
    rw [Algebra.smul_def, map_mul, hf, ← Algebra.smul_def, map_smul]
  obtain ⟨M, hM⟩ : ∃ M, ∀ a, ‖l (f a)‖ ≤ M := by
    obtain ⟨n, e, he⟩ := pt_finite x f le
    refine ⟨∑ i, ‖l (f (e i))‖, fun a => ?_⟩
    obtain ⟨c, hc⟩ := he a
    rw [← hc, map_sum, map_sum]
    exact norm_sum_le_of_le _ fun i _ => by rw [sm, norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hO.norm_le _)
  refine ⟨by simp, sm, ⟨M, hM⟩, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt' p C)).mul_const M).eventually_le_const
    ((zero_mul M).trans_lt hε)).exists
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := .span {(p : R) ^ k} ⊔ RingHom.ker f)
    (pt_le_radical x (le.trans (Ideal.radical_mono le_sup_right)) ⟨k, Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)⟩)
    (IsNoetherian.noetherian _)
  refine ⟨n, fun a ha => ?_⟩
  obtain ⟨c, b, hb, rfl⟩ := Ideal.mem_span_singleton_sup.1 (hn ha)
  rw [map_add, RingHom.mem_ker.1 hb, add_zero, ← Nat.cast_pow, ← nsmul_eq_mul', map_nsmul, map_nsmul, nsmul_eq_mul]
  exact (norm_mul_le_of_le (by simp) (hM c)).trans hk

variable (C) in
theorem lin_pt : Lin p O fun a => algebraMap _ C (x a) := lin_jet (.id _ _) x.toRingHom x.commutes (Algebra.linearMap _ C)

def IsNull (e : ι → R) : Prop := ∀ n : ℕ, ∀ᶠ i in cofinite, e i ∈ maximalIdeal R ^ n

theorem Lin.tendsto {y : R → C} (h : Lin p O y) {e : ι → R} (he : IsNull e) : Tendsto (fun i => y (e i)) cofinite (𝓝 0) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun r hr =>
    let ⟨n, h⟩ := h.cont r hr; (he n).mono fun _ k => mem_closedBall_zero_iff.2 (h _ k)

theorem Lin.summable [CompleteSpace C] {y : R → C} (h : Lin p O y) {e : ι → R} (he : IsNull e) {c : ι → C} {M : ℝ}
    (hc : ∀ i, ‖c i‖ ≤ M) : Summable fun i => y (e i) * c i :=
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ((h.tendsto he).zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨M, hc⟩))

theorem pt_padic (j : ℤ_[p] →+* R) (a : ℤ_[p]) : x (j a) = algebraMap ℚ_[p] _ (a : ℚ_[p]) := by
  have : Continuous (x.toRingHom.comp j) := AddMonoidHomClass.continuous_of_bound _ 1 fun a => by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h PadicInt.irreducible_p
    rw [map_mul]
    exact norm_mul_le_of_le (pt_norm_le x _) (by simp [Disc.norm_p])
  exact congr_fun (PadicInt.denseRange_natCast.equalizer (h := fun a : ℤ_[p] => algebraMap ℚ_[p] _ (a : ℚ_[p])) this (by fun_prop)
    (funext fun n => by simp)) a

theorem pt_gen : ∃ (n : ℕ) (t : Fin n → PadicAlgCl p), (∀ i, ‖t i‖ ≤ 1) ∧ ∀ a, ∃ c : Fin n → ℤ_[p], ∑ i, c i • t i = x a := by
  obtain ⟨E, _, hE⟩ : ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧ ∀ a, x a ∈ E := by
    obtain ⟨E, _, hE⟩ := hO.range
    obtain ⟨n, e, he⟩ := pt_finite x x.toRingHom Ideal.le_radical
    have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := Set.range (x ∘ e)) fun _ _ => Algebra.IsIntegral.isIntegral _
    refine ⟨E ⊔ .adjoin _ (Set.range (x ∘ e)), inferInstance, fun a => ?_⟩
    obtain ⟨c, hc : x _ = x _⟩ := he a
    simp only [← hc, map_sum, Algebra.smul_def, map_mul, x.commutes]
    exact sum_mem fun i _ => mul_mem (SetLike.le_def.1 le_sup_left (hE.le ⟨_, rfl⟩).1)
      (SetLike.le_def.1 le_sup_right (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩))
  have := IsIntegralClosure.finite ℤ_[p] ℚ_[p] E (integralClosure ℤ_[p] E)
  obtain ⟨n, t, ht⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := integralClosure ℤ_[p] E)
  let v := E.val.restrictScalars ℤ_[p]
  refine ⟨n, fun i => v (t i), fun i => ?_, fun a => ?_⟩
  · obtain ⟨Q, h1, h2⟩ := IsIntegral.map v (t i).2
    exact norm_root_le (h1.map (algebraMap _ _)) zero_le_one (fun i _ => by
      rw [Polynomial.coeff_map, one_pow]; exact (norm_algebraMap' _ (Q.coeff i : ℚ_[p])).trans_le (Q.coeff i).2) (by rwa [Polynomial.eval_map])
  have int : IsIntegral ℤ_[p] (⟨x a, hE a⟩ : E) := (isIntegral_algHom_iff v Subtype.val_injective).1
    (integral_of_norm_le _ (fun a h => ⟨⟨a, h⟩, rfl⟩) (pt_norm_le x a))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (ht.ge (Submodule.mem_top (x := ⟨_, int⟩)))
  have hc := congrArg (v.comp (Subalgebra.val _)) hc
  simp only [map_sum, map_smul] at hc
  exact ⟨c, hc⟩

variable [DecidableEq σ] [PComplete p R]

def ser : Iwasawa R (Multiplicative (σ → ℤ_[p])) ≃ₐ[R] MvPowerSeries σ R := Iwasawa.coords R (.refl _)

theorem hasSum_jet [Algebra (PadicAlgCl p) A] [IsLocalRing A] [Module.Finite (PadicAlgCl p) A] (r : A →ₐ[PadicAlgCl p] PadicAlgCl p)
    (f : Iwasawa R (Multiplicative (σ → ℤ_[p])) →+* A) {χ : Chars p σ}
    (hf : ∀ o : O, f (algebraMap R _ (algebraMap _ _ o)) = algebraMap (PadicAlgCl p) A (algebraMap _ _ o))
    (hχ : ∀ g, f (Iwasawa.of R g) = algebraMap (PadicAlgCl p) A (χ g)) (l : A →ₗ[PadicAlgCl p] C) (b) :
    HasSum (fun m => l (f (algebraMap R _ ((ser b).coeff m))) * mon C χ m) (l (f b)) := by
  have : CA.IsCNL (Iwasawa R (Multiplicative (σ → ℤ_[p]))) := {}
  have : Nonempty (Iwasawa R (Multiplicative (σ → ℤ_[p])) →ₐ[O] O) := aug.map (·.comp ((Iwasawa.aug R _).restrictScalars O))
  obtain ⟨M, hM⟩ := (lin_jet (O := O) r f hf l).bdd
  have hX (s) : f (ser.symm (.X s)) = algebraMap _ A (coord χ s) := by
    have : ser (Iwasawa.of R (.ofAdd (Pi.single s (1 : ℤ_[p])))) = 1 + .X s := Iwasawa.coords_of_basis (.refl _) s
    rw [← sub_eq_of_eq_add' this]
    simp [hχ, coord]
    congr!
  have hC (a : R) : (ser (p := p) (σ := σ)).symm (.C a) = algebraMap R _ a := ser.symm.commutes a
  simpa [hC] using hasSum_of_bdd (.mk' (fun a => l (f (ser.symm a))) (by simp)) (fun _ => hM _) (χ := χ) (fun a s => by
    simp only [AddMonoidHom.mk'_apply, map_mul, hX, ← Algebra.commutes, ← Algebra.smul_def, map_smul]) (ser b)

variable (C) in
abbrev ptC : R →+* C := (algebraMap _ C).comp x.toRingHom

variable (C) in
theorem eval_eq {f : Iwasawa R (Multiplicative (σ → ℤ_[p])) →+* PadicAlgCl p} {χ : Chars p σ}
    (hf : ∀ a, f (algebraMap R _ a) = x a) (hχ : ∀ g, f (Iwasawa.of R g) = χ g) (b) :
    algebraMap _ C (f b) = ev ((ser b).map (ptC C x)) χ := by
  simpa [ev_eq, hf] using (hasSum_jet (O := O) (.id _ _) f (by simp [hf]) hχ (Algebra.linearMap _ C) b).tsum_eq.symm

end ArtinSoluble.D.BoundaryPointRing
