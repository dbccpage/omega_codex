import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part08
open Set Function Filter Topology IntermediateField Polynomial
noncomputable section
namespace ProPGrothendieck.FinitelyGeneratedFields.GaussPlace
section
theorem lf {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω] (V : ValuationSubring Ω) (s : Ω ≃+* Ω) (e : F ≃+* F) (he : ∀ a, s (algebraMap F Ω a) = algebraMap F Ω (e a))
    (i : ∀ a, algebraMap F Ω a ∈ V → V.valuation (s (algebraMap F Ω a) - algebraMap F Ω a) < 1) : ∃ h : Ω ≃ₐ[F] Ω, ∀ x ∈ V, V.valuation (s (h x) - x) < 1 := by
  set A := V.comap (algebraMap F Ω)
  have hV : V.comap (algebraMap F Ω) = A := rfl
  have k : ∀ a, e a ∈ A ↔ a ∈ A := fun a => ⟨fun m => by_contra fun n => by
      have l := (valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V (algebraMap F Ω a⁻¹)).2 (.inr (by rwa [map_inv₀, inv_inv]))
      have := V.valuation.map_add_lt (i _ ((V.valuation_le_one_iff _).1 l.le)) l
      rw [sub_add_cancel, he, valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_inv₀, map_inv₀, inv_inv, inv_eq_zero, map_eq_zero, map_eq_zero] at this
      exact this.elim (fun z => n (z ▸ zero_mem _)) (· m),
    fun m => show algebraMap F Ω _ ∈ V by simpa [he] using add_mem ((V.valuation_le_one_iff _).1 (i a m).le) m⟩
  have st : ∀ (s : Ω ≃+* Ω) (e : F → F), (∀ a, s (algebraMap F Ω a) = algebraMap F Ω (e a)) → (∀ a, e a ∈ A ↔ a ∈ A) → ∀ x ∈ cjB Ω A, s x ∈ cjB Ω A := fun s e he k x m =>
    mem_iInf_valuationSubring_over_iff.2 fun U u => mem_iInf_valuationSubring_over_iff.1 m (U.comap s.toRingHom) (SetLike.ext fun a => (iff_of_eq (congrArg (· ∈ U) (he a))).trans ((SetLike.ext_iff.1 u _).trans (k a)))
  have s1 := st s e he k
  have s2 := st s.symm e.symm (fun a => by rw [s.symm_apply_eq, he, e.apply_symm_apply]) fun a => by rw [← k, e.apply_symm_apply]
  have : IsInvariantSubring (Ω ≃ₐ[F] Ω) (cjB Ω A) := ⟨fun g _ => map_mem_iInf_valuationSubring_over g⟩
  let _ : TopologicalSpace (cjB Ω A) := ⊥
  have : DiscreteTopology (cjB Ω A) := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[F] Ω) (cjB Ω A) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := F) (x : Ω) using 1; exact Set.ext fun g => Subtype.ext_iff
  have : (cjP V hV).IsPrime := Ideal.comap_isPrime _ _
  have : Algebra.IsInvariant (FixedPoints.subring (cjB Ω A) (Ω ≃ₐ[F] Ω)) (cjB Ω A) (Ω ≃ₐ[F] Ω) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  obtain ⟨h, w⟩ := mk_lift (A := FixedPoints.subring (cjB Ω A) (Ω ≃ₐ[F] Ω)) (G := Ω ≃ₐ[F] Ω) (cjP V hV) ⟨⟨fun x => ⟨s x, s1 x x.2⟩, fun x => ⟨s.symm x, s2 x x.2⟩, fun x => Subtype.ext (s.symm_apply_apply x),
    fun x => Subtype.ext (s.apply_symm_apply x)⟩, fun x y => Subtype.ext (map_mul s x.1 y.1), fun x y => Subtype.ext (map_add s x.1 y.1)⟩ fun ⟨b, hb⟩ => (mem_centerIdeal_iff_valuation_lt_one V hV _).2 (by
      obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (b : Ω)).2 fun g => congrArg Subtype.val (hb g)
      show V.valuation (s b.1 - b.1) < 1
      exact ha ▸ i a (ha ▸ mem_iInf_valuationSubring_over_iff.1 b.2 V hV))
  replace w : ∀ b ∈ cjB Ω A, V.valuation (s (h b) - b) < 1 := fun b m => (mem_centerIdeal_iff_valuation_lt_one V hV _).1 (w ⟨b, m⟩)
  refine ⟨h, fun x m => ?_⟩
  obtain ⟨u, a, b, c⟩ := exists_denom_mul_mem_iInf_valuationSubring_over (A := A) V x m
  have u1 := ((V.valuation_le_one_iff _).2 (mem_iInf_valuationSubring_over_iff.1 a V hV)).eq_of_not_lt b
  have u2 : V.valuation (s (h u)) = 1 := by rw [← sub_add_cancel (s (h u)) u, V.valuation.map_add_eq_of_lt_right (u1 ▸ w u a), u1]
  have := V.valuation.map_sub_lt (w _ c) (show V.valuation ((s (h u) - u) * x) < 1 by rw [map_mul]; exact mul_lt_one_of_lt_of_le (w u a) ((V.valuation_le_one_iff _).2 m))
  rwa [show s (h (u * x)) - u * x - (s (h u) - u) * x = s (h u) * (s (h x) - x) by simp only [map_mul]; ring, map_mul, u2, one_mul] at this
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
theorem ga (n : Transcendental k t) (W : ValuationSubring k) : ∃ V : ValuationSubring Ω, ∀ p : k[X], (∀ i, p.coeff i ∈ W) → aeval t p ∈ V ∧ (V.valuation (aeval t p) < 1 ↔ ∀ i, W.valuation (p.coeff i) < 1) := by
  let P := RingHom.ker (mapRingHom (IsLocalRing.residue W))
  have : P.IsPrime := RingHom.ker_isPrime _
  let f : W[X] →+* Ω := (aeval t).toRingHom.comp (mapRingHom W.subtype)
  have fi : Injective f := (transcendental_iff_injective.1 n).comp (map_injective _ Subtype.val_injective)
  have u : ∀ y : P.primeCompl, IsUnit (f y) := fun y => Ne.isUnit fun z => y.2 ((map_eq_zero_iff f fi).1 z ▸ zero_mem P)
  obtain ⟨V, v, l⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime P) u)
  refine ⟨V, fun p m => ?_⟩
  obtain ⟨q, rfl⟩ := (mem_lifts p).1 ((lifts_iff_coeff_lifts (f := W.subtype) p).2 fun i => ⟨⟨_, m i⟩, rfl⟩)
  have e : aeval t (q.map W.subtype) = IsLocalization.lift u (algebraMap _ (Localization.AtPrime P) q) := (IsLocalization.lift_eq u q).symm
  rw [e]
  refine ⟨v _, (V.valuation_lt_one_iff ⟨_, v _⟩).symm.trans ((not_congr (isUnit_map_iff (RingHom.codRestrict _ V.toSubring v) _)).trans ?_)⟩
  rw [IsLocalization.AtPrime.isUnit_to_map_iff _ P, Ideal.mem_primeCompl_iff, not_not, RingHom.mem_ker, Polynomial.ext_iff]
  exact forall_congr' fun i => by rw [coe_mapRingHom, coeff_map, coeff_map, coeff_zero, IsLocalRing.residue_eq_zero_iff, W.valuation_lt_one_iff]; rfl
theorem pv (W : ValuationSubring k) {p : k[X]} (h : p ≠ 0) : ∃ c ≠ 0, ∃ q : k[X], p = C c * q ∧ (∀ i, q.coeff i ∈ W) ∧ ¬ ∀ i, W.valuation (q.coeff i) < 1 := by
  obtain ⟨j, m, w⟩ := p.support.exists_max_image (fun i => W.valuation (p.coeff i)) (support_nonempty.2 h)
  have c := mem_support_iff.1 m
  refine ⟨_, c, C (p.coeff j)⁻¹ * p, by rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ c, C_1, one_mul], fun i => ?_, fun a => by simpa [c] using a j⟩
  rw [← W.valuation_le_one_iff, coeff_C_mul, map_mul, map_inv₀, inv_mul_le_one₀ (zero_lt_iff.2 (by simpa using c))]
  exact (em (p.coeff i = 0)).elim (fun z => by simp [z]) fun z => w i (mem_support_iff.2 z)
theorem gi [CharZero k] [IsAlgClosed Ω] (n : Transcendental k t) [Algebra.IsAlgebraic k⟮t⟯ Ω] (W : ValuationSubring k) (σ : k ≃+* k) (i : ∀ x ∈ W, W.valuation (σ x - x) < 1) (s : Ω ≃+* Ω)
    (sc : ∀ c, s (algebraMap k Ω c) = algebraMap k Ω (σ c)) (st : s t = t) : ∃ (V : ValuationSubring Ω) (h : Ω ≃ₐ[k⟮t⟯] Ω), V.comap (algebraMap k Ω) = W ∧ (∀ x ∈ V, V.valuation (s (h x) - x) < 1) ∧
      ∀ p q : k[X], (∀ i, p.coeff i ∈ W) → (∀ i, q.coeff i ∈ W) → q.Monic → aeval t p / aeval t q ∈ V := by
  obtain ⟨V, v⟩ := ga n W
  have u : ∀ p : k[X], (∀ i, p.coeff i ∈ W) → (¬ ∀ i, W.valuation (p.coeff i) < 1) → V.valuation (aeval t p) = 1 := fun p a b => ((V.valuation_le_one_iff _).2 (v p a).1).eq_of_not_lt (mt (v p a).2.1 b)
  have cw : ∀ c ∈ W, ∀ i, (C c).coeff i ∈ W := fun c m i => by rw [coeff_C]; split_ifs; exacts [m, zero_mem _]
  have e : ∀ c, algebraMap k Ω c ∈ V ↔ c ∈ W := fun c => ⟨fun m => by_contra fun z => by
    have l := (valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ W c⁻¹).2 (.inr (by rwa [inv_inv]))
    have := (v _ (cw _ ((W.valuation_le_one_iff _).1 l.le))).2.2 fun i => by rw [coeff_C]; split_ifs; exacts [l, by simp]
    rw [aeval_C, valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_inv₀, inv_inv, inv_eq_zero, map_eq_zero] at this
    exact this.elim (fun o => z (o ▸ zero_mem _)) (· m), fun m => by simpa using (v _ (cw c m)).1⟩
  have sp : ∀ p : k[X], (∀ i, p.coeff i ∈ W) → V.valuation (s (aeval t p) - aeval t p) < 1 := fun p a => by
    rw [show s (aeval t p) = aeval t (p.map (σ : k →+* k)) from (map_aeval_eq_aeval_map (φ := (σ : k →+* k)) (ψ := (s : Ω →+* Ω)) (RingHom.ext fun c => (sc c).symm) p t).trans (congrArg (aeval · (p.map (σ : k →+* k))) st), ← map_sub]
    exact (v _ fun j => (W.valuation_le_one_iff _).1 (by simpa using (i _ (a j)).le)).2.2 fun j => by simpa using i _ (a j)
  have m : ∀ (s : Ω ≃+* Ω) (σ : k → k), (∀ c, s (algebraMap k Ω c) = algebraMap k Ω (σ c)) → s t = t → ∀ x ∈ k⟮t⟯, s x ∈ k⟮t⟯ := fun s σ a b x o =>
    (Subfield.closure_le.2 (union_subset (by rintro _ ⟨c, rfl⟩; exact (a c ▸ IntermediateField.algebraMap_mem _ _ : s _ ∈ k⟮t⟯)) (singleton_subset_iff.2 (show s t ∈ k⟮t⟯ by rw [b]; exact mem_adjoin_simple_self k t))) :
      _ ≤ k⟮t⟯.toSubfield.comap s.toRingHom) o
  have m2 := m s.symm σ.symm (fun c => by rw [s.symm_apply_eq, sc, σ.apply_symm_apply]) (s.symm_apply_eq.2 st.symm)
  have : Normal k⟮t⟯ Ω := ⟨fun x => IsAlgClosed.splits _⟩
  have : IsGalois k⟮t⟯ Ω := {}
  obtain ⟨h, w⟩ := lf (F := k⟮t⟯) V s ⟨⟨fun x => ⟨s x, m s σ sc st x x.2⟩, fun x => ⟨s.symm x, m2 x x.2⟩, fun x => Subtype.ext (s.symm_apply_apply x), fun x => Subtype.ext (s.apply_symm_apply x)⟩,
    fun x y => Subtype.ext (map_mul s x.1 y.1), fun x y => Subtype.ext (map_add s x.1 y.1)⟩ (fun _ => rfl) fun ⟨x, o⟩ a => show V.valuation (s x - x) < 1 by
      change x ∈ V at a
      obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k x).1 o
      by_cases z : p = 0 ∨ q = 0
      · rcases z with rfl | rfl <;> simp
      obtain ⟨c, -, p, rfl, p1, p2⟩ := pv W (z <| .inl ·)
      obtain ⟨d, -, q, rfl, q1, q2⟩ := pv W (z <| .inr ·)
      have q3 := u q q1 q2
      have q4 : V.valuation (s (aeval t q)) = 1 := by rw [← sub_add_cancel (s _) (aeval t q), V.valuation.map_add_eq_of_lt_right (q3 ▸ sp q q1), q3]
      rw [show aeval t (C c * p) / aeval t (C d * q) = aeval t (C (c / d) * p) / aeval t q by simp [div_mul_eq_mul_div, div_div]] at a ⊢
      have r : ∀ i, (C (c / d) * p).coeff i ∈ W := fun i => by
        rw [← V.valuation_le_one_iff, map_div₀, map_mul, map_mul, u p p1 p2, q3, mul_one, div_one, aeval_C, V.valuation_le_one_iff, e] at a
        exact coeff_C_mul p ▸ mul_mem a (p1 i)
      have := V.valuation.map_sub_lt (show V.valuation ((s _ - _) * aeval t q) < 1 by rw [map_mul, q3, mul_one]; exact sp _ r)
        (show V.valuation ((s _ - _) * aeval t _) < 1 from map_mul V.valuation _ _ ▸ mul_lt_one_of_lt_of_le (sp q q1) ((V.valuation_le_one_iff _).2 (v _ r).1))
      rw [map_div₀ s, div_sub_div _ _ (fun z => by simp [z] at q4) fun z => by simp [z] at q3, map_div₀, map_mul V.valuation, q3, q4, mul_one, div_one]
      convert this using 2; ring
  exact ⟨V, h, SetLike.ext e, w, fun p q a b c => by
    rw [← V.valuation_le_one_iff, map_div₀, u q b fun z => by simpa [c.leadingCoeff] using z q.natDegree, div_one, V.valuation_le_one_iff]; exact (v p a).1⟩
theorem gz (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) (A : Finset Ω) (cv : Cv L ∅) :
    ∃ A1 : Finset K, ∀ W : ValuationSubring (algebraicClosure K Ω), (∀ c ∈ A1, algebraMap K _ c ∈ W) → ∀ σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω, (∀ x ∈ W, W.valuation (σ x - x) < 1) →
      ∃ (V : ValuationSubring Ω) (s : Ω ≃ₐ[L] Ω), V.comap (algebraMap _ Ω) = W ∧ (A : Set Ω) ⊆ V ∧ (∀ x ∈ V, V.valuation (s x - x) < 1) ∧ ∀ c : algebraicClosure K Ω, s (c : Ω) = (σ c : Ω) := by
  classical
  obtain ⟨⟨B, fg⟩, d, ac, al, -⟩ := cv
  obtain ⟨⟨t, mt⟩, n⟩ := Algebra.transcendental_def.1 (trdeg_ne_zero_iff.1 (d.trans_ne one_ne_zero))
  replace n : Transcendental K t := fun a => n (isAlgebraic_iff.2 a)
  have a1 : Algebra.IsAlgebraic K⟮t⟯ Ω := by
    rw [← range_const (ι := Unit) (c := t)]
    exact ((algebraicIndependent_unique_type_iff.2 n).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [← trdeg_add_eq K L (A := Ω), d, trdeg_eq_zero])).isAlgebraic_field
  have : ∀ x : K⟮t⟯, ∃ p q : K[X], q.Monic ∧ x.1 = aeval t p / aeval t q := fun x => by
    obtain ⟨p, q, e⟩ := (mem_adjoin_simple_iff K x.1).1 x.2
    obtain rfl | z := eq_or_ne q 0
    · exact ⟨0, 1, monic_one, by simpa using e⟩
    exact ⟨p * C q.leadingCoeff⁻¹, _, monic_mul_leadingCoeff_inv z, by rw [e, map_mul, map_mul, mul_div_mul_right _ _ (by simpa using z)]⟩
  choose P Q q1 q2 using this
  let Z := A ∪ B ∪ B.biUnion fun y => ((minpoly K⟮t⟯ y).aroots Ω).toFinset.image fun z => (z - y)⁻¹
  refine ⟨Z.biUnion fun z => (minpoly K⟮t⟯ z).coeffs.biUnion fun x => (P x).coeffs ∪ (Q x).coeffs, fun W w σ i => ?_⟩
  have : Normal L Ω := ⟨fun x => IsAlgClosed.splits _⟩
  have : IsGalois L Ω := {}
  obtain ⟨s, rfl⟩ := gh_surj (algebraicClosure K Ω) L ac σ
  have le : K⟮t⟯ ≤ (algebraicClosure K Ω)⟮t⟯.restrictScalars K := adjoin_simple_le_iff.2 (mem_adjoin_simple_self (algebraicClosure K Ω) _)
  have : Algebra.IsAlgebraic (algebraicClosure K Ω)⟮t⟯ Ω := ⟨fun x => (a1.isAlgebraic x).tower_top_of_subalgebra_le le⟩
  obtain ⟨V, h, e, j, r⟩ := gi (fun a => n (a.restrictScalars K)) W _ i s.toRingEquiv (fun c => (restrictRestrictAlgEquivMapHom_apply _ L s c).symm) (s.commutes ⟨t, mt⟩)
  have zv : ∀ z ∈ Z, z ∈ V := fun z m => by
    have c : ∀ x ∈ (minpoly K⟮t⟯ z).coeffs, x.1 ∈ V := fun x o => by
      have y : ∀ p : K[X], p.coeffs ⊆ (P x).coeffs ∪ (Q x).coeffs → ∀ i, (p.map (algebraMap K (algebraicClosure K Ω))).coeff i ∈ W := fun p u i => by
        rw [coeff_map]
        exact (em (p.coeff i = 0)).elim (fun z => by simp [z]) fun z => w _ (Finset.mem_biUnion.2 ⟨_, m, Finset.mem_biUnion.2 ⟨x, o, u (coeff_mem_coeffs z)⟩⟩)
      simpa only [aeval_map_algebraMap, ← q2] using r _ _ (y _ Finset.subset_union_left) (y _ Finset.subset_union_right) ((q1 x).map _)
    obtain ⟨f, f1, -, f2⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap V Ω) ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨((minpoly K⟮t⟯ z).coeff i).1,
      (em ((minpoly K⟮t⟯ z).coeff i = 0)).elim (fun z => by rw [z]; exact zero_mem _) fun z => c _ (coeff_mem_coeffs z)⟩, (coeff_map (algebraMap K⟮t⟯ Ω) i).symm⟩) ((minpoly.monic (a1.isAlgebraic z).isIntegral).map (algebraMap K⟮t⟯ Ω))
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨f, f2, by rw [eval₂_eq_eval_map, f1, eval_map_algebraMap, minpoly.aeval]⟩ : IsIntegral V z)
    exact y.2
  let g : Ω ≃ₐ[K⟮t⟯] Ω := .ofRingEquiv (f := h.toRingEquiv.trans s.toRingEquiv) fun x => (congrArg s (h.commutes ⟨x, le x.2⟩)).trans (s.commutes ⟨x, adjoin_simple_le_iff.2 mt x.2⟩)
  have gB : ∀ y ∈ B, g y = y := fun y m => sub_eq_zero.1 (((valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).1 (j y (zv y (by simp [Z, m])))).resolve_right (· (zv _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, m, Finset.mem_image_of_mem _
    (Multiset.mem_toFinset.2 (mem_aroots.2 ⟨minpoly.ne_zero (a1.isAlgebraic y).isIntegral, show aeval (g y) _ = 0 by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩))⟩)))))
  have gL : adjoin K (B : Set Ω) ≤ fixedField (Subgroup.zpowers (g.restrictScalars K)) := adjoin_le_iff.2 fun y m u => Subgroup.zpowers_le.2 (show g.restrictScalars K ∈ MulAction.stabilizer (Ω ≃ₐ[K] Ω) y from gB y m) u.2
  exact ⟨V, .ofRingEquiv (f := g.toRingEquiv) fun x => gL (fg.ge x.2) ⟨_, Subgroup.mem_zpowers _⟩, e, fun z m => zv z (by simp [Z, Finset.mem_coe.1 m]), j,
    fun c => (congrArg s (h.commutes (algebraMap _ _ c))).trans (restrictRestrictAlgEquivMapHom_apply _ L s c).symm⟩
end
end ProPGrothendieck.FinitelyGeneratedFields.GaussPlace
theorem ProPGrothendieck.gz : ProPGrothendieck.InertiaLiftsToGaussRing := fun K Ω _ _ _ _ _ L A cv _ => ProPGrothendieck.FinitelyGeneratedFields.GaussPlace.gz K Ω L A cv
