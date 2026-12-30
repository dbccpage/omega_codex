import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.EigenvalueStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Filter Topology Polynomial IntermediateField
theorem kf_cont {G F L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field F] [Field L] [Algebra F L] (φ : G →* (L ≃ₐ[F] L)) (h : ∀ z, IsOpen {g | φ g z = z}) : Continuous φ := by
  refine continuous_of_continuousAt_one φ fun U hU => ?_
  rw [map_one] at hU
  obtain ⟨N, _, s⟩ := (krullTopology_mem_nhds_one_iff F L U).1 hU
  let b := Module.finBasis F N
  have : ∀ᶠ g in 𝓝 1, ∀ i, φ g (b i) = b i := eventually_all.2 fun i => (h _).mem_nhds (by simp)
  refine mem_map.2 (this.mono fun g a => s ((mem_fixingSubgroup_iff _ _).2 fun y hy => ?_))
  exact LinearMap.congr_fun (b.ext a : (φ g).toLinearMap ∘ₗ N.val.toLinearMap = N.val.toLinearMap) ⟨y, hy⟩
variable {K Ω : Type} [Field K] [Field Ω]
theorem kf_cm (A : ValuationSubring Ω) (f : K →+* Ω) (x : K) : (A.comap f).valuation x < 1 ↔ A.valuation (f x) < 1 := by
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]
theorem kf_pow {A : ValuationSubring Ω} {a b : Ω} (ha : a ∈ A) (hb : b ∈ A) (h : A.valuation (a - b) < 1) (n : ℕ) : A.valuation (a ^ n - b ^ n) < 1 := by
  obtain ⟨c, e⟩ := sub_dvd_pow_sub_pow (⟨a, ha⟩ : A) ⟨b, hb⟩ n
  rw [show a ^ n - b ^ n = (a - b) * c from congrArg Subtype.val e, map_mul]
  exact (mul_le_of_le_one_right' (A.valuation_le_one c)).trans_lt h
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem kf_res {k : Type} [Field k] [Finite k] [Algebra k K] (R : ValuationSubring K) (hk : ∀ c, algebraMap k K c ∈ R) {t : K} (t0 : t ≠ 0) (ht : R.valuation t < 1) [FiniteDimensional k⟮t⟯ K] :
    ∃ n, 0 < n ∧ ∀ a ∈ R, R.valuation (a ^ ringChar k ^ n - a) < 1 := by
  let : Algebra k R := ((algebraMap k K).codRestrict R hk).toAlgebra
  have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let π := IsScalarTower.toAlgHom k R (IsLocalRing.ResidueField R)
  have hπ : ∀ a : R, π a = 0 ↔ R.valuation a < 1 := fun a => (IsLocalRing.residue_eq_zero_iff a).trans (R.valuation_lt_one_iff a)
  let b := Module.Basis.ofVectorSpace k (IsLocalRing.ResidueField R)
  choose a ha using fun i => IsLocalRing.residue_surjective (b i)
  let T : R := ⟨t, (R.valuation_le_one_iff t).1 ht.le⟩
  have li : LinearIndependent (Algebra.adjoin k {t}) fun i => (a i : K) := linearIndependent_iff'.2 fun s g e i hi => by
    choose f hf using fun i => (Algebra.adjoin_singleton_eq_range_aeval k t).le (g i).2
    have key : ∀ n (f : _ → k[X]), ∑ i ∈ s, aeval T (f i) * a i = 0 → ∀ i ∈ s, (f i).coeff n = 0 := fun n => by
      have z : ∀ f : _ → k[X], ∑ i ∈ s, aeval T (f i) * a i = 0 → ∀ i ∈ s, (f i).coeff 0 = 0 := fun f e => linearIndependent_iff'.1 b.linearIndependent s _ (by
        have := congrArg π e
        simp only [map_sum, map_mul, map_zero, ← aeval_algHom_apply, (hπ T).2 ht, ← coeff_zero_eq_aeval_zero'] at this
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, ← ha]; rfl)
      induction n with
      | zero => exact z
      | succ n ih =>
        intro f e i hi
        rw [← coeff_divX]
        refine ih (fun i => (f i).divX) (mul_left_cancel₀ (a := T) (fun h => t0 (congrArg Subtype.val h)) ?_) i hi
        rw [mul_zero, ← e, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by nth_rw 2 [← X_mul_divX_add (f i)]; simp [z f e i hi, mul_assoc]
    have : f i = 0 := Polynomial.ext fun n => key n f (Subtype.val_injective (Eq.trans ?_ e)) i hi
    · exact Subtype.ext ((hf i).symm.trans (by simp [this]))
    refine (map_sum (IsScalarTower.toAlgHom k R K) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_mul, ← aeval_algHom_apply]
    exact congrArg (· * _) (hf i)
  have := ((LinearIndependent.iff_fractionRing _ k⟮t⟯).1 li).finite
  have := Module.Finite.of_basis b
  have : Finite (IsLocalRing.ResidueField R) := Module.finite_of_finite k
  have := Fintype.ofFinite (IsLocalRing.ResidueField R)
  have := charP_of_injective_algebraMap (algebraMap k (IsLocalRing.ResidueField R)).injective (ringChar k)
  obtain ⟨n, -, e⟩ := FiniteField.card (IsLocalRing.ResidueField R) (ringChar k)
  exact ⟨n, n.pos, fun x hx => (hπ (⟨x, hx⟩ ^ _ - ⟨x, hx⟩)).1 (by rw [map_sub, map_pow, ← e, FiniteField.pow_card, sub_self])⟩
variable [Algebra K Ω]
theorem kf_frac (A : ValuationSubring Ω) {y : Ω} (al : IsAlgebraic K y) (hy : y ∈ A) : ∃ u, A.valuation u = 1 ∧ ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ A → algebraMap K Ω c ∈ V) → u ∈ V ∧ u * y ∈ V := by
  obtain rfl | y0 := eq_or_ne y 0
  · exact ⟨1, map_one _, fun V _ => ⟨V.one_mem, by simp⟩⟩
  obtain ⟨f, f0, e⟩ := al
  let w : ℕ → _ := fun i => A.valuation (algebraMap K Ω (f.coeff i))
  have ne : ∀ r, (∀ i, w i ≤ w r) → f.coeff r ≠ 0 := fun r h z => f0 (Polynomial.ext fun i => by simpa [w, z] using h i)
  obtain ⟨r, h1, h2⟩ := (f.support.finite_toSet.subset (t := {r | ∀ i, w i ≤ w r}) fun r h => mem_support_iff.2 (ne r h)).exists_maximal (by
    obtain ⟨r, -, h⟩ := f.support.exists_max_image w (support_nonempty.2 f0)
    exact ⟨r, fun i => by by_cases m : i ∈ f.support; exacts [h i m, by simp [w, notMem_support_iff.1 m]]⟩)
  have r0 := ne r h1
  have w0 : 0 < w r := zero_lt_iff.2 (by simpa [w] using r0)
  let d : ℕ → Ω := fun i => algebraMap K Ω (f.coeff i / f.coeff r)
  have dv : ∀ i, A.valuation (d i) = w i / w r := fun i => by simp only [d, w, map_div₀]
  have dA : ∀ i, d i ∈ A := fun i => (A.valuation_le_one_iff _).1 (dv i ▸ (div_le_one₀ w0).2 (h1 i))
  refine ⟨∑ i ∈ Finset.range (f.natDegree + 1), d (r + i) * y ^ i, ?_, fun V hV => ?_⟩
  · rw [Finset.sum_range_succ', add_comm, show d (r + 0) * y ^ 0 = 1 by simp [d, r0]]
    refine Valuation.map_one_add_of_lt _ (Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_)
    rw [map_mul, dv]
    refine (mul_le_of_le_one_right' ((A.valuation_le_one_iff _).2 (pow_mem hy _))).trans_lt ((div_lt_one₀ w0).2 ((h1 _).lt_of_ne fun z => ?_))
    have := h2 (y := r + (i + 1)) (fun j => z ▸ h1 j) (by omega)
    omega
  obtain m | m := V.mem_or_inv_mem y
  · have := sum_mem (t := Finset.range (f.natDegree + 1)) fun i _ => mul_mem (hV _ (dA (r + i))) (pow_mem m i)
    exact ⟨this, mul_mem this m⟩
  have : (∑ i ∈ Finset.range (f.natDegree + 1), d (r + i) * y ^ i) * y = -∑ i ∈ Finset.range r, d i * y⁻¹ ^ (r - 1 - i) := by
    rw [aeval_eq_sum_range' (n := r + (f.natDegree + 1)) (by omega), Finset.sum_range_add] at e
    have := congrArg (· * (y / (y ^ r * algebraMap K Ω (f.coeff r)))) e
    simp only [zero_mul, add_mul, Finset.sum_mul] at this
    rw [eq_neg_iff_add_eq_zero, add_comm, ← this, Finset.sum_mul]
    have := (map_ne_zero (algebraMap K Ω)).2 r0
    congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
      rw [show i + j + 1 - 1 - i = j by omega]
      simp only [d, map_div₀, Algebra.smul_def, inv_pow]; field_simp; ring
    · simp only [d, map_div₀, Algebra.smul_def]; field_simp; ring
  have h := this ▸ neg_mem (sum_mem (t := Finset.range r) fun i _ => mul_mem (hV _ (dA i)) (pow_mem m (r - 1 - i)))
  exact ⟨by simpa [y0] using mul_mem h m, h⟩
variable [IsAlgClosure K Ω]
theorem kf_gal (p : ℕ) [ExpChar K p] : CompactSpace (Ω ≃ₐ[K] Ω) ∧ ∀ y : Ω, (∀ g : Ω ≃ₐ[K] Ω, g y = y) → ∃ n c, algebraMap K Ω c = y ^ p ^ n := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have := expChar_of_injective_algebraMap (algebraMap K Ω).injective p
  let F := perfectClosure K Ω
  have : IsAlgClosure F Ω := ⟨‹_›, inferInstance⟩
  have : IsGalois F Ω := ⟨⟩
  refine ⟨Function.Surjective.compactSpace (f := F.fixingSubgroup.subtype.comp F.fixingSubgroupEquiv.symm.toMonoidHom) (kf_cont _ fun z => by exact stabilizer_isOpen_of_isIntegral (K := F) z)
    fun g => ⟨F.fixingSubgroupEquiv ⟨g, fun z => ?_⟩, by ext; rfl⟩, fun y h => (mem_perfectClosure_iff_pow_mem p).1 ?_⟩
  · obtain ⟨n, c, e⟩ := (mem_perfectClosure_iff_pow_mem p).1 z.2
    refine (iterateFrobenius Ω p n).injective (show g z ^ p ^ n = z.1 ^ p ^ n from ?_)
    rw [← map_pow, ← e, g.commutes]
  · obtain ⟨z, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) y).2 fun g => h (g.restrictScalars K)
    exact z.2
theorem kf_frob (p n : ℕ) [ExpChar K p] (A : ValuationSubring Ω) (h : ∀ c, algebraMap K Ω c ∈ A → A.valuation (algebraMap K Ω c ^ p ^ n - algebraMap K Ω c) < 1) :
    ∃ s : Ω ≃ₐ[K] Ω, ∀ y ∈ A, A.valuation (s y - y ^ p ^ n) < 1 := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have := expChar_of_injective_algebraMap (algebraMap K Ω).injective p
  have p0 : ∀ m, p ^ m ≠ 0 := fun m => (expChar_pow_pos K p m).ne'
  obtain ⟨_, fx⟩ := kf_gal (K := K) (Ω := Ω) p
  obtain ⟨B, hB⟩ : ∃ B : Subring Ω, ∀ y, y ∈ B ↔ ∀ g : Ω ≃ₐ[K] Ω, g y ∈ A := ⟨⨅ g : Ω ≃ₐ[K] Ω, A.toSubring.comap (g : Ω →+* Ω), fun y => Subring.mem_iInf⟩
  have : IsInvariantSubring (Ω ≃ₐ[K] Ω) B := ⟨fun g y m => (hB _).2 fun g' => (hB _).1 m (g' * g)⟩
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[K] Ω) B := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := K) (x : Ω) using 2
    exact Subgroup.ext fun g => Subtype.ext_iff
  let R := FixedPoints.subring B (Ω ≃ₐ[K] Ω)
  have : Algebra.IsInvariant R B (Ω ≃ₐ[K] Ω) := ⟨fun x m => ⟨⟨x, m⟩, rfl⟩⟩
  obtain ⟨Q, _, hQ⟩ : ∃ Q : Ideal B, Q.IsPrime ∧ ∀ x, x ∈ Q ↔ A.valuation x < 1 :=
    ⟨(IsLocalRing.maximalIdeal A).comap (B.subtype.codRestrict A fun x => (hB _).1 x.2 1), inferInstance, fun x => A.valuation_lt_one_iff _⟩
  let φ : B →+* B := ((iterateFrobenius Ω p n).comp B.subtype).codRestrict B fun x => pow_mem x.2 _
  let e := RingEquiv.ofBijective φ ⟨fun a b h => Subtype.ext ((iterateFrobenius Ω p n).injective (congrArg Subtype.val h)), fun x => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq x.1 (expChar_pow_pos K p n)
    refine ⟨⟨z, (hB _).2 fun g => ?_⟩, Subtype.ext hz⟩
    rw [← A.valuation_le_one_iff, ← pow_le_one_iff (p0 n), ← map_pow, ← map_pow, hz, A.valuation_le_one_iff]
    exact (hB _).1 x.2 g⟩
  have he : ∀ x, (e x : Ω) = x.1 ^ p ^ n := fun _ => rfl
  have h2 : Q = Q.map (e : B →+* B) := Ideal.ext (e.surjective.forall.2 fun y => by
    rw [hQ, he, map_pow, pow_lt_one_iff (p0 n), ← hQ]
    exact (Ideal.apply_mem_of_equiv_iff (f := e)).symm)
  obtain ⟨s, hs⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Ω ≃ₐ[K] Ω) (Q.under R) Q (AlgEquiv.ofRingEquiv (f := Ideal.quotientEquiv Q Q e h2) fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine Ideal.Quotient.eq.2 ((hQ (e a.1 - a.1)).2 ?_)
    obtain ⟨m, c, o⟩ := fx a.1.1 fun g => congrArg Subtype.val (a.2 g)
    rw [← pow_lt_one_iff (p0 m), ← map_pow, AddSubgroupClass.coe_sub, he, sub_pow_expChar_pow, pow_right_comm, ← o]
    exact h c (o ▸ pow_mem ((hB _).1 a.1.2 1) _))
  have k : ∀ x ∈ B, A.valuation (s.1 x - x ^ p ^ n) < 1 := fun x m =>
    (hQ (s.1 • ⟨x, m⟩ - e ⟨x, m⟩)).1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun hs (Ideal.Quotient.mk Q ⟨x, m⟩)))
  refine ⟨s, fun y hy => ?_⟩
  obtain ⟨u, u1, hu⟩ := kf_frac A (Algebra.IsAlgebraic.isAlgebraic (R := K) y) hy
  have m := forall_and.1 fun g : Ω ≃ₐ[K] Ω => hu (A.comap (g : Ω →+* Ω)) fun c a => (show g _ ∈ A by rwa [g.commutes])
  have a := k u ((hB _).2 m.1)
  have b := k _ ((hB _).2 m.2)
  have v : A.valuation (s.1 u) = 1 := (Valuation.map_eq_of_sub_lt _ (by rwa [map_pow, u1, one_pow])).trans (by rw [map_pow, u1, one_pow])
  rw [← one_mul (A.valuation _), ← v, ← map_mul, v, show s.1 u * (s.1 y - y ^ p ^ n) = s.1 (u * y) - (u * y) ^ p ^ n - (s.1 u - u ^ p ^ n) * y ^ p ^ n by rw [map_mul]; ring]
  refine Valuation.map_sub_lt _ b ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((A.valuation_le_one_iff _).2 (pow_mem hy _))).trans_lt a
end ProPGrothendieck.MarkedExtensions₂.B
