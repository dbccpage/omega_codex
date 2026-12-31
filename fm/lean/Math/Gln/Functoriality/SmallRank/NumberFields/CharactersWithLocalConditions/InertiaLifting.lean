import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.Statement
section

open scoped NumberField Pointwise
open IsDedekindDomain

namespace CharactersWithLocalConditions

instance instAlgClosed₂ : IsAlgClosure ℚ Qb := AlgebraicClosure.instIsAlgClosure ℚ
instance instAlg : Algebra.IsAlgebraic ℚ Qb := IsAlgClosure.isAlgebraic
instance instGal : IsGalois ℚ Qb := IsAlgClosure.isGalois ℚ Qb

lemma mem_Gal {k : Fld} {g : G} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := by
  simp [Gal, IntermediateField.mem_fixingSubgroup_iff]

lemma Gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k :=
  fun _ hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (h hx)

lemma mem_of_fixed {k : Fld} {x : Qb} (h : ∀ g ∈ Gal k, g x = x) : x ∈ k := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  exact h

lemma coe_smul (g : G) (x : Zb) : ((g • x : Zb) : Qb) = g (x : Qb) := rfl

lemma coe_alg (k : Fld) (a : 𝓞 k) : ((algebraMap (𝓞 k) Zb a : Zb) : Qb) = ((a : k) : Qb) := rfl

lemma smul_alg {k : Fld} {g : G} (hg : g ∈ Gal k) (a : 𝓞 k) :
    g • algebraMap (𝓞 k) Zb a = algebraMap (𝓞 k) Zb a := by
  apply NumberField.RingOfIntegers.ext
  rw [coe_smul, coe_alg]; exact mem_Gal.1 hg _ (a : k).2

lemma exists_alg {k : Fld} (x : Zb) (hx : (x : Qb) ∈ k) : ∃ a : 𝓞 k, algebraMap (𝓞 k) Zb a = x := by
  have hi : IsIntegral ℤ (⟨x, hx⟩ : k) :=
    (isIntegral_algHom_iff (k.val.restrictScalars ℤ) k.val.injective).1 x.2
  exact ⟨⟨⟨x, hx⟩, hi⟩, NumberField.RingOfIntegers.ext rfl⟩

instance commGal (k : Fld) : SMulCommClass (Gal k) (𝓞 k) Zb :=
  ⟨fun g a x => by
    rw [Algebra.smul_def, Algebra.smul_def, Subgroup.smul_def, Subgroup.smul_def, smul_mul',
      smul_alg g.2]⟩

instance invGal (k : Fld) : Algebra.IsInvariant (𝓞 k) Zb (Gal k) :=
  ⟨fun x hx => exists_alg x (mem_of_fixed fun g hg => congrArg (fun y : Zb => (y : Qb)) (hx ⟨g, hg⟩))⟩

lemma isClosed_Gal (k : Fld) : IsClosed (Gal k : Set G) := InfiniteGalois.fixingSubgroup_isClosed k

lemma isOpen_Gal (k : Fld) [FiniteDimensional ℚ k] : IsOpen (Gal k : Set G) :=
  IntermediateField.fixingSubgroup_isOpen k

instance compGal (k : Fld) : CompactSpace (Gal k) :=
  isCompact_iff_compactSpace.1 (isClosed_Gal k).isCompact

lemma contGal (k : Fld) : @ContinuousSMul (Gal k) Zb _ _ ⊥ := by
  letI : TopologicalSpace Zb := ⊥
  haveI : DiscreteTopology Zb := ⟨rfl⟩
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro x
  have h := stabilizer_isOpen_of_isIntegral (K := ℚ) (L := Qb) (x : Qb)
  have := h.preimage (continuous_subtype_val (p := fun g => g ∈ Gal k))
  convert this using 1
  ext g
  simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_preimage]
  exact ⟨fun h => congrArg (fun y : Zb => (y : Qb)) h, fun h => NumberField.RingOfIntegers.ext h⟩

lemma trans_primes (k : Fld) (P Q : Ideal Zb) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) : ∃ g ∈ Gal k, Q = g • P := by
  letI : TopologicalSpace Zb := ⊥
  haveI : DiscreteTopology Zb := ⟨rfl⟩
  haveI := contGal k
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := Gal k) P Q h
  exact ⟨g, g.2, hg⟩

lemma mem_Dec {P : Ideal Zb} {g : G} : g ∈ Dec P ↔ g • P = P := Iff.rfl

lemma mem_Ine {P : Ideal Zb} {g : G} : g ∈ Ine P ↔ ∀ x, g • x - x ∈ P := Iff.rfl

lemma smul_mem_iff_of_Dec {P : Ideal Zb} {g : G} (hg : g ∈ Dec P) (x : Zb) :
    g • x ∈ P ↔ x ∈ P := by
  conv_lhs => rw [← mem_Dec.1 hg]
  exact Ideal.smul_mem_pointwise_smul_iff

lemma mem_Dec_of {P : Ideal Zb} {g : G} (h : ∀ x, g • x ∈ P ↔ x ∈ P) : g ∈ Dec P := by
  rw [mem_Dec]; ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← h, smul_inv_smul]

lemma Ine_le_Dec (P : Ideal Zb) : Ine P ≤ Dec P := fun g hg => mem_Dec_of fun x =>
  ⟨fun h => by simpa using P.sub_mem h (hg x), fun h => by simpa using P.add_mem (hg x) h⟩

lemma surj_res (k : Fld) (P : Ideal Zb) [P.IsPrime] (σ : (Zb ⧸ P) ≃+* (Zb ⧸ P))
    (hσ : ∀ a : 𝓞 k, σ (Ideal.Quotient.mk P (algebraMap _ _ a)) =
      Ideal.Quotient.mk P (algebraMap _ _ a)) :
    ∃ g ∈ Gal k, g ∈ Dec P ∧ ∀ x, Ideal.Quotient.mk P (g • x) = σ (Ideal.Quotient.mk P x) := by
  letI : TopologicalSpace Zb := ⊥
  haveI : DiscreteTopology Zb := ⟨rfl⟩
  haveI := contGal k
  let σ' : (Zb ⧸ P) ≃ₐ[𝓞 k ⧸ P.under (𝓞 k)] (Zb ⧸ P) :=
    AlgEquiv.ofRingEquiv (f := σ) (fun a => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact hσ a)
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal k)
    (P.under (𝓞 k)) P σ'
  refine ⟨g.1.1, g.1.2, g.2, fun x => ?_⟩
  have := congrArg (fun f => f (Ideal.Quotient.mk P x)) hg
  simp only [Ideal.Quotient.stabilizerHom_apply] at this
  exact this

noncomputable def resAut (P : Ideal Zb) (g : G) (hg : g ∈ Dec P) : (Zb ⧸ P) ≃+* (Zb ⧸ P) :=
  Ideal.quotientEquiv P P (MulSemiringAction.toRingEquiv G Zb g) (by
    have := mem_Dec.1 hg
    exact this.symm)

lemma resAut_mk (P : Ideal Zb) (g : G) (hg : g ∈ Dec P) (x : Zb) :
    resAut P g hg (Ideal.Quotient.mk P x) = Ideal.Quotient.mk P (g • x) := rfl

lemma exists_mul_mem_inertia₄ (N : Fld) (P : Ideal Zb) [P.IsPrime] (g : G)
    (hg : ∀ a : 𝓞 N, g • algebraMap (𝓞 N) Zb a - algebraMap (𝓞 N) Zb a ∈ P) :
    ∃ h ∈ Gal N, g * h ∈ Ine P := by
  have h1 : P.under (𝓞 N) = (g⁻¹ • P).under (𝓞 N) := by
    ext a
    simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    exact ⟨fun h => by simpa using P.add_mem (hg a) h, fun h => by simpa using P.sub_mem h (hg a)⟩
  obtain ⟨h, hN, hh⟩ := trans_primes N P (g⁻¹ • P) h1
  have hD : g * h ∈ Dec P := by rw [mem_Dec, mul_smul, ← hh, smul_inv_smul]
  obtain ⟨h2, h2N, h2D, h2e⟩ := surj_res N P (resAut P _ hD) (fun a => by
    rw [resAut_mk, mul_smul, smul_alg hN, Ideal.Quotient.eq]; exact hg a)
  refine ⟨h * h2⁻¹, mul_mem hN (inv_mem h2N), fun x => ?_⟩
  have := h2e (h2⁻¹ • x)
  rw [smul_inv_smul, resAut_mk, eq_comm, Ideal.Quotient.eq] at this
  simpa [mul_smul] using this

end CharactersWithLocalConditions
end
section

open scoped NumberField Pointwise
open IsDedekindDomain

namespace CharactersWithLocalConditions

lemma nf (k : Fld) [FiniteDimensional ℚ k] : NumberField k := NumberField.mk

instance under_max (k : Fld) (P : Ideal Zb) [P.IsMaximal] : (P.under (𝓞 k)).IsMaximal :=
  Ideal.IsMaximal.under (𝓞 k) P

lemma under_ne_bot (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] : P.under (𝓞 k) ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (NumberField.RingOfIntegers.not_isField k)

noncomputable def placeUnderMaximalIdeal₃ (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] :
    HeightOneSpectrum (𝓞 k) := ⟨P.under (𝓞 k), inferInstance, under_ne_bot k P⟩

lemma nat_mem_under (k : Fld) (P : Ideal Zb) (n : ℕ) : (n : 𝓞 k) ∈ P.under (𝓞 k) ↔ (n : Zb) ∈ P := by
  simp [Ideal.under, Ideal.mem_comap]

attribute [local instance] Ideal.Quotient.field

lemma frob_pow {k : Fld} {P : Ideal Zb} {φ : G} (h : IsFrob k P φ) (j : ℕ) (x : Zb) :
    Ideal.Quotient.mk P (φ ^ j • x) =
      Ideal.Quotient.mk P x ^ (Nat.card (𝓞 k ⧸ P.under (𝓞 k)) ^ j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_smul, Ideal.Quotient.eq.2 (h.2 _), map_pow, ih, ← pow_mul, pow_succ]

lemma frob_Dec {k : Fld} [NumberField k] {P : Ideal Zb} [P.IsMaximal] {φ : G} (h : IsFrob k P φ) :
    φ ∈ Dec P := by
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  refine mem_Dec_of fun x => ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
    Ideal.Quotient.eq.2 (h.2 _), map_pow, pow_eq_zero_iff Nat.card_pos.ne']

lemma exists_frob (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] : ∃ φ, IsFrob k P φ := by
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  let _ := Fintype.ofFinite (𝓞 k ⧸ P.under (𝓞 k))
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 k ⧸ P.under (𝓞 k)) (Zb ⧸ P)
  obtain ⟨g, hg, -, h⟩ := surj_res k P σ.toRingEquiv (fun a => σ.commutes (Ideal.Quotient.mk _ a))
  refine ⟨g, hg, fun x => ?_⟩
  rw [← Ideal.Quotient.eq, h, map_pow, Nat.card_eq_fintype_card]
  rfl

lemma aut_eq_frob {K L : Type} [Field K] [Field L] [Algebra K L] [Finite K]
    [Algebra.IsAlgebraic K L] (σ : L ≃ₐ[K] L) (s : Set L) (hs : s.Finite) :
    ∃ j : ℕ, ∀ x ∈ s, σ x = x ^ (Nat.card K ^ j) := by
  let _ := Fintype.ofFinite K
  have : Finite s := hs
  let E := IntermediateField.adjoin K s
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : Finite E := Module.finite_of_finite K
  obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).2
    (σ.restrictNormal E)
  refine ⟨j, fun x hx => ?_⟩
  have h1 := σ.restrictNormal_commutes E ⟨x, IntermediateField.subset_adjoin K s hx⟩
  rw [← hj] at h1
  simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at h1
  rw [Nat.card_eq_fintype_card]
  exact h1.symm

lemma cyc {k : Fld} [NumberField k] (N : Fld) [FiniteDimensional ℚ N] (hkN : k ≤ N)
    {P : Ideal Zb} [P.IsMaximal] {φ : G} (h : IsFrob k P φ) {g : G} (hg : g ∈ Gal k)
    (hD : g ∈ Dec P) : ∃ j : ℕ, ∃ i ∈ Ine P ⊓ Gal k, ∃ n ∈ Gal N, g = φ ^ j * i * n := by
  have := nf N
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  have : Finite (𝓞 N ⧸ P.under (𝓞 N)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot N P)
  let σ : (Zb ⧸ P) ≃ₐ[𝓞 k ⧸ P.under (𝓞 k)] (Zb ⧸ P) :=
    AlgEquiv.ofRingEquiv (f := resAut P g hD) (fun a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      change resAut P g hD (Ideal.Quotient.mk P (algebraMap _ _ a)) = _
      rw [resAut_mk, smul_alg hg]; rfl)
  obtain ⟨j, hj⟩ := aut_eq_frob σ _
    (Set.finite_range (algebraMap (𝓞 N ⧸ P.under (𝓞 N)) (Zb ⧸ P)))
  have hφ : φ ^ j ∈ Dec P := pow_mem (frob_Dec h) j
  obtain ⟨n, hn, hi⟩ := exists_mul_mem_inertia₄ N P ((φ ^ j)⁻¹ * g) (fun a => by
    rw [← smul_mem_iff_of_Dec hφ, smul_sub, mul_smul, smul_inv_smul, ← Ideal.Quotient.eq,
      frob_pow h]
    exact hj _ ⟨Ideal.Quotient.mk _ a, rfl⟩)
  refine ⟨j, _, ⟨hi, ?_⟩, n⁻¹, inv_mem hn, by group⟩
  exact (Gal k).mul_mem (mul_mem (inv_mem (pow_mem h.1 j)) hg) (Gal_anti hkN hn)

lemma exists_nat_dvd (x : Zb) (hx : x ≠ 0) : ∃ n : ℕ, n ≠ 0 ∧ x ∣ (n : Zb) := by
  have h := Ideal.comap_ne_bot_of_integral_mem (R := ℤ) hx (Ideal.mem_span_singleton_self x)
    (Algebra.IsIntegral.isIntegral x)
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨n.natAbs, by simpa using hn0, ?_⟩
  rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hn
  rcases Int.natAbs_eq n with e | e
  · rw [e] at hn; simpa using hn
  · rw [e] at hn; simpa using hn

lemma finite_orbit (x : Zb) : (Set.range fun g : G => g • x).Finite := by
  have hx : IsIntegral ℚ (x : Qb) := Algebra.IsIntegral.isIntegral _
  refine Set.Finite.of_finite_image (f := fun y : Zb => (y : Qb))
    ((Polynomial.rootSet_finite (minpoly ℚ (x : Qb)) Qb).subset ?_)
    (fun a _ b _ h => NumberField.RingOfIntegers.ext h)
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero hx, ?_⟩
  change Polynomial.aeval (g (x : Qb)) _ = 0
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

lemma ram_one (x : Zb) : ∃ n : ℕ, n ≠ 0 ∧ ∀ P : Ideal Zb, (n : Zb) ∉ P → ∀ g ∈ Ine P, g • x = x := by
  classical
  have : ∀ y : Zb, ∃ n : ℕ, n ≠ 0 ∧ (y ≠ x → (y - x) ∣ (n : Zb)) := fun y => by
    by_cases h : y = x
    · exact ⟨1, one_ne_zero, fun h' => (h' h).elim⟩
    · obtain ⟨n, h1, h2⟩ := exists_nat_dvd (y - x) (sub_ne_zero.2 h)
      exact ⟨n, h1, fun _ => h2⟩
  choose f hf0 hf using this
  refine ⟨∏ y ∈ (finite_orbit x).toFinset, f y, Finset.prod_ne_zero_iff.2 fun y _ => hf0 y,
    fun P hP g hg => ?_⟩
  by_contra hne
  apply hP
  have h1 : f (g • x) ∣ ∏ y ∈ (finite_orbit x).toFinset, f y :=
    Finset.dvd_prod_of_mem _ (by simp)
  exact P.mem_of_dvd ((hf _ hne).trans (Nat.cast_dvd_cast h1)) (hg x)

lemma ram_finite (k : Fld) [FiniteDimensional ℚ k] :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ P : Ideal Zb, (n : Zb) ∉ P → Ine P ≤ Gal k := by
  classical
  have := nf k
  choose f hf0 hf using ram_one
  let b := NumberField.RingOfIntegers.basis k
  refine ⟨∏ i, f (algebraMap _ _ (b i)), Finset.prod_ne_zero_iff.2 fun y _ => hf0 _,
    fun P hP g hg => mem_Gal.2 fun x hx => ?_⟩
  have h1 : ∀ i, g ((NumberField.integralBasis k i : k) : Qb) = (NumberField.integralBasis k i : k) :=
    fun i => by
      have := hf (algebraMap _ _ (b i)) P (fun h => hP (P.mem_of_dvd
        (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) h)) g hg
      rw [NumberField.integralBasis_apply]
      exact congrArg (fun y : Zb => (y : Qb)) this
  have h2 : (g.toLinearMap ∘ₗ k.val.toLinearMap) = k.val.toLinearMap :=
    (NumberField.integralBasis k).ext h1
  exact congrArg (fun f => f (⟨x, hx⟩ : k)) h2

end CharactersWithLocalConditions
end
section

open scoped NumberField Pointwise
open IsDedekindDomain

namespace CharactersWithLocalConditions

lemma kummer_eq {P : Ideal Zb} [hP : P.IsPrime] {r : ℕ} (hr : (r : Zb) ∉ P) {y y' : Zb}
    (hy : y ∉ P) (h : y' ^ r = y ^ r) (hd : y' - y ∈ P) : y' = y := by
  by_contra hne
  have h1 := geom_sum₂_mul y' y r
  rw [h, sub_self, mul_eq_zero, or_iff_left (sub_ne_zero.2 hne)] at h1
  have h2 := congrArg (Ideal.Quotient.mk P) h1
  rw [RingHom.map_geom_sum₂, Ideal.Quotient.eq.2 hd, geom_sum₂_self, map_zero, ← map_natCast
    (Ideal.Quotient.mk P), ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h2
  rcases hP.mem_or_mem h2 with h | h
  · exact hr h
  · exact hy (hP.mem_of_pow_mem _ h)

lemma inertia_smul_rootOfUnity₃ {P : Ideal Zb} [hP : P.IsPrime] {r : ℕ} (hr : (r : Zb) ∉ P) {z : Zb}
    (hz : z ^ r = 1) {g : G} (hg : g ∈ Ine P) : g • z = z := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  refine kummer_eq hr (fun h => hP.ne_top ?_) (by rw [← smul_pow', hz, smul_one]) (hg z)
  rw [Ideal.eq_top_iff_one, ← hz]; exact P.pow_mem_of_mem h _ (Nat.pos_of_ne_zero hr0)

lemma valued_loc {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) (x : k) :
    Valued.v (algebraMap k (v.adicCompletion k) x) = v.valuation k x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

lemma approx {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) {r : ℕ} (u : kˣ)
    (z : (v.adicCompletion k)ˣ) (h : loc v u = z ^ r) :
    ∃ c : k, v.valuation k (c ^ r / u - 1) < 1 := by
  obtain ⟨p, hp⟩ := v.valuation_exists_uniformizer k
  set K := v.adicCompletion k
  have hp' : Valued.v (algebraMap k K p) = WithZero.exp (-1 : ℤ) := by rw [valued_loc, hp]
  have hlt : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hn := Valued.locally_const (x := algebraMap k K p) (by rw [hp']; exact WithZero.exp_ne_zero)
  have hu : algebraMap k K u = (z : K) ^ r := congrArg Units.val h
  have hu0 : algebraMap k K u ≠ 0 := by rw [hu]; exact pow_ne_zero _ z.ne_zero
  have hc : Continuous fun w : K => w ^ r / algebraMap k K u - 1 + algebraMap k K p := by
    fun_prop
  have hz : (fun w : K => w ^ r / algebraMap k K u - 1 + algebraMap k K p) z = algebraMap k K p := by
    simp only; rw [← hu, div_self hu0]; ring
  have hn' := (hc.tendsto' (z : K) _ hz) hn
  obtain ⟨c, hc⟩ := (HeightOneSpectrum.denseRange_algebraMap k v).mem_nhds hn'
  refine ⟨c, ?_⟩
  rw [← valued_loc]
  have e : algebraMap k K (c ^ r / u - 1) =
      (algebraMap k K c ^ r / algebraMap k K u - 1 + algebraMap k K p) - algebraMap k K p := by
    simp
  rw [e]
  refine Valuation.map_sub_lt _ ?_ (hp' ▸ hlt)
  have : Valued.v (algebraMap k K c ^ r / algebraMap k K u - 1 + algebraMap k K p) =
    Valued.v (algebraMap k K p) := hc
  rw [this, hp']; exact hlt

lemma fix_of_loc {k : Fld} [NumberField k] {P : Ideal Zb} [hP : P.IsMaximal] {r : ℕ}
    (hr : (r : Zb) ∉ P) (u : kˣ) (z) (h : loc (placeUnderMaximalIdeal₃ k P) u = z ^ r) {y : Qb}
    (hy : y ^ r = ((u : k) : Qb)) {g : G} (hg : g ∈ Gal k) (hD : g ∈ Dec P)
    (hμ : ∀ e : Zb, e ^ r = 1 → g • e = e) : g y = y := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  obtain ⟨c, hc⟩ := approx _ u z h
  obtain ⟨a, b, hab⟩ := (placeUnderMaximalIdeal₃ k P).exists_primeCompl_mul_eq_of_integer (K := k) _ hc.le
  have hb : (b : 𝓞 k) ∉ (placeUnderMaximalIdeal₃ k P).asIdeal := b.2
  have ha : a ∈ (placeUnderMaximalIdeal₃ k P).asIdeal := by
    rw [← (placeUnderMaximalIdeal₃ k P).valuation_lt_one_iff_mem (K := k)]
    have h1 := ((placeUnderMaximalIdeal₃ k P).valuation_eq_one_iff_notMem (K := k)).2 hb
    have h2 := congrArg ((placeUnderMaximalIdeal₃ k P).valuation k) hab
    rw [map_mul] at h2
    change _ * (placeUnderMaximalIdeal₃ k P).valuation k (b : 𝓞 k) = (placeUnderMaximalIdeal₃ k P).valuation k a at h2
    rw [← h2, h1, mul_one]; exact hc
  set A := algebraMap (𝓞 k) Zb a
  set B := algebraMap (𝓞 k) Zb b
  have hA : A ∈ P := ha
  have hB : B ∉ P := hb
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow hr0] at hy; exact u.ne_zero (by exact_mod_cast hy.symm)
  have hq : (((c : Qb) / y) ^ r - 1) * (B : Qb) = A := by
    rw [div_pow, hy]
    have := congrArg (fun x : k => (x : Qb)) hab
    push_cast at this
    exact this
  have hY : ((B : Qb) * (c / y)) ^ r = ((B ^ r + B ^ (r - 1) * A : Zb) : Qb) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    change _ = (B : Qb) ^ s.succ + (B : Qb) ^ (s.succ - 1) * (A : Qb)
    rw [← hq, mul_pow]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  have hint : IsIntegral ℤ ((B : Qb) * (c / y)) :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hr0) (hY ▸ (B ^ r + B ^ (r - 1) * A).2)
  let Y : Zb := ⟨_, hint⟩
  have hY' : Y ^ r = B ^ r + B ^ (r - 1) * A := NumberField.RingOfIntegers.ext hY
  have : NeZero r := ⟨hr0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb r
  have hζ' := hζ.toInteger_isPrimitiveRoot
  have hp := hζ'.pow_sub_pow_eq_prod_sub_mul Y B (Nat.pos_of_ne_zero hr0)
  have hm : Y ^ r - B ^ r ∈ P := by rw [hY', add_sub_cancel_left]; exact P.mul_mem_left _ hA
  rw [hp, Ideal.IsPrime.prod_mem_iff] at hm
  obtain ⟨e, he, hm⟩ := hm
  rw [Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hr0)] at he
  have hgB : g • B = B := smul_alg hg _
  have hgA : g • A = A := smul_alg hg _
  have key : g • Y = Y := by
    refine kummer_eq hr (fun hYP => hB (hP.isPrime.mem_of_pow_mem r ?_)) ?_ ?_
    · have := P.sub_mem (P.pow_mem_of_mem hYP r (Nat.pos_of_ne_zero hr0))
        (P.mul_mem_left (B ^ (r - 1)) hA)
      rwa [hY', add_sub_cancel_right] at this
    · rw [← smul_pow', hY', smul_add, smul_mul', smul_pow', smul_pow', hgA, hgB]
    · have := P.sub_mem ((smul_mem_iff_of_Dec hD _).2 hm) hm
      rw [smul_sub, smul_mul', hμ e he, hgB] at this
      simpa using this
  have key' : g ((B : Qb) * (c / y)) = (B : Qb) * (c / y) := congrArg (fun x : Zb => (x : Qb)) key
  have hB0 : (B : Qb) ≠ 0 := fun h => hB (by
    have : B = 0 := NumberField.RingOfIntegers.ext h
    rw [this]; exact P.zero_mem)
  have hc0 : (c : Qb) ≠ 0 := fun h => by
    have : c = 0 := by exact_mod_cast h
    simp [this, hr0] at hc
  have e1 : g (B : Qb) = B := congrArg (fun x : Zb => (x : Qb)) hgB
  rw [map_mul, map_div₀, e1, mem_Gal.1 hg c c.2] at key'
  have hgy : g y ≠ 0 := by simpa using hy0
  field_simp at key'
  exact key'.symm

lemma dvd_ord {k N : Fld} [NumberField k] [FiniteDimensional ℚ N] (hN : GalOver k N)
    {P : Ideal Zb} [P.IsMaximal] (hI : Ine P ⊓ Gal k ≤ Gal N) {r : ℕ} (u : kˣ) {y : Qb}
    (hyN : y ∈ N) (hy : y ^ r = ((u : k) : Qb)) : (r : ℤ) ∣ ord (placeUnderMaximalIdeal₃ k P) u := by
  let N' : IntermediateField k Qb := IntermediateField.extendScalars hN.1
  have : IsGalois k Qb := IsGalois.tower_top_of_isGalois ℚ k Qb
  have hres : ∀ s : Qb ≃ₐ[k] Qb, s.restrictScalars ℚ ∈ Gal k := fun s =>
    mem_Gal.2 fun x hx => s.commutes ⟨x, hx⟩
  have : IsGalois k N' := by
    rw [← InfiniteGalois.normal_iff_isGalois]
    refine ⟨fun n hn s => ?_⟩
    rw [IntermediateField.mem_fixingSubgroup_iff] at hn ⊢
    exact mem_Gal.1 (hN.2 _ (hres s) (n.restrictScalars ℚ) (mem_Gal.2 hn))
  have : FiniteDimensional ℚ N' := ‹FiniteDimensional ℚ N›
  have : NumberField N' := NumberField.mk
  let Q : Ideal (𝓞 N') := P.under (𝓞 N')
  have : Q.IsMaximal := Ideal.IsMaximal.under _ P
  have : Q.LiesOver (P.under (𝓞 k)) := ⟨by
    simp only [Q, Ideal.under_under]⟩
  have hQ : Q.inertia (N' ≃ₐ[k] N') = ⊥ := by
    rw [eq_bot_iff]
    intro s hs
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := N') Qb s
    have hc : ∀ x : N', ((AlgEquiv.restrictNormalHom N' g x : N') : Qb) = g x := fun x =>
      AlgEquiv.restrictNormal_commutes g N' x
    obtain ⟨h, hh, hi⟩ := exists_mul_mem_inertia₄ N P (g.restrictScalars ℚ) (fun a => by
      have := hs a
      have e : (g.restrictScalars ℚ) • algebraMap (𝓞 N) Zb a - algebraMap (𝓞 N) Zb a =
          algebraMap (𝓞 N') Zb (AlgEquiv.restrictNormalHom N' g • (show 𝓞 N' from a) - (show 𝓞 N' from a)) := by
        rw [map_sub]; congr 1
        exact NumberField.RingOfIntegers.ext (hc _).symm
      rw [e]; exact this)
    have h1 := hI ⟨hi, (Gal k).mul_mem (hres g) (Gal_anti hN.1 hh)⟩
    have h2 : g.restrictScalars ℚ ∈ Gal N := by simpa using mul_mem h1 (inv_mem hh)
    rw [Subgroup.mem_bot]
    ext x
    rw [hc]; exact mem_Gal.1 h2 x x.2
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  have he := Ideal.card_inertia_eq_ramificationIdxIn (G := N' ≃ₐ[k] N') (P.under (𝓞 k)) Q
  rw [hQ, Subgroup.card_bot, Ideal.ramificationIdxIn_eq_ramificationIdx _ Q (N' ≃ₐ[k] N'),
    ← Ideal.ramificationIdx'_eq_ramificationIdx (P.under (𝓞 k)) Q (under_ne_bot k P)] at he
  let w : HeightOneSpectrum (𝓞 N') := ⟨Q, inferInstance,
    Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (NumberField.RingOfIntegers.not_isField _)⟩
  have : w.asIdeal.LiesOver (placeUnderMaximalIdeal₃ k P).asIdeal := ‹Q.LiesOver (P.under (𝓞 k))›
  have hv := HeightOneSpectrum.valuation_liesOver N' (placeUnderMaximalIdeal₃ k P) w (u : k)
  have e : algebraMap k N' u = (⟨y, hyN⟩ : N') ^ r := Subtype.ext hy.symm
  change _ ^ (P.under (𝓞 k)).ramificationIdx' Q = _ at hv
  rw [← he, pow_one, e, map_pow] at hv
  rw [ord, hv, WithZero.log_pow, dvd_neg, nsmul_eq_mul]
  exact dvd_mul_right _ _

end CharactersWithLocalConditions
end
section

open scoped NumberField Pointwise
open IsDedekindDomain

namespace CharactersWithLocalConditions

lemma exists_conj (φ : Qb →+* ℂ) : ∃ c : G, ∀ x, φ (c x) = (starRingEnd ℂ) (φ x) := by
  let _ : Algebra Qb ℂ := φ.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun x => by simp
  let ψ : Qb →ₐ[ℚ] ℂ := ((starRingEnd ℂ).comp φ).toRatAlgHom
  exact ⟨ψ.restrictNormal' Qb, fun x => ψ.restrictNormal_commutes Qb x⟩

lemma exists_ext (k : Fld) (ψ : k →+* ℂ) : ∃ φ : Qb →+* ℂ, ∀ x : k, φ x = ψ x := by
  let _ : Algebra k ℂ := ψ.toAlgebra
  have : Algebra.IsAlgebraic k Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  let φ : Qb →ₐ[k] ℂ := IsAlgClosed.lift
  exact ⟨φ.toRingHom, fun x => φ.commutes x⟩

lemma cut_field {k : Fld} [FiniteDimensional ℚ k] (hk : NumberField.IsTotallyReal k)
    {A : Type} [CommGroup A] (ξ : Gal k →* A) (ho : IsOpen (ξ.ker : Set (Gal k)))
    (hR : RealTrivial ξ) :
    ∃ k' : Fld, SolStep k k' ∧ NumberField.IsTotallyReal k' ∧
      ∀ g : Gal k, (g : G) ∈ Gal k' ↔ ξ g = 1 := by
  let H : Subgroup G := ξ.ker.map (Gal k).subtype
  have hH : IsOpen (H : Set G) := (isOpen_Gal k).isOpenMap_subtype_val _ ho
  let k' : Fld := IntermediateField.fixedField H
  have e : Gal k' = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  have hm : ∀ g : Gal k, (g : G) ∈ Gal k' ↔ ξ g = 1 := fun g => by
    rw [e]; simp [H]
  have hs : (Gal k').subgroupOf (Gal k) = ξ.ker := by
    ext g; exact hm g
  have hle : k ≤ k' := fun x hx => by
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨g, -, rfl⟩; exact mem_Gal.1 g.2 x hx
  refine ⟨k', ⟨hle, (InfiniteGalois.isOpen_iff_finite k').1 (by change IsOpen (Gal k' : Set G); rwa [e]), ?_⟩,
    ⟨fun v => ?_⟩, hm⟩
  · rw [hs]
    exact ⟨inferInstance, Group.isSolvable_of_isSolvable_injective (f := QuotientGroup.kerLift ξ)
      (QuotientGroup.kerLift_injective ξ)⟩
  · rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
    obtain ⟨φ, hφ⟩ := exists_ext k' v.embedding
    obtain ⟨c, hc⟩ := exists_conj φ
    have hck : c ∈ Gal k := mem_Gal.2 fun x hx => φ.injective (by
      rw [hc]
      have := NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap k Qb))
      exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1 this) ⟨x, hx⟩)
    have h1 := (hm ⟨c, hck⟩).2 (hR φ ⟨c, hck⟩ hc)
    ext x
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq, ← hφ, ← hc, mem_Gal.1 h1 x x.2]

lemma exists_normal (N : Fld) [FiniteDimensional ℚ N] :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ N ≤ N' ∧ ∀ g : G, ∀ h ∈ Gal N', g * h * g⁻¹ ∈ Gal N' := by
  refine ⟨IntermediateField.normalClosure ℚ N Qb, inferInstance,
    IntermediateField.le_normalClosure N, fun g h hh => ?_⟩
  have : IsGalois ℚ (IntermediateField.normalClosure ℚ N Qb) :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
      to_normal := normalClosure.normal ℚ N Qb }
  exact ((InfiniteGalois.normal_iff_isGalois _).2 this).conj_mem h hh g

lemma Gal_sup (k k' : Fld) : Gal (k ⊔ k') = Gal k ⊓ Gal k' := IntermediateField.fixingSubgroup_sup

lemma fd_adjoin (y : Qb) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {y}) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)

lemma mem_Gal_adjoin {y : Qb} {g : G} : g ∈ Gal (IntermediateField.adjoin ℚ {y}) ↔ g y = y := by
  refine ⟨fun h => mem_Gal.1 h y (IntermediateField.mem_adjoin_simple_self ℚ y), fun h => ?_⟩
  have : IntermediateField.adjoin ℚ {y} ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (Subgroup.zpowers_le_of_mem (H := MulAction.stabilizer G y) h) hf
  exact (IntermediateField.le_iff_le _ _).1 this (Subgroup.mem_zpowers g)

lemma exists_places (k : Fld) [NumberField k] (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 k)), ∀ v, v ∈ S ↔ ∃ p ∈ B, (p : 𝓞 k) ∈ v.asIdeal := by
  have : {v : HeightOneSpectrum (𝓞 k) | ∃ p ∈ B, (p : 𝓞 k) ∈ v.asIdeal}.Finite := by
    refine (B.finite_toSet.biUnion fun p hp => Ideal.finite_factors
      (I := Ideal.span {(p : 𝓞 k)}) (by simpa using (hB p hp).ne_zero)).subset ?_
    rintro v ⟨p, hp, h⟩
    simp only [Set.mem_iUnion]
    exact ⟨p, hp, Ideal.dvd_span_singleton.2 h⟩
  exact ⟨this.toFinset, fun v => by simp⟩

lemma prime_unique {R : Type} [CommRing R] {P : Ideal R} (hP : P ≠ ⊤) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (h1 : (p : R) ∈ P) (h2 : (q : R) ∈ P) : p = q := by
  by_contra h
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := R) ((Nat.coprime_primes hp hq).2 h)
  exact hP ((Ideal.eq_top_iff_one _).2 (e ▸ P.add_mem (P.mul_mem_left _ h1) (P.mul_mem_left _ h2)))

lemma exists_prime_mem {P : Ideal Zb} [hP : P.IsPrime] {n : ℕ} (hn : n ≠ 0) (h : (n : Zb) ∈ P) :
    ∃ p ∈ n.primeFactors, (p : Zb) ∈ P := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one => exact (hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h))).elim
  | prime p hp => exact ⟨p, by simp [hp, hp.ne_zero], h⟩
  | mul a b ha hb =>
    have := mul_ne_zero_iff.1 hn
    rw [Nat.cast_mul] at h
    rw [Nat.primeFactors_mul this.1 this.2]
    rcases hP.mem_or_mem h with h | h
    · obtain ⟨p, h1, h2⟩ := ha this.1 h; exact ⟨p, Finset.mem_union_left _ h1, h2⟩
    · obtain ⟨p, h1, h2⟩ := hb this.2 h; exact ⟨p, Finset.mem_union_right _ h1, h2⟩

lemma exists_prime_under (P : Ideal Zb) [hP : P.IsMaximal] : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := by
  have := nf ⊥
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (under_ne_bot ⊥ P)
  obtain ⟨n, hn, hd⟩ := exists_nat_dvd (algebraMap _ Zb x) (fun h => hx0 (by
    apply NumberField.RingOfIntegers.ext
    have := congrArg (fun y : Zb => (y : Qb)) h
    exact Subtype.ext this))
  obtain ⟨p, h1, h2⟩ := exists_prime_mem hn (P.mem_of_dvd hd hx)
  exact ⟨p, Nat.prime_of_mem_primeFactors h1, h2⟩

end CharactersWithLocalConditions
end
section

open scoped NumberField Pointwise
open IsDedekindDomain

namespace CharactersWithLocalConditions

def GaloisFixingSubgroupOfAlgebra (K : Type) [Field K] [Algebra K Qb] : Subgroup G where
  carrier := {g | ∀ x : K, g (algebraMap K Qb x) = algebraMap K Qb x}
  mul_mem' ha hb x := by rw [AlgEquiv.mul_apply, hb, ha]
  one_mem' _ := rfl
  inv_mem' {g} hg x := by
    conv_lhs => rw [← hg x, ← AlgEquiv.mul_apply, inv_mul_cancel]
    rfl

section
variable (K N : Type) [Field K] [Field N] [NumberField K] [NumberField N] [Algebra K N]
  [Algebra K Qb] [Algebra N Qb] [IsScalarTower K N Qb]

omit [NumberField K] [NumberField N] in
lemma galoisFixingSubgroupOfAlgebra_le : GaloisFixingSubgroupOfAlgebra N ≤ GaloisFixingSubgroupOfAlgebra K := fun g hg x => by
  rw [IsScalarTower.algebraMap_apply K N Qb, hg]

noncomputable def toK : GaloisFixingSubgroupOfAlgebra K →* (Qb ≃ₐ[K] Qb) where
  toFun g := AlgEquiv.ofRingEquiv (f := g.1.toRingEquiv) g.2
  map_one' := rfl
  map_mul' _ _ := rfl

lemma exists_fld : ∃ N₀ : Fld, Gal N₀ = GaloisFixingSubgroupOfAlgebra N ∧
    (∀ a : 𝓞 N₀, ∃ b : 𝓞 N, algebraMap _ Zb a = algebraMap _ Zb b) ∧
    ∀ b : 𝓞 N, ∃ a : 𝓞 N₀, algebraMap _ Zb a = algebraMap _ Zb b := by
  let f : N →ₐ[ℚ] Qb := (algebraMap N Qb).toRatAlgHom
  refine ⟨f.fieldRange, ?_, fun a => ?_, fun b => exists_alg _ ⟨b, rfl⟩⟩
  · ext g; rw [mem_Gal]
    exact ⟨fun h x => h _ ⟨x, rfl⟩, fun h _ ⟨x, e⟩ => e ▸ h x⟩
  · obtain ⟨x, hx⟩ := (a : f.fieldRange).2
    have hi : IsIntegral ℤ x := by
      rw [← isIntegral_algHom_iff (f.restrictScalars ℤ) f.injective]
      exact (show f x = _ from hx) ▸ (algebraMap _ Zb a).2
    exact ⟨⟨x, hi⟩, NumberField.RingOfIntegers.ext hx.symm⟩

lemma cards [IsGalois K N] (P : Ideal Zb) [P.IsMaximal] :
    (P.under (𝓞 N)).ramificationIdx (𝓞 K) = (GaloisFixingSubgroupOfAlgebra N).relIndex (Ine P ⊓ GaloisFixingSubgroupOfAlgebra K) ∧
    (P.under (𝓞 N)).ramificationIdx (𝓞 K) * (P.under (𝓞 N)).inertiaDeg (𝓞 K) =
      (GaloisFixingSubgroupOfAlgebra N).relIndex (Dec P ⊓ GaloisFixingSubgroupOfAlgebra K) := by
  have : IsGalois K Qb := IsGalois.tower_top_of_isGalois ℚ K Qb
  obtain ⟨N₀, hN, h1, h2⟩ := exists_fld N
  let ρ : GaloisFixingSubgroupOfAlgebra K →* (N ≃ₐ[K] N) := (AlgEquiv.restrictNormalHom N).comp (toK K)
  have hρ : ∀ (g : GaloisFixingSubgroupOfAlgebra K) (x : N), algebraMap N Qb (ρ g x) = g.1 (algebraMap N Qb x) :=
    fun g x => AlgEquiv.restrictNormal_commutes (toK K g) N x
  have hρ' : ∀ (g : GaloisFixingSubgroupOfAlgebra K) (x : 𝓞 N), algebraMap _ Zb (ρ g • x) = g.1 • algebraMap _ Zb x :=
    fun g x => NumberField.RingOfIntegers.ext (hρ g x)
  have hs : Function.Surjective ρ := fun s => by
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := N) Qb s
    exact ⟨⟨g.restrictScalars ℚ, g.commutes⟩, rfl⟩
  have hk : ρ.ker = (GaloisFixingSubgroupOfAlgebra N).subgroupOf (GaloisFixingSubgroupOfAlgebra K) := by
    ext g
    refine ⟨fun h x => ?_, fun h => AlgEquiv.ext fun x => (algebraMap N Qb).injective ?_⟩
    · exact (hρ g x).symm.trans (by rw [show ρ g = 1 from h]; rfl)
    · rw [hρ]; exact h x
  have hc : ∀ J : Subgroup G, Nat.card ((J.subgroupOf (GaloisFixingSubgroupOfAlgebra K)).map ρ) =
      (GaloisFixingSubgroupOfAlgebra N).relIndex (J ⊓ GaloisFixingSubgroupOfAlgebra K) := fun J => by
    rw [← Subgroup.relIndex_ker, hk, ← Subgroup.inf_subgroupOf_right J,
      Subgroup.relIndex_subgroupOf inf_le_right]
  have hmul : ∀ (g : GaloisFixingSubgroupOfAlgebra K) (h : G) (hh : h ∈ Gal N₀),
      ρ ⟨g * h, mul_mem g.2 (galoisFixingSubgroupOfAlgebra_le K N (hN ▸ hh))⟩ = ρ g := fun g h hh => by
    have : (⟨h, galoisFixingSubgroupOfAlgebra_le K N (hN ▸ hh)⟩ : GaloisFixingSubgroupOfAlgebra K) ∈ ρ.ker := by rw [hk]; exact (hN ▸ hh : h ∈ GaloisFixingSubgroupOfAlgebra N)
    exact (map_mul ρ g ⟨h, _⟩).trans (by rw [show ρ _ = 1 from this, mul_one])
  set Q := P.under (𝓞 N)
  have hI : ((Ine P).subgroupOf (GaloisFixingSubgroupOfAlgebra K)).map ρ = Q.inertia (N ≃ₐ[K] N) := by
    ext s
    constructor
    · rintro ⟨g, hg, rfl⟩ x
      change algebraMap _ Zb _ ∈ P
      rw [map_sub, hρ']; exact hg _
    · intro h
      obtain ⟨g, rfl⟩ := hs s
      obtain ⟨n, hn, hi⟩ := exists_mul_mem_inertia₄ N₀ P g (fun a => by
        obtain ⟨b, e⟩ := h1 a
        rw [e, ← hρ', ← map_sub]; exact h b)
      exact ⟨_, hi, hmul g n hn⟩
  have hmem : ∀ (g : GaloisFixingSubgroupOfAlgebra K) (x : 𝓞 N), x ∈ ρ g • Q ↔ algebraMap _ Zb x ∈ g.1 • P := fun g x => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      ← map_inv]
    change algebraMap _ Zb _ ∈ P ↔ _
    rw [hρ']; rfl
  have hD : ((Dec P).subgroupOf (GaloisFixingSubgroupOfAlgebra K)).map ρ = MulAction.stabilizer (N ≃ₐ[K] N) Q := by
    ext s
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [MulAction.mem_stabilizer_iff]
      ext x; rw [hmem, show g.1 • P = P from hg]; rfl
    · intro h
      obtain ⟨g, rfl⟩ := hs s
      have e : P.under (𝓞 N₀) = (g.1⁻¹ • P).under (𝓞 N₀) := by
        ext a
        obtain ⟨b, e⟩ := h1 a
        have := hmem g⁻¹ b
        rw [map_inv, MulAction.mem_stabilizer_iff.1 (inv_mem h)] at this
        change algebraMap _ Zb a ∈ P ↔ algebraMap _ Zb a ∈ g.1⁻¹ • P
        rw [e]; exact this
      obtain ⟨n, hn, hi⟩ := trans_primes N₀ P _ e
      have hd : g.1 * n ∈ Dec P := by rw [mem_Dec, mul_smul, ← hi, smul_inv_smul]
      exact ⟨⟨g * n, mul_mem g.2 (galoisFixingSubgroupOfAlgebra_le K N (hN ▸ hn))⟩, hd, hmul g n hn⟩
  have : Q.IsMaximal := Ideal.IsMaximal.under _ P
  let p := Q.under (𝓞 K)
  have : p.IsMaximal := Ideal.IsMaximal.under _ Q
  have : Finite (𝓞 K ⧸ p) := Ideal.finiteQuotientOfFreeOfNeBot _
    (Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (NumberField.RingOfIntegers.not_isField K))
  have e1 := Ideal.card_inertia_eq_ramificationIdxIn (G := N ≃ₐ[K] N) p Q
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p Q (N ≃ₐ[K] N)] at e1
  have e2 := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := N ≃ₐ[K] N) p Q
  rw [← hc, ← hc, hI, hD, e2, e1]
  exact ⟨rfl, rfl⟩

theorem dict (P : Ideal Zb) [P.IsMaximal] :
    ((P.under (𝓞 N)).ramificationIdx (𝓞 K) = 1 ↔ Ine P ⊓ GaloisFixingSubgroupOfAlgebra K ≤ GaloisFixingSubgroupOfAlgebra N) ∧
    ((P.under (𝓞 N)).ramificationIdx (𝓞 K) = 1 ∧ (P.under (𝓞 N)).inertiaDeg (𝓞 K) = 1 ↔
      Dec P ⊓ GaloisFixingSubgroupOfAlgebra K ≤ GaloisFixingSubgroupOfAlgebra N) := by
  have : IsGalois K Qb := IsGalois.tower_top_of_isGalois ℚ K Qb
  let M := IntermediateField.normalClosure K N Qb
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := NumberField.mk
  have : IsGalois K M :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
      to_normal := normalClosure.normal K N Qb }
  have : IsGalois N M := IsGalois.tower_top_of_isGalois K N M
  obtain ⟨a1, a2⟩ := cards K M P
  obtain ⟨b1, b2⟩ := cards N M P
  have : (P.under (𝓞 M)).LiesOver (P.under (𝓞 N)) := ⟨by simp only [Ideal.under_under]⟩
  have : (P.under (𝓞 M)).IsMaximal := Ideal.IsMaximal.under _ P
  have t1 := Ideal.ramificationIdx_tower (R := 𝓞 K) (P.under (𝓞 N)) (P.under (𝓞 M))
  have t2 := Ideal.inertiaDeg_tower (R := 𝓞 K) (P.under (𝓞 N)) (P.under (𝓞 M))
  have p1 := Ideal.ramificationIdx_pos (R := 𝓞 N) (P.under (𝓞 M))
  have p2 := Ideal.inertiaDeg_pos (R := 𝓞 N) (P.under (𝓞 M))
  have key : ∀ J : Subgroup G, (GaloisFixingSubgroupOfAlgebra M).relIndex (J ⊓ GaloisFixingSubgroupOfAlgebra N) * (GaloisFixingSubgroupOfAlgebra N).relIndex (J ⊓ GaloisFixingSubgroupOfAlgebra K) =
      (GaloisFixingSubgroupOfAlgebra M).relIndex (J ⊓ GaloisFixingSubgroupOfAlgebra K) := fun J => by
    have := Subgroup.relIndex_inf_mul_relIndex (GaloisFixingSubgroupOfAlgebra M) (GaloisFixingSubgroupOfAlgebra N) (J ⊓ GaloisFixingSubgroupOfAlgebra K)
    rwa [inf_eq_left.2 (galoisFixingSubgroupOfAlgebra_le N M), inf_left_comm, inf_eq_left.2 (galoisFixingSubgroupOfAlgebra_le K N)] at this
  have k1 := key (Ine P)
  have k2 := key (Dec P)
  rw [← a1, ← b1, t1, mul_comm] at k1
  rw [← a2, ← b2, t1, t2, mul_mul_mul_comm, mul_comm] at k2
  rw [← Subgroup.relIndex_eq_one, ← Subgroup.relIndex_eq_one,
    Nat.eq_of_mul_eq_mul_right p1 k1, Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p1 p2) k2, mul_eq_one]
  exact ⟨Iff.rfl, Iff.rfl⟩

end

lemma galoisFixingSubgroupOfAlgebra_eq_gal (k : Fld) : GaloisFixingSubgroupOfAlgebra k = Gal k := by
  ext g; rw [mem_Gal]; exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.2⟩

theorem unramAt_iff (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] :
    UnramAt P k ↔ (P.under (𝓞 k)).ramificationIdx (𝓞 ℚ) = 1 := by
  have : GaloisFixingSubgroupOfAlgebra ℚ = ⊤ := eq_top_iff.2 fun g _ x => g.commutes x
  rw [(dict ℚ k P).1, this, inf_top_eq, galoisFixingSubgroupOfAlgebra_eq_gal]; rfl

theorem splitAt_iff {k N : Fld} [NumberField k] [FiniteDimensional ℚ N]
    (P : Ideal Zb) [P.IsMaximal] :
    SplitAt P k N ↔
      (P.under (𝓞 (IntermediateField.extendScalars (le_sup_left : k ≤ k ⊔ N)))).ramificationIdx
        (𝓞 k) = 1 ∧
      (P.under (𝓞 (IntermediateField.extendScalars (le_sup_left : k ≤ k ⊔ N)))).inertiaDeg
        (𝓞 k) = 1 := by
  have : FiniteDimensional ℚ (IntermediateField.extendScalars (le_sup_left : k ≤ k ⊔ N)) :=
    (inferInstance : FiniteDimensional ℚ (k ⊔ N : Fld))
  have : NumberField (IntermediateField.extendScalars (le_sup_left : k ≤ k ⊔ N)) := NumberField.mk
  have e : GaloisFixingSubgroupOfAlgebra (IntermediateField.extendScalars (le_sup_left : k ≤ k ⊔ N)) = Gal (k ⊔ N) :=
    galoisFixingSubgroupOfAlgebra_eq_gal (k ⊔ N)
  rw [(dict k _ P).2, galoisFixingSubgroupOfAlgebra_eq_gal, e, Gal_sup, le_inf_iff, and_iff_right inf_le_right]; rfl

end CharactersWithLocalConditions
end
