import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.AbsoluteGaloisGroup
open scoped NumberField Pointwise
open IsDedekindDomain
noncomputable section
namespace ArtinSoluble.FrobeniusInertiaGalois₂
abbrev G : Type := Qb ≃ₐ[ℚ] Qb
abbrev Fld : Type := IntermediateField ℚ Qb
noncomputable def Gal (k : Fld) : Subgroup G := k.fixingSubgroup
noncomputable def Dec (P : Ideal AlgebraicIntegers₃) : Subgroup G := MulAction.stabilizer G P
noncomputable def Ine (P : Ideal AlgebraicIntegers₃) : Subgroup G := P.inertia G
def GalOver (k N : Fld) : Prop := k ≤ N ∧ ∀ g ∈ Gal k, ∀ h ∈ Gal N, g * h * g⁻¹ ∈ Gal N
def IsFrob (k : Fld) (P : Ideal AlgebraicIntegers₃) (g : G) : Prop :=
  g ∈ Gal k ∧ ∀ x : AlgebraicIntegers₃, g • x - x ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) ∈ P
def UnramAt (P : Ideal AlgebraicIntegers₃) (k : Fld) : Prop := Ine P ≤ Gal k
noncomputable def ord {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) (u : kˣ) : ℤ :=
  - WithZero.log (v.valuation k (u : k))

lemma mem_Gal {k : Fld} {g : G} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := by
  simp [Gal, IntermediateField.mem_fixingSubgroup_iff]

lemma Gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k :=
  fun _ hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (h hx)

lemma mem_of_fixed {k : Fld} {x : Qb} (h : ∀ g ∈ Gal k, g x = x) : x ∈ k := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  exact h

lemma coe_smul (g : G) (x : AlgebraicIntegers₃) : ((g • x : AlgebraicIntegers₃) : Qb) = g (x : Qb) := rfl

lemma coe_alg (k : Fld) (a : 𝓞 k) : ((algebraMap (𝓞 k) AlgebraicIntegers₃ a : AlgebraicIntegers₃) : Qb) = ((a : k) : Qb) := rfl

lemma smul_alg {k : Fld} {g : G} (hg : g ∈ Gal k) (a : 𝓞 k) :
    g • algebraMap (𝓞 k) AlgebraicIntegers₃ a = algebraMap (𝓞 k) AlgebraicIntegers₃ a := by
  apply NumberField.RingOfIntegers.ext
  rw [coe_smul, coe_alg]; exact mem_Gal.1 hg _ (a : k).2

lemma exists_alg {k : Fld} (x : AlgebraicIntegers₃) (hx : (x : Qb) ∈ k) : ∃ a : 𝓞 k, algebraMap (𝓞 k) AlgebraicIntegers₃ a = x := by
  have hi : IsIntegral ℤ (⟨x, hx⟩ : k) :=
    (isIntegral_algHom_iff (k.val.restrictScalars ℤ) k.val.injective).1 x.2
  exact ⟨⟨⟨x, hx⟩, hi⟩, NumberField.RingOfIntegers.ext rfl⟩

instance commGal (k : Fld) : SMulCommClass (Gal k) (𝓞 k) AlgebraicIntegers₃ :=
  ⟨fun g a x => by
    rw [Algebra.smul_def, Algebra.smul_def, Subgroup.smul_def, Subgroup.smul_def, smul_mul',
      smul_alg g.2]⟩

instance invGal (k : Fld) : Algebra.IsInvariant (𝓞 k) AlgebraicIntegers₃ (Gal k) :=
  ⟨fun x hx => exists_alg x (mem_of_fixed fun g hg => congrArg (fun y : AlgebraicIntegers₃ => (y : Qb)) (hx ⟨g, hg⟩))⟩

lemma isClosed_Gal (k : Fld) : IsClosed (Gal k : Set G) := InfiniteGalois.fixingSubgroup_isClosed k

lemma isOpen_Gal (k : Fld) [FiniteDimensional ℚ k] : IsOpen (Gal k : Set G) :=
  IntermediateField.fixingSubgroup_isOpen k

instance compGal (k : Fld) : CompactSpace (Gal k) :=
  isCompact_iff_compactSpace.1 (isClosed_Gal k).isCompact

lemma contGal (k : Fld) : @ContinuousSMul (Gal k) AlgebraicIntegers₃ _ _ ⊥ := by
  letI : TopologicalSpace AlgebraicIntegers₃ := ⊥
  haveI : DiscreteTopology AlgebraicIntegers₃ := ⟨rfl⟩
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro x
  have h := stabilizer_isOpen_of_isIntegral (K := ℚ) (L := Qb) (x : Qb)
  have := h.preimage (continuous_subtype_val (p := fun g => g ∈ Gal k))
  convert this using 1
  ext g
  simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_preimage]
  exact ⟨fun h => congrArg (fun y : AlgebraicIntegers₃ => (y : Qb)) h, fun h => NumberField.RingOfIntegers.ext h⟩

lemma trans_primes (k : Fld) (P Q : Ideal AlgebraicIntegers₃) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) : ∃ g ∈ Gal k, Q = g • P := by
  letI : TopologicalSpace AlgebraicIntegers₃ := ⊥
  haveI : DiscreteTopology AlgebraicIntegers₃ := ⟨rfl⟩
  haveI := contGal k
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := Gal k) P Q h
  exact ⟨g, g.2, hg⟩

lemma mem_Dec {P : Ideal AlgebraicIntegers₃} {g : G} : g ∈ Dec P ↔ g • P = P := Iff.rfl

lemma mem_Ine {P : Ideal AlgebraicIntegers₃} {g : G} : g ∈ Ine P ↔ ∀ x, g • x - x ∈ P := Iff.rfl

lemma smul_mem_iff_of_Dec {P : Ideal AlgebraicIntegers₃} {g : G} (hg : g ∈ Dec P) (x : AlgebraicIntegers₃) :
    g • x ∈ P ↔ x ∈ P := by
  conv_lhs => rw [← mem_Dec.1 hg]
  exact Ideal.smul_mem_pointwise_smul_iff

lemma mem_Dec_of {P : Ideal AlgebraicIntegers₃} {g : G} (h : ∀ x, g • x ∈ P ↔ x ∈ P) : g ∈ Dec P := by
  rw [mem_Dec]; ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← h, smul_inv_smul]

lemma Ine_le_Dec (P : Ideal AlgebraicIntegers₃) : Ine P ≤ Dec P := fun g hg => mem_Dec_of fun x =>
  ⟨fun h => by simpa using P.sub_mem h (hg x), fun h => by simpa using P.add_mem (hg x) h⟩

lemma surj_res (k : Fld) (P : Ideal AlgebraicIntegers₃) [P.IsPrime] (σ : (AlgebraicIntegers₃ ⧸ P) ≃+* (AlgebraicIntegers₃ ⧸ P))
    (hσ : ∀ a : 𝓞 k, σ (Ideal.Quotient.mk P (algebraMap _ _ a)) =
      Ideal.Quotient.mk P (algebraMap _ _ a)) :
    ∃ g ∈ Gal k, g ∈ Dec P ∧ ∀ x, Ideal.Quotient.mk P (g • x) = σ (Ideal.Quotient.mk P x) := by
  letI : TopologicalSpace AlgebraicIntegers₃ := ⊥
  haveI : DiscreteTopology AlgebraicIntegers₃ := ⟨rfl⟩
  haveI := contGal k
  let σ' : (AlgebraicIntegers₃ ⧸ P) ≃ₐ[𝓞 k ⧸ P.under (𝓞 k)] (AlgebraicIntegers₃ ⧸ P) :=
    AlgEquiv.ofRingEquiv (f := σ) (fun a => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact hσ a)
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal k)
    (P.under (𝓞 k)) P σ'
  refine ⟨g.1.1, g.1.2, g.2, fun x => ?_⟩
  have := congrArg (fun f => f (Ideal.Quotient.mk P x)) hg
  simp only [Ideal.Quotient.stabilizerHom_apply] at this
  exact this

noncomputable def resAut (P : Ideal AlgebraicIntegers₃) (g : G) (hg : g ∈ Dec P) : (AlgebraicIntegers₃ ⧸ P) ≃+* (AlgebraicIntegers₃ ⧸ P) :=
  Ideal.quotientEquiv P P (MulSemiringAction.toRingEquiv G AlgebraicIntegers₃ g) (by
    have := mem_Dec.1 hg
    exact this.symm)

lemma resAut_mk (P : Ideal AlgebraicIntegers₃) (g : G) (hg : g ∈ Dec P) (x : AlgebraicIntegers₃) :
    resAut P g hg (Ideal.Quotient.mk P x) = Ideal.Quotient.mk P (g • x) := rfl

lemma exists_mul_mem_inertia₃ (N : Fld) (P : Ideal AlgebraicIntegers₃) [P.IsPrime] (g : G)
    (hg : ∀ a : 𝓞 N, g • algebraMap (𝓞 N) AlgebraicIntegers₃ a - algebraMap (𝓞 N) AlgebraicIntegers₃ a ∈ P) :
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


lemma nf (k : Fld) [FiniteDimensional ℚ k] : NumberField k := NumberField.mk

instance under_max (k : Fld) (P : Ideal AlgebraicIntegers₃) [P.IsMaximal] : (P.under (𝓞 k)).IsMaximal :=
  Ideal.IsMaximal.under (𝓞 k) P

lemma under_ne_bot (k : Fld) [NumberField k] (P : Ideal AlgebraicIntegers₃) [P.IsMaximal] : P.under (𝓞 k) ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (NumberField.RingOfIntegers.not_isField k)

noncomputable def placeUnder₆ (k : Fld) [NumberField k] (P : Ideal AlgebraicIntegers₃) [P.IsMaximal] :
    HeightOneSpectrum (𝓞 k) := ⟨P.under (𝓞 k), inferInstance, under_ne_bot k P⟩

lemma nat_mem_under (k : Fld) (P : Ideal AlgebraicIntegers₃) (n : ℕ) : (n : 𝓞 k) ∈ P.under (𝓞 k) ↔ (n : AlgebraicIntegers₃) ∈ P := by
  simp [Ideal.under, Ideal.mem_comap]

attribute [local instance] Ideal.Quotient.field

lemma frob_pow {k : Fld} {P : Ideal AlgebraicIntegers₃} {φ : G} (h : IsFrob k P φ) (j : ℕ) (x : AlgebraicIntegers₃) :
    Ideal.Quotient.mk P (φ ^ j • x) =
      Ideal.Quotient.mk P x ^ (Nat.card (𝓞 k ⧸ P.under (𝓞 k)) ^ j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_smul, Ideal.Quotient.eq.2 (h.2 _), map_pow, ih, ← pow_mul, pow_succ]

lemma frob_Dec {k : Fld} [NumberField k] {P : Ideal AlgebraicIntegers₃} [P.IsMaximal] {φ : G} (h : IsFrob k P φ) :
    φ ∈ Dec P := by
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  refine mem_Dec_of fun x => ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
    Ideal.Quotient.eq.2 (h.2 _), map_pow, pow_eq_zero_iff Nat.card_pos.ne']

lemma exists_frob (k : Fld) [NumberField k] (P : Ideal AlgebraicIntegers₃) [P.IsMaximal] : ∃ φ, IsFrob k P φ := by
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  let _ := Fintype.ofFinite (𝓞 k ⧸ P.under (𝓞 k))
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 k ⧸ P.under (𝓞 k)) (AlgebraicIntegers₃ ⧸ P)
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
    {P : Ideal AlgebraicIntegers₃} [P.IsMaximal] {φ : G} (h : IsFrob k P φ) {g : G} (hg : g ∈ Gal k)
    (hD : g ∈ Dec P) : ∃ j : ℕ, ∃ i ∈ Ine P ⊓ Gal k, ∃ n ∈ Gal N, g = φ ^ j * i * n := by
  have := nf N
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  have : Finite (𝓞 N ⧸ P.under (𝓞 N)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot N P)
  let σ : (AlgebraicIntegers₃ ⧸ P) ≃ₐ[𝓞 k ⧸ P.under (𝓞 k)] (AlgebraicIntegers₃ ⧸ P) :=
    AlgEquiv.ofRingEquiv (f := resAut P g hD) (fun a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      change resAut P g hD (Ideal.Quotient.mk P (algebraMap _ _ a)) = _
      rw [resAut_mk, smul_alg hg]; rfl)
  obtain ⟨j, hj⟩ := aut_eq_frob σ _
    (Set.finite_range (algebraMap (𝓞 N ⧸ P.under (𝓞 N)) (AlgebraicIntegers₃ ⧸ P)))
  have hφ : φ ^ j ∈ Dec P := pow_mem (frob_Dec h) j
  obtain ⟨n, hn, hi⟩ := exists_mul_mem_inertia₃ N P ((φ ^ j)⁻¹ * g) (fun a => by
    rw [← smul_mem_iff_of_Dec hφ, smul_sub, mul_smul, smul_inv_smul, ← Ideal.Quotient.eq,
      frob_pow h]
    exact hj _ ⟨Ideal.Quotient.mk _ a, rfl⟩)
  refine ⟨j, _, ⟨hi, ?_⟩, n⁻¹, inv_mem hn, by group⟩
  exact (Gal k).mul_mem (mul_mem (inv_mem (pow_mem h.1 j)) hg) (Gal_anti hkN hn)

lemma exists_nat_dvd (x : AlgebraicIntegers₃) (hx : x ≠ 0) : ∃ n : ℕ, n ≠ 0 ∧ x ∣ (n : AlgebraicIntegers₃) := by
  have h := Ideal.comap_ne_bot_of_integral_mem (R := ℤ) hx (Ideal.mem_span_singleton_self x)
    (Algebra.IsIntegral.isIntegral x)
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨n.natAbs, by simpa using hn0, ?_⟩
  rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hn
  rcases Int.natAbs_eq n with e | e
  · rw [e] at hn; simpa using hn
  · rw [e] at hn; simpa using hn

lemma finite_orbit (x : AlgebraicIntegers₃) : (Set.range fun g : G => g • x).Finite := by
  have hx : IsIntegral ℚ (x : Qb) := Algebra.IsIntegral.isIntegral _
  refine Set.Finite.of_finite_image (f := fun y : AlgebraicIntegers₃ => (y : Qb))
    ((Polynomial.rootSet_finite (minpoly ℚ (x : Qb)) Qb).subset ?_)
    (fun a _ b _ h => NumberField.RingOfIntegers.ext h)
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero hx, ?_⟩
  change Polynomial.aeval (g (x : Qb)) _ = 0
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

lemma ram_one (x : AlgebraicIntegers₃) : ∃ n : ℕ, n ≠ 0 ∧ ∀ P : Ideal AlgebraicIntegers₃, (n : AlgebraicIntegers₃) ∉ P → ∀ g ∈ Ine P, g • x = x := by
  classical
  have : ∀ y : AlgebraicIntegers₃, ∃ n : ℕ, n ≠ 0 ∧ (y ≠ x → (y - x) ∣ (n : AlgebraicIntegers₃)) := fun y => by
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
    ∃ n : ℕ, n ≠ 0 ∧ ∀ P : Ideal AlgebraicIntegers₃, (n : AlgebraicIntegers₃) ∉ P → Ine P ≤ Gal k := by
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
      exact congrArg (fun y : AlgebraicIntegers₃ => (y : Qb)) this
  have h2 : (g.toLinearMap ∘ₗ k.val.toLinearMap) = k.val.toLinearMap :=
    (NumberField.integralBasis k).ext h1
  exact congrArg (fun f => f (⟨x, hx⟩ : k)) h2


end ArtinSoluble.FrobeniusInertiaGalois₂
