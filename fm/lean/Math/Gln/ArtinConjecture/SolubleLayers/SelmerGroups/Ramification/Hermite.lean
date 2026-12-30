import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.KummerInertia
open scoped NumberField Pointwise
open IsDedekindDomain
noncomputable section
namespace ArtinSoluble.FrobeniusInertiaGalois₂

def FixingSubgroupOfImage (K : Type) [Field K] [Algebra K Qb] : Subgroup G where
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
lemma fixingSubgroupOfImage_le : FixingSubgroupOfImage N ≤ FixingSubgroupOfImage K := fun g hg x => by
  rw [IsScalarTower.algebraMap_apply K N Qb, hg]

noncomputable def toK : FixingSubgroupOfImage K →* (Qb ≃ₐ[K] Qb) where
  toFun g := AlgEquiv.ofRingEquiv (f := g.1.toRingEquiv) g.2
  map_one' := rfl
  map_mul' _ _ := rfl

lemma exists_fld : ∃ N₀ : Fld, Gal N₀ = FixingSubgroupOfImage N ∧
    (∀ a : 𝓞 N₀, ∃ b : 𝓞 N, algebraMap _ AlgebraicIntegers₃ a = algebraMap _ AlgebraicIntegers₃ b) ∧
    ∀ b : 𝓞 N, ∃ a : 𝓞 N₀, algebraMap _ AlgebraicIntegers₃ a = algebraMap _ AlgebraicIntegers₃ b := by
  let f : N →ₐ[ℚ] Qb := (algebraMap N Qb).toRatAlgHom
  refine ⟨f.fieldRange, ?_, fun a => ?_, fun b => exists_alg _ ⟨b, rfl⟩⟩
  · ext g; rw [mem_Gal]
    exact ⟨fun h x => h _ ⟨x, rfl⟩, fun h _ ⟨x, e⟩ => e ▸ h x⟩
  · obtain ⟨x, hx⟩ := (a : f.fieldRange).2
    have hi : IsIntegral ℤ x := by
      rw [← isIntegral_algHom_iff (f.restrictScalars ℤ) f.injective]
      exact (show f x = _ from hx) ▸ (algebraMap _ AlgebraicIntegers₃ a).2
    exact ⟨⟨x, hi⟩, NumberField.RingOfIntegers.ext hx.symm⟩

lemma cards [IsGalois K N] (P : Ideal AlgebraicIntegers₃) [P.IsMaximal] :
    (P.under (𝓞 N)).ramificationIdx (𝓞 K) = (FixingSubgroupOfImage N).relIndex (Ine P ⊓ FixingSubgroupOfImage K) ∧
    (P.under (𝓞 N)).ramificationIdx (𝓞 K) * (P.under (𝓞 N)).inertiaDeg (𝓞 K) =
      (FixingSubgroupOfImage N).relIndex (Dec P ⊓ FixingSubgroupOfImage K) := by
  have : IsGalois K Qb := IsGalois.tower_top_of_isGalois ℚ K Qb
  obtain ⟨N₀, hN, h1, h2⟩ := exists_fld N
  let ρ : FixingSubgroupOfImage K →* (N ≃ₐ[K] N) := (AlgEquiv.restrictNormalHom N).comp (toK K)
  have hρ : ∀ (g : FixingSubgroupOfImage K) (x : N), algebraMap N Qb (ρ g x) = g.1 (algebraMap N Qb x) :=
    fun g x => AlgEquiv.restrictNormal_commutes (toK K g) N x
  have hρ' : ∀ (g : FixingSubgroupOfImage K) (x : 𝓞 N), algebraMap _ AlgebraicIntegers₃ (ρ g • x) = g.1 • algebraMap _ AlgebraicIntegers₃ x :=
    fun g x => NumberField.RingOfIntegers.ext (hρ g x)
  have hs : Function.Surjective ρ := fun s => by
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := N) Qb s
    exact ⟨⟨g.restrictScalars ℚ, g.commutes⟩, rfl⟩
  have hk : ρ.ker = (FixingSubgroupOfImage N).subgroupOf (FixingSubgroupOfImage K) := by
    ext g
    refine ⟨fun h x => ?_, fun h => AlgEquiv.ext fun x => (algebraMap N Qb).injective ?_⟩
    · exact (hρ g x).symm.trans (by rw [show ρ g = 1 from h]; rfl)
    · rw [hρ]; exact h x
  have hc : ∀ J : Subgroup G, Nat.card ((J.subgroupOf (FixingSubgroupOfImage K)).map ρ) =
      (FixingSubgroupOfImage N).relIndex (J ⊓ FixingSubgroupOfImage K) := fun J => by
    rw [← Subgroup.relIndex_ker, hk, ← Subgroup.inf_subgroupOf_right J,
      Subgroup.relIndex_subgroupOf inf_le_right]
  have hmul : ∀ (g : FixingSubgroupOfImage K) (h : G) (hh : h ∈ Gal N₀),
      ρ ⟨g * h, mul_mem g.2 (fixingSubgroupOfImage_le K N (hN ▸ hh))⟩ = ρ g := fun g h hh => by
    have : (⟨h, fixingSubgroupOfImage_le K N (hN ▸ hh)⟩ : FixingSubgroupOfImage K) ∈ ρ.ker := by rw [hk]; exact (hN ▸ hh : h ∈ FixingSubgroupOfImage N)
    exact (map_mul ρ g ⟨h, _⟩).trans (by rw [show ρ _ = 1 from this, mul_one])
  set Q := P.under (𝓞 N)
  have hI : ((Ine P).subgroupOf (FixingSubgroupOfImage K)).map ρ = Q.inertia (N ≃ₐ[K] N) := by
    ext s
    constructor
    · rintro ⟨g, hg, rfl⟩ x
      change algebraMap _ AlgebraicIntegers₃ _ ∈ P
      rw [map_sub, hρ']; exact hg _
    · intro h
      obtain ⟨g, rfl⟩ := hs s
      obtain ⟨n, hn, hi⟩ := exists_mul_mem_inertia₃ N₀ P g (fun a => by
        obtain ⟨b, e⟩ := h1 a
        rw [e, ← hρ', ← map_sub]; exact h b)
      exact ⟨_, hi, hmul g n hn⟩
  have hmem : ∀ (g : FixingSubgroupOfImage K) (x : 𝓞 N), x ∈ ρ g • Q ↔ algebraMap _ AlgebraicIntegers₃ x ∈ g.1 • P := fun g x => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      ← map_inv]
    change algebraMap _ AlgebraicIntegers₃ _ ∈ P ↔ _
    rw [hρ']; rfl
  have hD : ((Dec P).subgroupOf (FixingSubgroupOfImage K)).map ρ = MulAction.stabilizer (N ≃ₐ[K] N) Q := by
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
        change algebraMap _ AlgebraicIntegers₃ a ∈ P ↔ algebraMap _ AlgebraicIntegers₃ a ∈ g.1⁻¹ • P
        rw [e]; exact this
      obtain ⟨n, hn, hi⟩ := trans_primes N₀ P _ e
      have hd : g.1 * n ∈ Dec P := by rw [mem_Dec, mul_smul, ← hi, smul_inv_smul]
      exact ⟨⟨g * n, mul_mem g.2 (fixingSubgroupOfImage_le K N (hN ▸ hn))⟩, hd, hmul g n hn⟩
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

theorem dict (P : Ideal AlgebraicIntegers₃) [P.IsMaximal] :
    ((P.under (𝓞 N)).ramificationIdx (𝓞 K) = 1 ↔ Ine P ⊓ FixingSubgroupOfImage K ≤ FixingSubgroupOfImage N) ∧
    ((P.under (𝓞 N)).ramificationIdx (𝓞 K) = 1 ∧ (P.under (𝓞 N)).inertiaDeg (𝓞 K) = 1 ↔
      Dec P ⊓ FixingSubgroupOfImage K ≤ FixingSubgroupOfImage N) := by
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
  have key : ∀ J : Subgroup G, (FixingSubgroupOfImage M).relIndex (J ⊓ FixingSubgroupOfImage N) * (FixingSubgroupOfImage N).relIndex (J ⊓ FixingSubgroupOfImage K) =
      (FixingSubgroupOfImage M).relIndex (J ⊓ FixingSubgroupOfImage K) := fun J => by
    have := Subgroup.relIndex_inf_mul_relIndex (FixingSubgroupOfImage M) (FixingSubgroupOfImage N) (J ⊓ FixingSubgroupOfImage K)
    rwa [inf_eq_left.2 (fixingSubgroupOfImage_le N M), inf_left_comm, inf_eq_left.2 (fixingSubgroupOfImage_le K N)] at this
  have k1 := key (Ine P)
  have k2 := key (Dec P)
  rw [← a1, ← b1, t1, mul_comm] at k1
  rw [← a2, ← b2, t1, t2, mul_mul_mul_comm, mul_comm] at k2
  rw [← Subgroup.relIndex_eq_one, ← Subgroup.relIndex_eq_one,
    Nat.eq_of_mul_eq_mul_right p1 k1, Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p1 p2) k2, mul_eq_one]
  exact ⟨Iff.rfl, Iff.rfl⟩

end

lemma fixingSubgroupOfImage_eq_gal (k : Fld) : FixingSubgroupOfImage k = Gal k := by
  ext g; rw [mem_Gal]; exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.2⟩

theorem unramAt_iff (k : Fld) [NumberField k] (P : Ideal AlgebraicIntegers₃) [P.IsMaximal] :
    UnramAt P k ↔ (P.under (𝓞 k)).ramificationIdx (𝓞 ℚ) = 1 := by
  have : FixingSubgroupOfImage ℚ = ⊤ := eq_top_iff.2 fun g _ x => g.commutes x
  rw [(dict ℚ k P).1, this, inf_top_eq, fixingSubgroupOfImage_eq_gal]; rfl
def Hermite : Prop :=
  ∀ (k : Fld) (B : Finset ℕ) (n : ℕ), FiniteDimensional ℚ k → ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ Ω : Fld, FiniteDimensional ℚ Ω → k ≤ Ω → k.relfinrank Ω ≤ n →
      (∀ P : Ideal AlgebraicIntegers₃, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal Ω) → Ω ≤ N
open NumberField Module
open scoped Classical

lemma idem_trace {R M : Type} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [IsNoetherianRing R] (f : M →ₗ[R] M)
    (hf : IsIdempotentElem f) (h0 : f ≠ 0) :
    ∃ r : ℕ, 0 < r ∧ r ≤ finrank R M ∧ LinearMap.trace R M f = r := by
  have hp : LinearMap.IsProj (LinearMap.range f) f := LinearMap.IsIdempotentElem.isProj_range f hf
  have hc := hp.isCompl
  let e := Submodule.prodEquivOfIsCompl _ _ hc
  have : Module.Projective R (LinearMap.range f) := Module.Projective.of_split
    (e.toLinearMap ∘ₗ LinearMap.inl R _ _) (LinearMap.fst R _ _ ∘ₗ e.symm.toLinearMap) (by ext; simp)
  have : Module.Projective R (LinearMap.ker f) := Module.Projective.of_split
    (e.toLinearMap ∘ₗ LinearMap.inr R _ _) (LinearMap.snd R _ _ ∘ₗ e.symm.toLinearMap) (by ext; simp)
  have : Module.Free R (LinearMap.range f) := Module.free_of_flat_of_isLocalRing
  have : Module.Free R (LinearMap.ker f) := Module.free_of_flat_of_isLocalRing
  refine ⟨_, Nat.pos_of_ne_zero fun h => h0 ?_, ?_, hp.trace⟩
  · rw [Module.finrank_eq_zero_iff_of_free] at h
    rwa [Submodule.subsingleton_iff_eq_bot, LinearMap.range_eq_bot] at h
  · rw [← e.finrank_eq, Module.finrank_prod]; omega

lemma trace_not_dvd {O : Type} [CommRing O] [Module.Free ℤ O] [Module.Finite ℤ O] {p k : ℕ}
    (hp : p.Prime) (hk : finrank ℤ O ≤ k) {x y : O} (h : x * x - x = (p : O) ^ k * y)
    (hx : ¬ (p : O) ^ k ∣ x) : ¬ (p : ℤ) ^ k ∣ Algebra.trace ℤ O x := by
  have := Fact.mk hp
  have hk0 : k ≠ 0 := by rintro rfl; simp at hx
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk0 hp.one_lt⟩
  have : IsLocalRing (ZMod (p ^ k)) :=
    IsLocalRing.of_surjective' (PadicInt.toZModPow k) (ZMod.ringHom_surjective _)
  let b := Module.Free.chooseBasis ℤ O
  let ψ : O →+* Matrix _ _ (ZMod (p ^ k)) :=
    (Int.castRingHom (ZMod (p ^ k))).mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom
  have h1 : ψ x * ψ x = ψ x := by
    rw [← sub_eq_zero, ← map_mul, ← map_sub, h, map_mul, map_pow, map_natCast, ← Nat.cast_pow,
      ← map_natCast (algebraMap (ZMod (p ^ k)) _), ZMod.natCast_self]; simp
  obtain ⟨r, r0, r1, r2⟩ := idem_trace (Matrix.toLin' (ψ x))
    (by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h1]) (fun e => hx (by
      rw [map_eq_zero_iff _ Matrix.toLin'.injective] at e
      have e1 : ∀ j, (p : O) ^ k ∣ x * b j := fun j => by
        rw [← b.sum_repr (x * b j)]
        refine Finset.dvd_sum fun i _ => ?_
        have := congrFun (congrFun e i) j
        simp only [ψ, RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
          eq_intCast, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.leftMulMatrix_eq_repr_mul,
          ZMod.intCast_zmod_eq_zero_iff_dvd] at this
        obtain ⟨c, hc⟩ := this
        rw [hc, zsmul_eq_mul]; push_cast
        exact (dvd_mul_right _ _).mul_right _
      rw [← mul_one x, ← b.sum_repr 1, Finset.mul_sum]
      exact Finset.dvd_sum fun j _ => by
        rw [mul_smul_comm, zsmul_eq_mul]; exact (e1 j).mul_left _))
  intro hd
  rw [Matrix.trace_toLin'_eq] at r2
  have h2 : (ψ x).trace = ((Algebra.trace ℤ O x : ℤ) : ZMod (p ^ k)) := by
    rw [Algebra.trace_eq_matrix_trace b]; simp [ψ, Matrix.trace]
  rw [h2, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast hd), eq_comm,
    ZMod.natCast_eq_zero_iff] at r2
  rw [Module.finrank_pi, ← Module.finrank_eq_card_chooseBasisIndex] at r1
  have := Nat.le_of_dvd r0 r2
  have := Nat.lt_pow_self (n := k) hp.one_lt
  omega

lemma diff_dvd (K : Type) [Field K] [NumberField K] {N k : ℕ} (hk : finrank ℚ K ≤ k)
    (h : ∀ (P : Ideal (𝓞 K)) (_ : P.IsPrime), ¬ Algebra.IsUnramifiedAt ℤ P →
      ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ (p : 𝓞 K) ∈ P) :
    differentIdeal ℤ (𝓞 K) ∣ Ideal.span {(N : 𝓞 K) ^ k} := by
  rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le differentIdeal_ne_bot]
  intro P hP
  have hPp : P.IsPrime := Ideal.isPrime_of_prime hP
  by_cases hu : Algebra.IsUnramifiedAt ℤ P
  · rw [emultiplicity_eq_zero.2 (not_dvd_differentIdeal_iff.2 hu)]; exact zero_le
  obtain ⟨p, hp, hpN, hpP⟩ := h P hPp hu
  have hne : Ideal.span {(p : 𝓞 K) ^ k} ≠ 0 := by simp [hp.ne_zero]
  obtain ⟨a, Q, hQ, e⟩ := WfDvdMonoid.max_power_factor hne hP.irreducible
  have hmax : P.IsMaximal := hPp.isMaximal hP.ne_zero
  have hk0 : k ≠ 0 := by have := finrank_pos (R := ℚ) (M := K); omega
  have hc : IsCoprime (P ^ a) Q := IsCoprime.pow_left (Ideal.isCoprime_iff_sup_eq.2 (by
    by_contra hc
    exact hQ (Ideal.dvd_iff_le.2 ((hmax.eq_of_le hc le_sup_left) ▸ le_sup_right))))
  obtain ⟨u, hu, x, hx, hux⟩ := Ideal.isCoprime_iff_exists.1 hc
  have ha : a ≠ 0 := by
    rintro rfl
    refine hQ (Ideal.dvd_iff_le.2 ?_)
    rw [pow_zero, one_mul] at e
    rw [← e, Ideal.span_singleton_le_iff_mem]
    exact P.pow_mem_of_mem hpP k (Nat.pos_of_ne_zero hk0)
  have h1 : x * x - x ∈ Ideal.span {(p : 𝓞 K) ^ k} := by
    rw [e, show x * x - x = -(u * x) by linear_combination x * hux]
    exact neg_mem (Ideal.mul_mem_mul hu hx)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 h1
  have h2 := trace_not_dvd hp (by rwa [RingOfIntegers.rank]) hy (fun hd => hPp.ne_top (by
    rw [Ideal.eq_top_iff_one, ← hux]
    exact P.add_mem (Ideal.pow_le_self ha hu)
      (P.mem_of_dvd hd (P.pow_mem_of_mem hpP k (Nat.pos_of_ne_zero hk0)))))
  have h3 := not_dvd_differentIdeal_of_intTrace_not_mem ℤ (p := Ideal.span {(p : ℤ) ^ k}) (P ^ a) Q
    (by rw [← e, Ideal.map_span]; simp) x hx
    (by rwa [Algebra.intTrace_eq_trace, Ideal.mem_span_singleton])
  refine (emultiplicity_lt_iff_not_dvd.2 h3).le.trans (le_emultiplicity_of_pow_dvd ?_)
  refine (Dvd.intro _ e.symm).trans ?_
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow_of_dvd (Nat.cast_dvd_cast hpN) k

lemma unram_int (k : Fld) [NumberField k] (P : Ideal AlgebraicIntegers₃) [P.IsMaximal] (h : Ine P ≤ Gal k) :
    Algebra.IsUnramifiedAt ℤ (P.under (𝓞 k)) := by
  have h1 := (unramAt_iff k P).1 h
  have : Algebra.FormallyUnramified ℤ (𝓞 ℚ) :=
    .of_equiv (AlgEquiv.ofRingEquiv (f := Rat.ringOfIntegersEquiv.symm) (by simp))
  have : Algebra.IsUnramifiedAt (𝓞 ℚ) (P.under (𝓞 k)) := Ideal.ramificationIdx_eq_one_iff.1 h1
  exact Algebra.FormallyUnramified.comp ℤ (𝓞 ℚ) _

theorem hermite : Hermite := by
  intro k B n hk
  obtain ⟨m, hm, h⟩ := ram_finite k
  let N := m * ∏ p ∈ B.filter Nat.Prime, p
  have hN : 0 < N := Nat.mul_pos (Nat.pos_of_ne_zero hm)
    (Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.pos)
  let d := finrank ℚ k * n
  have hf := NumberField.finite_of_discr_bdd Qb ((N ^ d) ^ d)
  have := hf.to_subtype
  refine ⟨⨆ K : hf.toFinset, K.1.1, ?_, fun Ω hΩ hle hr hu => ?_⟩
  · have : ∀ K : hf.toFinset, FiniteDimensional ℚ K.1.1 := fun K => K.1.2
    infer_instance
  have := nf Ω
  have hd : finrank ℚ Ω ≤ d := by
    rw [← IntermediateField.finrank_bot_mul_relfinrank hle]
    exact Nat.mul_le_mul_left _ hr
  have h1 := diff_dvd Ω (N := N) hd fun Q hQ hn => by
    have hQ0 : Q ≠ ⊥ := fun e => hn (by
      subst e
      exact not_dvd_differentIdeal_iff.1 fun e => differentIdeal_ne_bot (zero_dvd_iff.1 e))
    have := hQ.isMaximal hQ0
    obtain ⟨P, hP, rfl⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := AlgebraicIntegers₃) Q (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 Ω) AlgebraicIntegers₃)).1
        (FaithfulSMul.algebraMap_injective _ _)]
      exact bot_le)
    by_contra hc
    push Not at hc
    refine hn (unram_int Ω P fun g hg => hu P hP (fun p hp hpp hpP => ?_) ⟨hg, h P (fun hmP => ?_) hg⟩)
    · exact hc p hpp ((Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hp, hpp⟩)).mul_left _)
        ((nat_mem_under Ω P p).2 hpP)
    · obtain ⟨p, hp, hpP⟩ := exists_prime_mem hm hmP
      exact hc p (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).mul_right _)
        ((nat_mem_under Ω P p).2 hpP)
  have h2 := map_dvd Ideal.absNorm h1
  rw [NumberField.absNorm_differentIdeal Ω, ← Nat.cast_pow, Ideal.absNorm_span_natCast,
    RingOfIntegers.rank] at h2
  have h3 := (Nat.le_of_dvd (by positivity) h2).trans (Nat.pow_le_pow_right (by positivity) hd)
  refine le_iSup (fun K : hf.toFinset => K.1.1) ⟨⟨Ω, hΩ⟩, ?_⟩
  rw [Set.Finite.mem_toFinset]
  show |discr Ω| ≤ _
  rw [Int.abs_eq_natAbs]; exact_mod_cast h3

end ArtinSoluble.FrobeniusInertiaGalois₂
