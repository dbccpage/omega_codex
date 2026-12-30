import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
section
open scoped NumberField Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
noncomputable section
namespace WeilDeligneTheory.B
section
variable {R Γ : Type} [CommRing R] [Group Γ] [MulSemiringAction Γ R]
def IsGroupStableIdeal (Γ : Type) [Group Γ] [MulSemiringAction Γ R] (I : Ideal R) : Prop := ∀ (g : Γ), ∀ x ∈ I, g • x ∈ I
def Tr (g : Γ) (I J : Ideal R) : Prop := ∀ x ∈ I, g • x - x ∈ J
lemma IsGroupStableIdeal.pow {I : Ideal R} (h : IsGroupStableIdeal Γ I) (n : ℕ) : IsGroupStableIdeal Γ (I ^ n) := by
  induction n with
  | zero => intro g x _; simp
  | succ n ih =>
    intro g x hx
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [smul_mul']; exact Ideal.mul_mem_mul (ih g a ha) (h g b hb)
    · rw [smul_add]; exact add_mem ha hb
def TrS {I J : Ideal R} (hI : IsGroupStableIdeal Γ I) (hJ : IsGroupStableIdeal Γ J) : Subgroup Γ where
  carrier := {g | Tr g I J}
  one_mem' x _ := by simp
  mul_mem' {a b} ha hb x hx := by
    have := add_mem (hJ a _ (hb x hx)) (ha x hx)
    simpa [smul_sub, mul_smul] using this
  inv_mem' {a} ha x hx := by
    have := neg_mem (ha _ (hI a⁻¹ x hx)); simpa using this
lemma Tr.comm {I J : Ideal R} (hI : IsGroupStableIdeal Γ I) {g h : Γ} (H : ∀ x ∈ I, g • h • x - h • g • x ∈ J) :
    Tr ⁅g, h⁆ I J := fun x hx => by
  have := H _ (hI g⁻¹ _ (hI h⁻¹ x hx))
  simpa [commutatorElement_def, mul_smul] using this
lemma Tr.pow {p : Ideal R} (hp : IsGroupStableIdeal Γ p) {g : Γ} (h : Tr g p (p ^ 2)) (h0 : Tr g ⊤ p) (n : ℕ) :
    Tr g (p ^ n) (p ^ (n + 1)) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [smul_mul', show g • a * g • b - a * b = g • a * (g • b - b) + (g • a - a) * b by ring]
      refine add_mem ?_ (pow_succ p (n + 1) ▸ Ideal.mul_mem_mul (ih a ha) hb)
      exact pow_add p n 2 ▸ Ideal.mul_mem_mul (hp.pow n g a ha) (h b hb)
    · rw [smul_add, add_sub_add_comm]; exact add_mem ha hb

lemma der_tr [IsDedekindDomain R] {p : Ideal R} [p.IsPrime] (h0 : p ≠ ⊥) (hp : IsGroupStableIdeal Γ p)
    (hc : ∀ (g h : Γ) (x : R), g • h • x - h • g • x ∈ p) (n : ℕ) :
    ∀ g ∈ derivedSeries Γ (n + 2), Tr g ⊤ (p ^ (n + 1)) := by
  have ht : IsGroupStableIdeal Γ (⊤ : Ideal R) := fun _ _ _ => trivial
  have d1 : derivedSeries Γ 1 ≤ TrS ht hp :=
    Subgroup.commutator_le.2 fun g _ h _ => Tr.comm ht fun x _ => hc g h x
  obtain ⟨π, hπ, hπ2⟩ := Ideal.exists_mem_pow_notMem_pow_succ p h0 Ideal.IsPrime.ne_top' 1
  have e : Ideal.span {π} ⊔ p ^ 2 = p ^ 1 := Ideal.eq_prime_pow_of_succ_lt_of_le h0
    (right_lt_sup.2 fun h => hπ2 (h (Ideal.mem_span_singleton_self _)))
    (sup_le ((Ideal.span_singleton_le_iff_mem _).2 hπ) (Ideal.pow_le_pow_right (by norm_num)))
  rw [pow_one] at e hπ
  have dec : ∀ x ∈ p, ∃ c, ∃ y ∈ p ^ 2, x = c * π + y := fun x hx => by
    rw [← e] at hx
    obtain ⟨_, ha, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    exact ⟨c, y, hy, rfl⟩
  have d2 : derivedSeries Γ 2 ≤ TrS hp (hp.pow 2) :=
    Subgroup.commutator_le.2 fun g hg h hh => Tr.comm hp fun x hx => by
      obtain ⟨c, y, hy, rfl⟩ := dec x hx
      obtain ⟨a, u, hu, ea⟩ := dec _ (hp g π hπ)
      obtain ⟨b, w, hw, eb⟩ := dec _ (hp h π hπ)
      have key : ∀ g h : Γ, Tr g ⊤ p → Tr h ⊤ p → ∀ a u b w, u ∈ p ^ 2 → w ∈ p ^ 2 → g • π = a * π + u →
          h • π = b * π + w → g • h • (c * π + y) - c * a * b * π ∈ p ^ 2 := by
        intro g h hg hh a u b w hu hw ea eb
        have m : ∀ z ∈ p, z * π ∈ p ^ 2 := fun z hz => pow_two p ▸ Ideal.mul_mem_mul hz hπ
        have s := hp.pow 2
        have : g • h • (c * π + y) - c * a * b * π = (g • (h • c * b) - h • c * b) * π * a +
            (h • c - c) * π * (a * b) + g • (h • c * b) * u + g • (h • c * w) + g • h • y := by
          simp only [smul_add, smul_mul', eb, ea]; ring
        rw [this]
        exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ (m _ (hg _ trivial)))
          (Ideal.mul_mem_right _ _ (m _ (hh _ trivial)))) (Ideal.mul_mem_left _ _ hu))
          (s g _ (Ideal.mul_mem_left _ _ hw))) (s g _ (s h _ hy))
      have := sub_mem (key g h (d1 hg) (d1 hh) a u b w hu hw ea eb)
        (key h g (d1 hh) (d1 hg) b w a u hw hu eb ea)
      convert this using 1; ring
  have anti : Antitone (derivedSeries Γ) := antitone_nat_of_succ_le fun n =>
    Subgroup.commutator_le_left _ _
  induction n with
  | zero => intro g hg; rw [zero_add, pow_one]; exact d1 (anti (by norm_num) hg)
  | succ n ih =>
    refine fun g hg => (Subgroup.commutator_le (H₃ := TrS ht (hp.pow _))).2
      (fun g hg h hh => Tr.comm ht fun x _ => ?_) hg
    have t : ∀ g ∈ derivedSeries Γ (n + 2), Tr g (p ^ (n + 1)) (p ^ (n + 1 + 1)) := fun g hg =>
      Tr.pow hp (d2 (anti (by omega) hg)) (d1 (anti (by omega) hg)) _
    have := sub_mem (t g hg _ (ih h hh x trivial)) (t h hh _ (ih g hg x trivial))
    convert this using 1
    simp only [smul_sub]; ring

lemma solv_of [IsDedekindDomain R] [Finite Γ] [FaithfulSMul Γ R] {p : Ideal R} [p.IsPrime] (h0 : p ≠ ⊥)
    (hp : IsGroupStableIdeal Γ p) (hc : ∀ (g h : Γ) (x : R), g • h • x - h • g • x ∈ p) : Group.IsSolvable Γ := by
  have h : ∀ g : Γ, ∃ n, g ≠ 1 → ¬ Tr g ⊤ (p ^ n) := fun g => by
    by_contra! hn
    refine (hn 0).1 (eq_of_smul_eq_smul (α := R) fun x => ?_)
    rw [one_smul, ← sub_eq_zero, ← Ideal.mem_bot,
      ← Ideal.iInf_pow_eq_bot_of_isDomain p Ideal.IsPrime.ne_top', Ideal.mem_iInf]
    exact fun n => (hn n).2 x trivial
  choose f hf using h
  obtain ⟨n, hn⟩ := Finite.bddAbove_range f
  refine ⟨n + 2, eq_bot_iff.2 fun g hg => by_contra fun h => hf g h fun x _ => ?_⟩
  exact Ideal.pow_le_pow_right ((hn ⟨g, rfl⟩).trans n.le_succ) (der_tr h0 hp hc n g hg x trivial)
end

attribute [local instance] Ideal.Quotient.field in
lemma dec_solv (N : Fld) [FiniteDimensional ℚ N] (P : Ideal Zb) [P.IsMaximal] :
    ∃ n, ∀ g ∈ derivedSeries (CharactersWithLocalConditions.Dec P) n, (g : G) ∈ Gal N := by
  let L := IntermediateField.normalClosure ℚ N Qb
  have := nf L
  have : Normal ℚ L := normalClosure.normal ℚ N Qb
  let p := P.under (𝓞 L)
  have h0 : p ≠ ⊥ := under_ne_bot L P
  let Γ := MulAction.stabilizer (L ≃ₐ[ℚ] L) p
  have : Finite (𝓞 L ⧸ p) := Ideal.finiteQuotientOfFreeOfNeBot _ h0
  have : (p.under ℤ).IsMaximal := Ideal.IsMaximal.under ℤ p
  have : FaithfulSMul Γ (𝓞 L) := ⟨fun {a b} h => Subtype.ext (AlgEquiv.ext fun x => by
    obtain ⟨u, w, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
    have e : ∀ y : 𝓞 L, a.1 (algebraMap _ L y) = b.1 (algebraMap _ L y) := fun y =>
      congrArg (fun z : 𝓞 L => (z : L)) (h y)
    rw [map_div₀, map_div₀, e, e])⟩
  have : Group.IsSolvable Γ := solv_of (R := 𝓞 L) h0 (fun g x hx => by
    have := Ideal.smul_mem_pointwise_smul (g : L ≃ₐ[ℚ] L) x p hx
    rwa [g.2] at this) fun g h x => by
      let f := Ideal.Quotient.stabilizerHom p (p.under ℤ) (L ≃ₐ[ℚ] L)
      have := congrArg (fun σ => σ (Ideal.Quotient.mk p x)) (mul_comm' (f g) (f h))
      exact Ideal.Quotient.eq.1 this
  have e : ∀ (g : G) (x : 𝓞 L), algebraMap (𝓞 L) Zb (AlgEquiv.restrictNormalHom L g • x) =
      g • algebraMap (𝓞 L) Zb x := fun g x =>
    RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes g L x)
  let f : CharactersWithLocalConditions.Dec P →* Γ := ((AlgEquiv.restrictNormalHom L).comp (CharactersWithLocalConditions.Dec P).subtype).codRestrict _
    fun g => by
      ext x
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
      simp only [p, Ideal.under, Ideal.mem_comap, MonoidHom.comp_apply, e]
      exact smul_mem_iff_of_Dec (g⁻¹).2 _
  obtain ⟨n, hn⟩ := this
  refine ⟨n, fun g hg => Gal_anti (IntermediateField.le_normalClosure N) (mem_Gal.2 fun x hx => ?_)⟩
  have h1 : f g = 1 := by
    have := map_derivedSeries_le_derivedSeries f n ⟨g, hg, rfl⟩
    rwa [hn] at this
  have h2 : AlgEquiv.restrictNormalHom L (g : G) = 1 := congrArg Subtype.val h1
  have := AlgEquiv.restrictNormal_commutes (g : G) L ⟨x, hx⟩
  rw [show (g : G).restrictNormal L = 1 from h2] at this
  exact this.symm

lemma exists_psi {D : Type} [Group D] (H : Subgroup D) [H.Normal] [H.FiniteIndex] (hH : H ≠ ⊤)
    {n : ℕ} (hn : derivedSeries D n ≤ H) : ∃ r : ℕ, r.Prime ∧ ∃ ψ : D →* Multiplicative (ZMod r),
      (∀ h ∈ H, ψ h = 1) ∧ ∃ g, ψ g ≠ 1 := by
  have : Group.IsSolvable (D ⧸ H) := ⟨n, by
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective H), Subgroup.map_eq_bot_iff]
    simpa using hn⟩
  have := QuotientGroup.nontrivial_iff.2 hH
  have : Nontrivial (Abelianization (D ⧸ H)) := QuotientGroup.nontrivial_iff.2
    (Group.IsSolvable.commutator_lt_top_of_nontrivial (D ⧸ H)).ne
  obtain ⟨m, hm, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup (Abelianization (D ⧸ H)))).resolve_left
    bot_ne_top
  have hs : IsSimpleGroup (Abelianization (D ⧸ H) ⧸ m) := by
    have := QuotientGroup.nontrivial_iff.2 hm.1
    refine ⟨fun K _ => ?_⟩
    rcases hm.le_iff.1 (QuotientGroup.le_comap_mk' m K) with h | h
    · right; rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective m) K, h]
      exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective m)
    · left; rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective m) K, h]
      simp
  have hr := hs.prime_card
  have := Fact.mk hr
  let e := mulEquivOfPrimeCardEq (G := Abelianization (D ⧸ H) ⧸ m)
    (G' := Multiplicative (ZMod _)) rfl (Nat.card_zmod _)
  refine ⟨_, hr, e.toMonoidHom.comp ((QuotientGroup.mk' m).comp
    (Abelianization.of.comp (QuotientGroup.mk' H))), fun h hh => ?_, ?_⟩
  · simp [(QuotientGroup.eq_one_iff h).2 hh]
  · obtain ⟨q, hq⟩ := exists_ne (1 : Abelianization (D ⧸ H) ⧸ m)
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨q, fun h => hq (e.map_eq_one_iff.1 h)⟩
end WeilDeligneTheory.B
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Module
noncomputable section
namespace WeilDeligneTheory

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

lemma unram_int (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] (h : Ine P ≤ Gal k) :
    Algebra.IsUnramifiedAt ℤ (P.under (𝓞 k)) := by
  have h1 := (unramAt_iff k P).1 h
  have : Algebra.FormallyUnramified ℤ (𝓞 ℚ) :=
    .of_equiv (AlgEquiv.ofRingEquiv (f := Rat.ringOfIntegersEquiv.symm) (by simp))
  have : Algebra.IsUnramifiedAt (𝓞 ℚ) (P.under (𝓞 k)) := Ideal.ramificationIdx_eq_one_iff.1 h1
  exact Algebra.FormallyUnramified.comp ℤ (𝓞 ℚ) _

theorem hermite : AutomorphyLiftingStatement.Hermite := by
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
    obtain ⟨P, hP, rfl⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) Q (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 Ω) Zb)).1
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
end WeilDeligneTheory
end
end
