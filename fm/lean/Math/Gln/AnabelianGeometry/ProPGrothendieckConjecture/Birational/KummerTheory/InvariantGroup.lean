import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.Birational₂
open Finset Polynomial
section
variable {l : ℕ} [hl : Fact l.Prime]
private lemma exists_commutative_normalized_not_commute {P : Type} [Group P] [Finite P] (hP : IsPGroup l P) (x y : P) (hxy : ¬ Commute x y) :
    ∃ (A : Subgroup P) (t : P), IsMulCommutative A ∧ (∀ a ∈ A, t * a * t⁻¹ ∈ A) ∧ t ^ l ∈ A ∧ ∃ a ∈ A, ¬ Commute t a := by
  classical
  obtain ⟨A, hA, hm⟩ := (wellFounded_gt (α := Subgroup P)).has_min {A | IsMulCommutative A} ⟨⊥, ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩⟩
  have hA : IsMulCommutative A := hA
  have := hP.isNilpotent
  have h1 : A < ⊤ := lt_top_iff_ne_top.2 fun h => hxy (setLike_mul_comm (s := A) (h ▸ trivial) (h ▸ trivial))
  obtain ⟨u, hu, hu'⟩ := SetLike.exists_of_lt (Group.normalizerCondition_of_isNilpotent A h1)
  have h2 : ∃ k, u ^ l ^ k ∈ A := (hP u).elim fun k h => ⟨k, by rw [h]; exact A.one_mem⟩
  have h3 : Nat.find h2 ≠ 0 := fun h => hu' (by simpa [h] using Nat.find_spec h2)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h3
  have h4 := Nat.find_min h2 (m := k) (by omega)
  have h5 := Nat.find_spec h2
  rw [hk, Nat.pow_succ, pow_mul] at h5
  refine ⟨A, u ^ l ^ k, hA, fun a => (Subgroup.mem_normalizer_iff.1 (pow_mem hu _) a).1, h5, ?_⟩
  by_contra! h
  refine hm (Subgroup.closure (insert (u ^ l ^ k) A)) (CompatibilityTheory.Subgroup.isMulCommutative_closure ?_) (lt_of_le_of_ne (fun a ha => Subgroup.subset_closure (Or.inr ha)) fun e => h4 ?_)
  · rintro a (rfl | ha) b (rfl | hb)
    exacts [rfl, h b hb, (h a ha).symm, setLike_mul_comm (s := A) ha hb]
  · rw [e]; exact Subgroup.subset_closure (Or.inl rfl)

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
private lemma exists_character_apply_ne_one [IsAlgClosed Ω] [CharZero Ω] {A : Type} [i : Group A] [Finite A] (h : IsMulCommutative A) (a : A) (ha : a ≠ 1) : ∃ φ : A →* Ωˣ, φ a ≠ 1 := by
  let _ : CommGroup A := { i with mul_comm := h.1.1 }
  have : NeZero (Monoid.exponent A) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  exact CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A Ω ha

private lemma cyclotomicCharacter_eq_one_of_fixes [IsAlgClosed Ω] [CharZero Ω] (s : Ω ≃+* Ω) (h : FixesPowerRootsOfUnity l s) : cyclotomicCharacter Ω l s = 1 := by
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun m => ?_)
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ m)
  have : NeZero (l ^ m) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
  refine ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_)
  rw [← cyclotomicCharacter.spec l s z hz.pow_eq_one, Units.val_one, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hz.pow_eq_one, pow_one, h m z hz.pow_eq_one]

private lemma exists_eigen_decomposition_of_pow_apply_eq [CharZero Ω] (t : Ω ≃ₐ[F] Ω) (ζ β : Ω) (hζ : IsPrimitiveRoot ζ l) (ht : t ζ = ζ) (hβ : (t ^ l) β = β) :
    ∃ e : ℕ → Ω, (∀ j, ζ ^ j * t (e j) = e j) ∧ ∑ j ∈ range l, e j = β := by
  have h0 : (l : Ω) ≠ 0 := Nat.cast_ne_zero.2 hl.out.ne_zero
  refine ⟨fun j => (l : Ω)⁻¹ * ∑ i ∈ range l, (ζ ^ j) ^ i * (t ^ i) β, fun j => ?_, ?_⟩
  · rw [map_mul, map_inv₀, map_natCast, mul_left_comm, map_sum, mul_sum]
    congr 1
    have h1 := sum_range_succ (fun i => (ζ ^ j) ^ i * (t ^ i) β) l
    rw [sum_range_succ', hβ, ← pow_mul ζ j l, mul_comm j, pow_mul, hζ.pow_eq_one] at h1
    simp only [pow_zero, one_mul, one_pow, AlgEquiv.one_apply, add_left_inj] at h1
    rw [← h1]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_pow, ht, pow_succ' t, AlgEquiv.mul_apply]; ring
  · rw [← mul_sum, sum_comm, sum_eq_single 0]
    · simp [h0]
    · intro i hi hi0
      simp only [← pow_mul, mul_comm _ i]
      simp only [pow_mul]
      rw [← sum_mul, (hζ.pow_of_coprime i (Nat.coprime_of_lt_prime hi0 (mem_range.1 hi) hl.out).symm).geom_sum_eq_zero hl.out.one_lt, zero_mul]
    · intro h; exact absurd (mem_range.2 hl.out.pos) h

private lemma fixes_root_of_isProLElement_of_natDegree_lt [IsGalois F Ω] (t : Ω ≃ₐ[F] Ω) (ht : IsProLElement₂ l t) (Q : Polynomial Ω) (hQ : Q.natDegree < l) (hc : ∀ i, t (Q.coeff i) = Q.coeff i) (u : Ω) (hu : u ∈ Q.roots) : t u = u := by
  classical
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (stabilizer_isOpen_of_isIntegral (K := F) u) (MulAction.stabilizer _ u).one_mem
  obtain ⟨n, hn⟩ := ht V
  have h1 : Function.IsPeriodicPt t (l ^ n) u := by
    have : (t ^ l ^ n) u = u := hV hn
    rwa [AlgEquiv.coe_pow] at this
  have h2 : ∀ i, t^[i] u ∈ Q.roots := by
    intro i
    induction i with
    | zero => exact hu
    | succ i ih =>
      rw [mem_roots', IsRoot.def, eval_eq_sum_range] at ih ⊢
      refine ⟨ih.1, ?_⟩
      simpa [map_sum, hc, Function.iterate_succ_apply'] using congrArg t ih.2
  have h3 : Function.minimalPeriod t u < l := by
    have := card_le_card_of_injOn (s := range (Function.minimalPeriod t u)) (t := Q.roots.toFinset) (fun i => t^[i] u)
      (fun i _ => by simpa only [mem_coe, Multiset.mem_toFinset] using h2 i) (by rw [coe_range]; exact Function.iterate_injOn_Iio_minimalPeriod)
    rw [card_range] at this
    exact (this.trans ((Multiset.toFinset_card_le _).trans (card_roots' Q))).trans_lt hQ
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hl.out).1 h1.minimalPeriod_dvd
  refine Function.minimalPeriod_eq_one_iff_isFixedPt.1 ?_
  rcases k with _ | k
  · simpa using hk
  · exact absurd (hk ▸ h3) (not_lt.2 (Nat.le_self_pow k.succ_ne_zero l))

variable {f : (Ω ≃ₐ[F] Ω) → Ω → ℚ_[l]}
private lemma kummer_pow (hf : Kf l f) (g : Ω ≃ₐ[F] Ω) (hg : FixesPowerRootsOfUnity l g) (a : Ω) (ha : a ≠ 0) (n : ℕ) : f g (a ^ n) = n * f g a := by
  induction n with
  | zero => simpa using hf.mul g 1 1 hg one_ne_zero one_ne_zero
  | succ n ih => rw [pow_succ, hf.mul g _ _ hg (pow_ne_zero _ ha) ha, ih]; push_cast; ring

private lemma kummer_eq_of_pow_apply_eq [CharZero Ω] [IsAlgClosed Ω] [IsGalois F Ω] (hf : Kf l f) (t g h : Ω ≃ₐ[F] Ω) (hp : IsProLElement₂ l t) (ht : FixesPowerRootsOfUnity l t) (hg : FixesPowerRootsOfUnity l g) (hh : FixesPowerRootsOfUnity l h)
    (e : t * g = h * t) (H : ∀ k ∈ ({g, h} : Set _), ∀ s, s ≠ 0 → s ≠ 1 → f t s * f k (1 - s) = f t (1 - s) * f k s) (β : Ω) (h0 : β ≠ 0) (hβ : (t ^ l) β = β) :
    f h β = f g β := by
  have l0 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 hl.out.ne_zero
  have A : ∀ a, t a = a → f h a = f g a := fun a ha => by
    have := hf.cj g h t.toRingEquiv a hg fun x => congrArg (· x) e
    rw [cyclotomicCharacter_eq_one_of_fixes _ ht] at this
    simpa [ha] using this
  have B : ∀ a, a ≠ 0 → t (a ^ l) = a ^ l → f h a = f g a := fun a h0 ha => by
    have := A _ ha
    rwa [kummer_pow hf _ hh _ h0, kummer_pow hf _ hg _ h0, mul_right_inj' l0] at this
  have M : ∀ a b, a ≠ 0 ∧ f h a = f g a → b ≠ 0 ∧ f h b = f g b → a * b ≠ 0 ∧ f h (a * b) = f g (a * b) := fun a b ha hb =>
    ⟨mul_ne_zero ha.1 hb.1, by rw [hf.mul _ _ _ hh ha.1 hb.1, hf.mul _ _ _ hg ha.1 hb.1, ha.2, hb.2]⟩
  by_cases h1 : t β = β
  · exact A β h1
  obtain ⟨ζ, b, hζ, hb, b0⟩ : ∃ ζ b, IsPrimitiveRoot ζ l ∧ ζ * t b = b ∧ b ≠ 0 := by
    have : NeZero l := ⟨hl.out.ne_zero⟩
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω l
    obtain ⟨c, h2, h3⟩ := exists_eigen_decomposition_of_pow_apply_eq t z β hz (ht 1 z (by simpa using hz.pow_eq_one)) hβ
    by_contra! h4
    rw [sum_eq_single 0 (fun i hi hi0 => h4 _ _ (hz.pow_of_coprime i (Nat.coprime_of_lt_prime hi0 (mem_range.1 hi) hl.out).symm) (h2 i))
      fun h => absurd (mem_range.2 hl.out.pos) h] at h3
    exact h1 (by simpa [h3] using h2 0)
  have z0 : ζ ≠ 0 := hζ.ne_zero hl.out.ne_zero
  have bl : t (b ^ l) = b ^ l := by
    conv_rhs => rw [← hb, mul_pow, hζ.pow_eq_one, one_mul, ← map_pow]
  have bn : t b ≠ b := fun h => hζ.ne_one hl.out.one_lt (by rwa [h, mul_eq_right₀ b0] at hb)
  have D : ∀ u, t u = u → b - u ≠ 0 ∧ f h (b - u) = f g (b - u) := by
    intro u hu
    by_cases u0 : u = 0
    · simpa [u0] using ⟨b0, B b b0 bl⟩
    have s0 : b / u ≠ 0 := div_ne_zero b0 u0
    have sl : t ((b / u) ^ l) = (b / u) ^ l := by rw [div_pow, map_div₀, bl, map_pow, hu]
    have sn : t (b / u) ≠ b / u := by rwa [map_div₀, hu, Ne, div_left_inj' u0]
    have s1 : b / u ≠ 1 := fun h => sn (by rw [h, map_one])
    have f0 : f t (b / u) ≠ 0 := fun h => sn ((hf.fix t _ 1 ht (by simpa only [pow_one] using sl)).2 (by simp [h]))
    have : b - u = (-u) * (1 - b / u) := by field_simp; ring
    rw [this]
    refine M _ _ ⟨neg_ne_zero.2 u0, A _ (by rw [map_neg, hu])⟩ ⟨sub_ne_zero.2 s1.symm, mul_left_cancel₀ f0 ?_⟩
    rw [H g (by simp) _ s0 s1, H h (by simp) _ s0 s1, B _ s0 sl]
  obtain ⟨c, h2, h3⟩ := exists_eigen_decomposition_of_pow_apply_eq t ζ β hζ (ht 1 ζ (by simpa using hζ.pow_eq_one)) hβ
  let Q : Polynomial Ω := ∑ j ∈ range l, monomial j (c j / b ^ j)
  have q1 : Q.eval b = β := by
    rw [← h3, eval_finsetSum]
    exact sum_congr rfl fun j _ => by rw [eval_monomial, div_mul_cancel₀ _ (pow_ne_zero _ b0)]
  have q2 : ∀ i, Q.coeff i = if i ∈ range l then c i / b ^ i else 0 := fun i => by
    simp only [Q, finsetSum_coeff, coeff_monomial, sum_ite_eq']
  have q3 : ∀ i, t (Q.coeff i) = Q.coeff i := fun i => by
    rw [q2]
    split_ifs
    · conv_rhs => rw [← h2 i, ← hb, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ z0), ← map_pow, ← map_div₀]
    · exact map_zero _
  have q4 : Q.natDegree < l := by
    refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_) (Nat.sub_one_lt hl.out.ne_zero)
    rw [q2, if_neg (by rw [mem_range]; omega)]
  have q5 : Q ≠ 0 := fun h => h0 (by rw [← q1, h, eval_zero])
  rw [← q1, (IsAlgClosed.splits Q).eval_eq_prod_roots]
  refine (M _ _ ⟨leadingCoeff_ne_zero.2 q5, A _ (q3 _)⟩ (Multiset.prod_induction (fun a => a ≠ 0 ∧ f h a = f g a) _ M ⟨one_ne_zero, A 1 (map_one _)⟩ fun a ha => ?_)).2
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 ha
  exact D u (fixes_root_of_isProLElement_of_natDegree_lt t hp Q q4 q3 u hu)
end

theorem virtuallySolubleAction_of_charactersAreKummer (hku : CharactersAreKummer) : ClosedProLSubgroupStatement := by
  intro l hl F Ω _ _ _ _ _ f hf S hS hc ⟨x, hx, y, hy, hxy⟩
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : IsGalois F Ω := {}
  by_contra! H
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := (x * y)⁻¹ * (y * x)))
    (fun h => hxy (inv_mul_eq_one.1 (Set.mem_singleton_iff.1 h).symm))
  let π := (QuotientGroup.mk' V.toSubgroup).comp S.subtype
  have : Finite ((Ω ≃ₐ[F] Ω) ⧸ V.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ V.isOpen
  let ρ := π.rangeRestrict
  have hρ : Function.Surjective ρ := π.rangeRestrict_surjective
  have k1 : ∀ g : S, g.1 ∈ V → ρ g = 1 := fun g hg => Subtype.ext ((QuotientGroup.eq_one_iff _).2 hg)
  have hP : IsPGroup l π.range := fun a => by
    obtain ⟨g, rfl⟩ := hρ a
    exact ((hc g g.2).1 V).imp fun n hn => by rw [← map_pow]; exact k1 _ hn
  obtain ⟨A, t', hA, h1, h2, g', h3, h4⟩ := exists_commutative_normalized_not_commute hP (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩) fun h => hV (QuotientGroup.eq.1 (congrArg Subtype.val h.eq)) rfl
  obtain ⟨t, rfl⟩ := hρ t'
  obtain ⟨g, rfl⟩ := hρ g'
  have h5 : ρ (t * g * t⁻¹) ∈ A := by simpa using h1 _ h3
  have h6 : ρ (t * g * t⁻¹ * g⁻¹) ∈ A := by rw [map_mul, map_inv]; exact A.mul_mem h5 (A.inv_mem h3)
  obtain ⟨φ, hφ⟩ := exists_character_apply_ne_one (Ω := Ω) hA ⟨_, h6⟩ fun h => h4 (by
    have := congrArg Subtype.val h
    simp only [map_mul, map_inv, OneMemClass.coe_one] at this
    exact commutatorElement_eq_one_iff_commute.1 this)
  let T := (A.comap ρ).map S.subtype
  have hT : T ≤ S := Subgroup.map_subtype_le _
  have mT : ∀ k : S, k.1 ∈ T ↔ ρ k ∈ A := fun k => Subgroup.mem_map_iff_mem S.subtype_injective
  let ψ : T →* Ωˣ := φ.comp ((ρ.comp (Subgroup.inclusion hT)).codRestrict A fun k => (mT _).1 k.2)
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 (hP.to_subgroup A)
  have h7 : ∀ k, (ψ k : Ω) ^ l ^ n = 1 := fun k => by
    rw [← Units.val_pow_eq_pow_val, MonoidHom.comp_apply, ← map_pow, ← hn, pow_card_eq_one', map_one, Units.val_one]
  have c1 : IsClosed (T : Set (Ω ≃ₐ[F] Ω)) := by
    refine hS.isClosedMap_subtype_val _ (Subgroup.isClosed_of_isOpen (A.comap ρ) (Subgroup.isOpen_mono (H₁ := V.toSubgroup.subgroupOf S) (fun k hk => ?_) ?_))
    · rw [Subgroup.mem_comap, k1 k hk]; exact A.one_mem
    · exact V.isOpen.preimage continuous_subtype_val
  obtain ⟨a, a0, ha⟩ := hku l F Ω T ψ c1 (Subgroup.isOpen_mono (H₁ := V.toSubgroup.subgroupOf T) (fun k hk => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← φ.map_one]
    exact congrArg φ (Subtype.ext (k1 _ hk))) (V.isOpen.preimage continuous_subtype_val)) fun k k' => (hc k (hT k.2)).2 n _ (h7 k')
  have h8 : ∀ k : S, ρ k ∈ A → k.1 (a ^ l ^ n) = a ^ l ^ n := fun k hk => by
    rw [map_pow, ha ⟨k, (mT k).2 hk⟩, mul_pow, h7, one_mul]
  have cy : ∀ k : S, FixesPowerRootsOfUnity l k.1 := fun k => (hc k k.2).2
  have h9 := kummer_eq_of_pow_apply_eq hf t g (t * g * t⁻¹ : S) (hc t t.2).1 (cy _) (cy _) (cy _) (by simp) (by
    rintro k (rfl | rfl) s s0 s1
    exacts [H _ t.2 _ g.2 s s0 s1, H _ t.2 _ (Subtype.property _) s s0 s1]) _ (pow_ne_zero (l ^ n) a0) (h8 (t ^ l) (by rwa [map_pow]))
  obtain ⟨κ, -, hκ⟩ := hf.co (a ^ l ^ n)
  have e1 := (hκ _ (h8 _ h6)).2 _ (h8 _ h3)
  rw [← Subgroup.coe_mul, inv_mul_cancel_right, (hκ _ (h8 _ h6)).1 (cy _), (hκ _ (h8 _ h3)).1 (cy _), (hκ _ (h8 _ h5)).1 (cy _), h9,
    cyclotomicCharacter_eq_one_of_fixes (t * g * t⁻¹ * g⁻¹).1.toRingEquiv (cy _), Units.val_one, PadicInt.coe_one, one_mul, right_eq_add, kummer_pow hf _ (cy _) _ a0] at e1
  have e2 := (hf.fix _ a n (cy _) (h8 _ h6)).2 (by
    rw [(mul_eq_zero.1 e1).resolve_left (Nat.cast_ne_zero.2 (pow_ne_zero _ hl.out.ne_zero))]; simp)
  have e3 := ha ⟨_, (mT _).2 h6⟩
  exact hφ (Units.ext ((mul_eq_right₀ a0).1 (e3.symm.trans e2)))
end ProPGrothendieck.Birational₂
