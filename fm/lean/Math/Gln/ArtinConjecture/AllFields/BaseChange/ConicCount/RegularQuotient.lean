import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.RegularSequences
noncomputable section
namespace ArtinAllFields.BaseChange₃.ConicCount
open Matrix IsLocalRing
variable {R R' : Type} [CommRing R] [CommRing R'] {I P Q : Ideal R} {n : ℕ} {l : List R}

inductive PrimeChainAbove (I : Ideal R) : ℕ → Ideal R → Prop
  | zero {P : Ideal R} : P.IsPrime → I ≤ P → PrimeChainAbove I 0 P
  | succ {n : ℕ} {Q P : Ideal R} : PrimeChainAbove I n Q → P.IsPrime → Q < P → PrimeChainAbove I (n + 1) P

theorem PrimeChainAbove.prime (h : PrimeChainAbove I n P) : P.IsPrime := by cases h <;> assumption
theorem PrimeChainAbove.le (h : PrimeChainAbove I n P) : I ≤ P := by
  induction h with
  | zero _ h => exact h
  | succ _ _ h ih => exact ih.trans h.le

theorem PrimeChainAbove.comap (h : PrimeChainAbove I n P) {π : R' →+* R} (hπ : Function.Surjective π) {J : Ideal R'} (hJ : J.IsPrime) (lt : J < I.comap π) :
    PrimeChainAbove J (n + 1) (P.comap π) := by
  induction h with
  | zero _ h => exact .succ (.zero hJ le_rfl) inferInstance (lt.trans_le (Ideal.comap_mono h))
  | succ _ _ h ih => exact ih.succ inferInstance ((Ideal.orderEmbeddingOfSurjective π hπ).strictMono h)

theorem PrimeChainAbove.height (h : PrimeChainAbove I n P) : ∃ P' : Ideal (R ⧸ I), P'.IsPrime ∧ P = P'.comap (Ideal.Quotient.mk I) ∧ n ≤ P'.height := by
  induction h with
  | zero _ h => exact ⟨_, Ideal.isPrime_map_quotientMk_of_isPrime h, (Ideal.comap_map_mk h).symm, by simp⟩
  | succ c _ h ih =>
    have le := c.le.trans h.le
    have := Ideal.isPrime_map_quotientMk_of_isPrime le
    obtain ⟨Q, _, rfl, k⟩ := ih
    refine ⟨_, this, (Ideal.comap_map_mk le).symm, le_trans ?_ (Ideal.height_add_one_le_of_lt_of_isPrime (I := Q) ?_)⟩
    · push_cast; gcongr
    · exact (Ideal.orderEmbeddingOfSurjective _ Ideal.Quotient.mk_surjective).lt_iff_lt.1 (h.trans_le Ideal.le_comap_map)

structure Gen (I : Ideal R) (l : List R) (P : Ideal R) : Prop where
  mem : ∀ a ∈ l, a ∈ P
  min : ∀ Q ≤ P, Q.IsPrime → I ≤ Q → (∀ a ∈ l, a ∈ Q) → P ≤ Q

theorem Gen.minimal {P : Ideal (R ⧸ I)} [P.IsPrime] (h : Gen I l (P.comap (Ideal.Quotient.mk I))) {s : Set (R ⧸ I)}
    (hs : ∀ x, x ∈ s ↔ x ∈ l.map (Ideal.Quotient.mk I)) : P ∈ (Ideal.span s).minimalPrimes := by
  have k : ∀ Q : Ideal (R ⧸ I), Ideal.span s ≤ Q ↔ ∀ a ∈ l, a ∈ Q.comap (Ideal.Quotient.mk I) := by simp [Ideal.span_le, Set.subset_def, hs]
  exact ⟨⟨‹_›, (k _).2 h.mem⟩, fun Q hQ le => (Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective _ _).1
    (h.min _ (Ideal.comap_mono le) (hQ.1.comap _) (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)) ((k _).1 hQ.2))⟩

theorem Gen.height [IsNoetherianRing R] {P : Ideal (R ⧸ I)} [P.IsPrime] (h : Gen I l (P.comap (Ideal.Quotient.mk I))) : P.height ≤ l.length := by
  classical
  exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset (h.minimal (s := (l.map (Ideal.Quotient.mk I)).toFinset) fun _ => List.mem_toFinset)).trans
    (Nat.cast_le.2 ((List.toFinset_card_le _).trans (by simp)))

theorem PrimeChainAbove.le_length [IsNoetherianRing R] (h : PrimeChainAbove I n P) (g : Gen I l P) : n ≤ l.length := by
  obtain ⟨P, _, rfl, k⟩ := h.height
  exact Nat.cast_le.1 (k.trans g.height)

theorem exists_away [IsNoetherianRing R] (h : P ∈ I.minimalPrimes) : ∃ s ∉ P, ∀ Q : Ideal R, Q.IsPrime → I ≤ Q → s ∉ Q → P ≤ Q := by
  classical
  have fin := I.finite_minimalPrimes_of_isNoetherianRing R
  have : ¬ (fin.toFinset.erase P).inf id ≤ P := fun k => by
    obtain ⟨Q, hQ, le⟩ := h.1.1.inf_le'.1 k
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hQ
    exact hQ.1 (le.antisymm (h.2 hQ.2.1 le))
  obtain ⟨s, hs, n⟩ := SetLike.not_le_iff_exists.1 this
  refine ⟨s, n, fun Q _ le k => ?_⟩
  obtain ⟨P', m, l⟩ := Ideal.exists_minimalPrimes_le le
  by_cases e : P' = P
  · exact e ▸ l
  · exact (k (l (Finset.inf_le (f := id) (Finset.mem_erase.2 ⟨e, fin.mem_toFinset.2 m⟩) hs))).elim

theorem exists_cut [IsRegularLocalRing R] (h : P ∈ I.minimalPrimes) (hn : P.height ≤ n) {f : R} (hf : f ∉ P) :
    ∃ 𝓑 : Set (Ideal R), 𝓑.Finite ∧ (∀ B ∈ 𝓑, B.IsPrime ∧ B.height ≤ (n + 1 : ℕ)) ∧ ∀ y ∈ maximalIdeal R, (∀ B ∈ 𝓑, y ∉ B) →
      ∃ Q ∈ (I ⊔ Ideal.span {y}).minimalPrimes, P < Q ∧ f ∉ Q ∧ Q.height ≤ (n + 1 : ℕ) := by
  have := RegularLocalRings.isRegularRing R
  have := Near.isCohenMacaulay_of_isRegularRing R
  have pr := h.1.1
  obtain ⟨s, hs, away⟩ := exists_away h
  have k : ∀ {J Q : Ideal R} {y}, J ⊔ Ideal.span {y} ≤ Q ↔ J ≤ Q ∧ y ∈ Q := by simp
  have ht : ∀ y, ∀ Q ∈ (P ⊔ Ideal.span {y}).minimalPrimes, Q.height ≤ (n + 1 : ℕ) := fun y Q hQ => by
    have := hQ.1.1
    by_contra! lt
    have := (Near.le_height [y] (by simpa using (k.1 hQ.1.2).2) (k.1 hQ.1.2).1 (n + 1) fun Q' a b c d =>
      (Order.add_one_le_of_lt lt).trans (Ideal.height_mono (hQ.2 ⟨b, k.2 ⟨c, by simpa using d⟩⟩ a))).trans hn
    exact n.not_succ_le_self (Nat.cast_le.1 this)
  refine ⟨insert P (P ⊔ Ideal.span {f * s}).minimalPrimes, (Ideal.finite_minimalPrimes_of_isNoetherianRing R _).insert _,
    Set.forall_mem_insert.2 ⟨⟨pr, hn.trans (Nat.cast_le.2 n.le_succ)⟩, fun B hB => ⟨hB.1.1, ht _ B hB⟩⟩, fun y hy av => ?_⟩
  rw [Set.forall_mem_insert] at av
  obtain ⟨Q, hQ, -⟩ := Ideal.exists_minimalPrimes_le (k.2 ⟨le_maximalIdeal pr.ne_top, hy⟩)
  obtain ⟨le, m⟩ := k.1 hQ.1.2
  have pQ := hQ.1.1
  have fs : f * s ∉ Q := fun e => by
    obtain ⟨B, hB, l⟩ := Ideal.exists_minimalPrimes_le (k.2 ⟨le, e⟩)
    have := (((PrimeChainAbove.zero pr le_rfl).succ hB.1.1 (SetLike.lt_iff_le_and_exists.2 ⟨(k.1 hB.1.2).1, _, (k.1 hB.1.2).2, pr.mul_notMem hf hs⟩)).succ pQ
      (SetLike.lt_iff_le_and_exists.2 ⟨l, y, m, av.2 B hB⟩)).le_length (l := [y]) ⟨by simpa, fun Q' a b c d => hQ.2 ⟨b, k.2 ⟨c, by simpa using d⟩⟩ a⟩
    simp at this
  exact ⟨Q, ⟨⟨pQ, k.2 ⟨h.1.2.trans le, m⟩⟩, fun Q' a b =>
    hQ.2 ⟨a.1, k.2 ⟨away Q' a.1 (k.1 a.2).1 fun e => fs (Q.mul_mem_left _ (b e)), (k.1 a.2).2⟩⟩ b⟩,
    SetLike.lt_iff_le_and_exists.2 ⟨le, y, m, av.1⟩, fun e => fs (Q.mul_mem_right _ e), ht y Q hQ⟩

theorem exists_cut₂ [IsLocalRing R] [IsNoetherianRing R] [IsRegularLocalRing (R ⧸ I)] {ζ f : R} (pr : P.IsPrime) (le : I ≤ P) (h : Gen I [ζ] P) (hf : f ∉ P)
    (Y : Fin 2 → Set R) (hY : ∀ i (𝓑 : Set (Ideal R)), 𝓑.Finite →
      (∀ B ∈ 𝓑, ∃ r ≤ 3, ∃ x : Fin r → R, B ∈ (I ⊔ Ideal.span (Set.range x)).minimalPrimes) → ∃ y ∈ Y i, y ∈ maximalIdeal R ∧ ∀ B ∈ 𝓑, y ∉ B) :
    ∃ y ∈ Y 0, ∃ z ∈ Y 1, ∃ Q₁ Q₂ : Ideal R, Q₁.IsPrime ∧ Q₂.IsPrime ∧ P < Q₁ ∧ Q₁ < Q₂ ∧ f ∉ Q₂ ∧ Gen I [ζ, y, z] Q₂ := by
  obtain ⟨P, _, rfl, -⟩ := (PrimeChainAbove.zero pr le).height
  have su := Ideal.Quotient.mk_surjective (I := I)
  have := IsLocalHom.of_surjective _ su
  have back : ∀ (s : Set R), ∀ B ∈ (Ideal.span (Ideal.Quotient.mk I '' s)).minimalPrimes,
      B.comap (Ideal.Quotient.mk I) ∈ (I ⊔ Ideal.span s).minimalPrimes := fun s B hB => by
    have := Ideal.minimalPrimes_comap_of_surjective su hB
    rwa [← Ideal.map_span, Ideal.comap_map_quotientMk] at this
  have step : ∀ i (n : ℕ), n ≤ 2 → ∀ (s : Set R), ∀ P ∈ (Ideal.span (Ideal.Quotient.mk I '' s)).minimalPrimes, P.height ≤ n → Ideal.Quotient.mk I f ∉ P →
      ∃ y ∈ Y i, ∃ Q ∈ (Ideal.span (Ideal.Quotient.mk I '' insert y s)).minimalPrimes, P < Q ∧ Ideal.Quotient.mk I f ∉ Q ∧ Q.height ≤ (n + 1 : ℕ) := by
    intro i n hn s P hP ht hf
    obtain ⟨𝓑, fin, b, cut⟩ := exists_cut hP ht hf
    obtain ⟨y, hy, m, av⟩ := hY i _ (fin.image (Ideal.comap (Ideal.Quotient.mk I))) (Set.forall_mem_image.2 fun B hB => by
      have := (b B hB).1
      obtain ⟨t, ht, e⟩ := B.exists_finset_card_eq_height_of_isNoetherianRing
      choose x hx using fun j => su (t.equivFin.symm j)
      refine ⟨t.card, by have := Nat.cast_le.1 (e.trans_le (b B hB).2); omega, x, back _ B ?_⟩
      rwa [← Set.range_comp, show _ ∘ x = Subtype.val ∘ t.equivFin.symm from funext hx, t.equivFin.symm.surjective.range_comp, Subtype.range_coe_subtype])
    refine ⟨y, hy, ?_⟩
    rw [Set.image_insert_eq, Ideal.span_insert, sup_comm]
    exact cut _ (map_nonunit _ y m) fun B hB => av _ ⟨B, hB, rfl⟩
  obtain ⟨y, hy, Q₁, m₁, l₁, f₁, h₁⟩ := step 0 1 one_le_two {ζ} P (h.minimal (by simp)) h.height hf
  obtain ⟨z, hz, Q₂, m₂, l₂, f₂, -⟩ := step 1 2 le_rfl _ Q₁ m₁ h₁ f₁
  have m := back _ _ m₂
  have k : ∀ Q : Ideal R, Ideal.span {z, y, ζ} ≤ Q ↔ ∀ a ∈ [ζ, y, z], a ∈ Q := fun Q => by
    clear * -; simp [Ideal.span_le, Set.insert_subset_iff]; tauto
  exact ⟨y, hy, z, hz, _, _, m₁.1.1.comap (Ideal.Quotient.mk I), m.1.1, (Ideal.orderEmbeddingOfSurjective _ su).strictMono l₁,
    (Ideal.orderEmbeddingOfSurjective _ su).strictMono l₂, f₂, (k _).1 (le_sup_right.trans m.1.2), fun Q a b c d => m.2 ⟨b, sup_le c ((k _).2 d)⟩ a⟩

theorem memAt_mk {P : Ideal (R ⧸ I)} {s : Set R} {x : R} :
    MemAt (P.comap (Ideal.Quotient.mk I)) (I ⊔ Ideal.span s) x ↔ MemAt P (Ideal.span (Ideal.Quotient.mk I '' s)) (Ideal.Quotient.mk I x) := by
  rw [MemAt, MemAt, Ideal.Quotient.mk_surjective.exists, ← Ideal.comap_map_quotientMk, Ideal.map_span]; rfl

theorem minimal_of_not_dvd [IsNoetherianRing R] [IsRegularLocalRing (R ⧸ I)] {ϖ θ Θ : R} (pr : P.IsPrime) (le : I ≤ P) (h : Gen I [ϖ, θ] P)
    (sm : ∀ a ∈ P, ∀ b ∈ P, θ - a * b ∉ I) (nd : ¬ MemAt P (I ⊔ Ideal.span {θ}) Θ) :
    ∃ s ∉ P, ∀ Q : Ideal R, Q.IsPrime → I ≤ Q → θ ∈ Q → Θ ∈ Q → s ∉ Q → P ≤ Q := by
  by_cases hΘ : Θ ∈ P
  swap
  · exact ⟨Θ, hΘ, fun _ _ _ _ => absurd⟩
  have k : ∀ Q : Ideal R, I ⊔ Ideal.span {θ, Θ} ≤ Q ↔ I ≤ Q ∧ θ ∈ Q ∧ Θ ∈ Q := by simp [Ideal.span_le, Set.insert_subset_iff]
  suffices P ∈ (I ⊔ Ideal.span {θ, Θ}).minimalPrimes from (exists_away this).imp fun s e => ⟨e.1, fun Q a b c d => e.2 Q a ((k Q).2 ⟨b, c, d⟩)⟩
  refine ⟨⟨pr, (k _).2 ⟨le, h.mem θ (by simp), hΘ⟩⟩, fun Q ⟨pQ, hQ⟩ l => by_contra fun n => ?_⟩
  rw [k] at hQ
  have := RegularLocalRings.isDomain (R ⧸ I)
  have := RegularLocalRings.ufd (R ⧸ I)
  obtain ⟨Q, pQ', rfl, -⟩ := (PrimeChainAbove.zero pQ hQ.1).height
  have ne : Ideal.Quotient.mk I θ ≠ 0 := by simpa [Ideal.Quotient.eq_zero_iff_mem] using sm 0 P.zero_mem 0 P.zero_mem
  obtain ⟨a, ha, aQ⟩ := (pQ'.multiset_prod_mem_iff_exists_mem _).1 (Q.mem_of_dvd (UniqueFactorizationMonoid.factors_prod ne).symm.dvd hQ.2.1)
  have pa := UniqueFactorizationMonoid.prime_of_factor a ha
  obtain ⟨b, e⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors ha
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have c : PrimeChainAbove I 1 ((Ideal.span {Ideal.Quotient.mk I a}).comap (Ideal.Quotient.mk I)) :=
    .succ (.zero ((Ideal.Quotient.isDomain_iff_prime I).1 ‹_›) le_rfl) (((Ideal.span_singleton_prime pa.ne_zero).2 pa).comap _)
      (SetLike.lt_iff_le_and_exists.2 ⟨Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _), a, Ideal.mem_span_singleton_self _, mt Ideal.Quotient.eq_zero_iff_mem.2 pa.ne_zero⟩)
  refine absurd (((c.succ pQ (SetLike.lt_iff_le_and_exists.2 ⟨Ideal.comap_mono (Q.span_singleton_le_iff_mem.2 aQ), Θ, hQ.2.2, fun d => nd ?_⟩)).succ pr
    (lt_of_le_not_ge l n)).le_length h) (by simp)
  refine ⟨b, fun hb => sm a (l aQ) b hb (Ideal.Quotient.eq.1 e), ?_⟩
  rw [← Ideal.comap_map_quotientMk, Ideal.map_span, Set.image_singleton, Ideal.mem_comap, Ideal.mem_span_singleton, e, map_mul, mul_comm]
  exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.1 d)

structure Side (P : Ideal R) (u v : Fin 2 → R) (D : Fin 2 → R →+ R) (θ Θ : R) : Prop where
  leib : ∀ a x y, D a (x * y) = D a x * y + x * D a y
  own : ∀ a b, D a (u b) = if a = b then u b - 1 else 0
  other : ∀ a b, D a (v b) = 0
  retr : ∃ e : R →+* R, e (u 0) = 0 ∧ (∀ b, e (v b) = v b) ∧ ∀ x, u 0 ∣ x - e x
  small : ∃ a b, θ = v 0 * a + v 1 * b ∧ D 0 b ∉ P
  big : ∃ a b, Θ = v 0 * a + v 1 * b

variable {u v : Fin 2 → R} {D D' : Fin 2 → R →+ R} {θ Θ : R} {M : Matrix (Fin 2) (Fin 2) R}

theorem form_eq : u ⬝ᵥ M *ᵥ v = u 0 * (v 0 * M 0 0 + v 1 * M 0 1) + u 1 * (v 0 * M 1 0 + v 1 * M 1 1) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two]; ring

theorem Side.form (s : Side P u v D θ Θ) (s' : Side P v u D' θ Θ) {x x₀ : R} (hu : ∃ a b, x = u 0 * a + u 1 * b) (hv : ∃ a b, x = v 0 * a + v 1 * b)
    (h : ∃ a b, x - u 1 * v 1 * x₀ = u 0 * a + v 0 * b) : ∃ M : Matrix (Fin 2) (Fin 2) R, x₀ = M 1 1 ∧ x = u ⬝ᵥ M *ᵥ v := by
  have key {u v D} (s : Side P u v D θ Θ) (a b c : R) (h : u 0 * c = v 0 * a + v 1 * b) : ∃ a b, u 0 * c = u 0 * (v 0 * a + v 1 * b) := by
    obtain ⟨e, e1, e2, e3⟩ := s.retr
    obtain ⟨a', ha⟩ := e3 a
    obtain ⟨b', hb⟩ := e3 b
    have := congrArg e h
    simp only [map_add, map_mul, e1, e2] at this
    exact ⟨a', b', by linear_combination h - this + v 0 * ha + v 1 * hb⟩
  obtain ⟨a, b, h⟩ := h
  obtain ⟨a₁, b₁, hu⟩ := hu
  obtain ⟨a₂, b₂, hv⟩ := hv
  obtain ⟨c, d, e⟩ := key s (a₂ - b) (b₂ - u 1 * x₀) a (by linear_combination hv - h)
  obtain ⟨c', d', e'⟩ := key s' (a₁ - a) (b₁ - v 1 * x₀) b (by linear_combination hu - h)
  exact ⟨!![c + c', d; d', x₀], rfl, by rw [form_eq]; simp; linear_combination h + e + e'⟩

theorem Side.offDiag (s : Side P u v D θ Θ) (s' : Side P v u D' θ Θ) (hu : ∀ a, u a ∈ P) (hv : ∀ a, v a ∈ P) (h : θ = u ⬝ᵥ M *ᵥ v) : M 0 1 ∉ P := by
  obtain ⟨a, b, e, n⟩ := s.small
  have := congrArg (fun x => Ideal.Quotient.mk P (D' 1 (D 0 x))) (e.symm.trans (h.trans form_eq))
  simp only [← Ideal.Quotient.eq_zero_iff_mem (I := P)] at hu hv n ⊢
  intro z
  simp [s.leib, s'.leib, s.own, s'.own, s.other, s'.other, hu, hv, z, n] at this

theorem Side.smooth [P.IsPrime] [Q.IsPrime] (s : Side P u v D θ Θ) (hu : ∀ a, u a ∈ P) (h11 : M 1 1 ∈ P) (h01 : M 0 1 ∉ P) (h10 : M 1 0 ∉ P) (le : Q ≤ P)
    (h : ∀ a, D a (u ⬝ᵥ M *ᵥ v) ∈ Q) : ∀ b, v b ∈ Q := by
  obtain ⟨A, hA⟩ : ∃ A : Fin 2 → Fin 2 → R, ∀ a b, A a b = (u a - 1) * M a b + u 0 * D a (M 0 b) + u 1 * D a (M 1 b) := ⟨_, fun _ _ => rfl⟩
  have e : ∀ a, D a (u ⬝ᵥ M *ᵥ v) = A a 0 * v 0 + A a 1 * v 1 := by
    rw [form_eq, Fin.forall_fin_two]
    constructor <;> simp [s.leib, s.own, s.other, hA] <;> ring
  have det : A 0 0 * A 1 1 - A 0 1 * A 1 0 ∉ P := by
    simp only [← Ideal.Quotient.eq_zero_iff_mem (I := P)] at hu h11 h01 h10 ⊢
    simp [hA, hu, h11, h01, h10]
  simp only [e] at h
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> refine (‹Q.IsPrime›.mem_or_mem ?_).resolve_left fun k => det (le k)
  · convert sub_mem (Q.mul_mem_left (A 1 1) (h 0)) (Q.mul_mem_left (A 0 1) (h 1)) using 1; ring
  · convert sub_mem (Q.mul_mem_left (A 0 0) (h 1)) (Q.mul_mem_left (A 1 0) (h 0)) using 1; ring

theorem Side.conic [IsNoetherianRing R] [IsRegularLocalRing (R ⧸ I)] (s : Side P u v D θ Θ) (s' : Side P v u D' θ Θ) {ϖ θ₀ Θ₀ : R}
    (hθ : ∃ a b, θ - u 1 * v 1 * θ₀ = u 0 * a + v 0 * b) (hΘ : ∃ a b, Θ - u 1 * v 1 * Θ₀ = u 0 * a + v 0 * b) (d : Bool → R →+ R)
    (du : ∀ i a x, d i (u a * x) = u a * d i x) (dv : ∀ i a x, d i (v a * x) = v a * d i x) (hd : ∀ i, d i θ₀ ∉ P) (ch : PrimeChainAbove I 6 P)
    (gen : Gen I [ϖ, θ₀, u 0, u 1, v 0, v 1] P)
    (link : ∀ Q ≤ P, Q.IsPrime → I ≤ Q → ϖ ∈ Q → θ ∈ Q → (∃ i, d i θ ∈ Q) → (∃ a, u a ∉ Q) → (∃ a, v a ∉ Q) → (∃ a, D a θ ∉ Q) →
      MemAt Q (I ⊔ Ideal.span {θ, d true θ * d false θ}) Θ) : MemAt P (I ⊔ Ideal.span {θ₀, u 0, u 1, v 0, v 1}) Θ₀ := by
  have := RegularLocalRings.isRegularRing (R ⧸ I)
  have := ch.prime
  obtain ⟨M, rfl, eM⟩ := s.form s' (s'.small.imp fun _ => Exists.imp fun _ => And.left) (s.small.imp fun _ => Exists.imp fun _ => And.left) hθ
  obtain ⟨N, rfl, eN⟩ := s.form s' s'.big s.big hΘ
  have hu : ∀ a, u a ∈ P := Fin.forall_fin_two.2 ⟨gen.mem _ (by simp), gen.mem _ (by simp)⟩
  have hv : ∀ a, v a ∈ P := Fin.forall_fin_two.2 ⟨gen.mem _ (by simp), gen.mem _ (by simp)⟩
  have h01 := s.offDiag s' hu hv eM
  have h10 : M 1 0 ∉ P := s'.offDiag s (M := Mᵀ) hv hu (by rwa [dotProduct_transpose_mulVec])
  obtain ⟨P, _, rfl, ht⟩ := ch.height
  have e1 : ∀ A : Matrix (Fin 2) (Fin 2) R, (fun a => Ideal.Quotient.mk I (u a)) ⬝ᵥ A.map (Ideal.Quotient.mk I) *ᵥ (fun a => Ideal.Quotient.mk I (v a)) =
      Ideal.Quotient.mk I (u ⬝ᵥ A *ᵥ v) := fun A => by simp only [form_eq, map_add, map_mul, map_apply]
  have e2 : ∀ i, u ⬝ᵥ M.map (d i) *ᵥ v = d i θ := fun i => by simp only [eM, form_eq, map_add, du, dv, map_apply]
  simp only [memAt_mk, Set.image_insert_eq, Set.image_singleton]
  refine BaseChange₃.conic (ϖ := Ideal.Quotient.mk I ϖ) (u := fun a => Ideal.Quotient.mk I (u a)) (v := fun a => Ideal.Quotient.mk I (v a))
    (M := M.map (Ideal.Quotient.mk I)) (N := N.map (Ideal.Quotient.mk I)) (G := (M.map (d true)).map (Ideal.Quotient.mk I))
    (G' := (M.map (d false)).map (Ideal.Quotient.mk I)) (gen.minimal (by simp)) (gen.height.antisymm ht) h01 h10 (hd _) (hd _) ?_
  simp only [e1, e2, ← eM, ← eN]
  intro Q le pQ _ h1 h2 h3 nu nv
  have l := Ideal.comap_mono (f := Ideal.Quotient.mk I) le
  have := link _ l inferInstance (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)) h1 h2 ((pQ.mem_or_mem h3).elim (⟨_, ·⟩) (⟨_, ·⟩)) nu nv
    (not_forall.1 fun h => nv.elim fun b hb => hb (s.smooth hu (gen.mem _ (by simp)) h01 h10 l (eM ▸ h) b))
  simpa only [memAt_mk, Set.image_insert_eq, Set.image_singleton, map_mul] using this
end ArtinAllFields.BaseChange₃.ConicCount
