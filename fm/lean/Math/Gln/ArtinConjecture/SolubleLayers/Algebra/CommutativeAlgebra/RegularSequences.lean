import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
namespace ArtinSoluble.CA.Seq
open IsLocalRing
variable {R B C ι : Type} [CommRing R] [CommRing B] [CommRing C]

def Reg (J : Ideal B) (z : B) : Prop := ∀ b, z * b ∈ J → b ∈ J

theorem mem_sup {J : Ideal B} {z b : B} : b ∈ Ideal.span {z} ⊔ J ↔ ∃ c, b - z * c ∈ J := by
  rw [Ideal.mem_span_singleton_sup]
  exact exists_congr fun c => ⟨by rintro ⟨j, hj, rfl⟩; simpa [mul_comm] using hj, fun h => ⟨_, h, by ring⟩⟩

theorem mem_of {J : Ideal B} {a b : B} (h : a ∈ J) (e : a = b := by ring) : b ∈ J := e ▸ h

variable {I J : Ideal B} {y z : B}

theorem Reg.pow (h : Reg J z) (n : ℕ) : Reg J (z ^ n) := by
  induction n with
  | zero => simp [Reg]
  | succ n ih => exact fun b hb => h _ (ih _ (mem_of hb))

theorem Reg.swap (h : Reg J y) (h' : Reg (Ideal.span {y} ⊔ J) z) : Reg (Ideal.span {z} ⊔ J) y := fun b hb => by
  obtain ⟨c, hc⟩ := mem_sup.1 hb
  obtain ⟨d, hd⟩ := mem_sup.1 (h' c (mem_sup.2 ⟨b, mem_of (neg_mem hc)⟩))
  exact mem_sup.2 ⟨d, h _ (mem_of (add_mem hc (J.mul_mem_left z hd)))⟩

theorem Reg.mod_pow (h : Reg J y) (h' : Reg (Ideal.span {y} ⊔ J) z) (n : ℕ) : Reg (Ideal.span {y ^ n} ⊔ J) z :=
  fun b hb => by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := mem_sup.1 hb
    obtain ⟨d, hd⟩ := mem_sup.1 (ih (mem_sup.2 ⟨y * c, mem_of hc⟩))
    obtain ⟨e, he⟩ := mem_sup.1 (h' d (mem_sup.2 ⟨c, h.pow n _ (mem_of (sub_mem hc (J.mul_mem_left z hd)))⟩))
    exact mem_sup.2 ⟨e, mem_of (add_mem hd (J.mul_mem_left (y ^ n) he))⟩

def SubfamilySpan (x : ι → B) (s : Finset ι) : Ideal B := Ideal.span (x '' s)

variable {x x' : ι → B} {s t : Finset ι} {i : ι}

theorem spanOn_le_iff : SubfamilySpan x s ≤ J ↔ ∀ i ∈ s, x i ∈ J := Ideal.span_le.trans Set.image_subset_iff
theorem mem_spanOn_of_mem (x : ι → B) (h : i ∈ s) : x i ∈ SubfamilySpan x s := spanOn_le_iff.1 le_rfl i h
theorem spanOn_congr (h : ∀ i ∈ s, x i = x' i) : SubfamilySpan x s = SubfamilySpan x' s := congrArg Ideal.span (Set.image_congr h)
theorem map_spanOn (f : B →+* C) : (SubfamilySpan x s).map f = SubfamilySpan (fun i => f (x i)) s := by
  simp [SubfamilySpan, Ideal.map_span, Set.image_image]
theorem spanOn_univ [Fintype ι] : SubfamilySpan x Finset.univ = Ideal.span (Set.range x) := by simp [SubfamilySpan]
theorem mem_spanOn_iff_exists_sum {b : B} : b ∈ SubfamilySpan x s ↔ ∃ c : ι → B, ∑ i ∈ s, c i * x i = b :=
  Submodule.mem_span_image_finset_iff_exists_fun' B

def Full (x : ι → B) : Prop := ∀ s i, i ∉ s → Reg (SubfamilySpan x s) (x i)

def Strict (I J : Ideal B) (z : B) : Prop := ∀ n : ℕ, ∃ m : ℕ, ∀ b, z * b ∈ J ⊔ I ^ m → b ∈ J ⊔ I ^ n

def Closed (I J : Ideal B) : Prop := ∀ b, (∀ n : ℕ, b ∈ J ⊔ I ^ n) → b ∈ J

theorem down {m n : ℕ} {b : B} (h : b ∈ J ⊔ I ^ m) (hn : n ≤ m) : b ∈ J ⊔ I ^ n :=
  sup_le_sup_left (Ideal.pow_le_pow_right hn) J h

theorem Strict.closed [IsPrecomplete I B] (h : Strict I J z) (hc : Closed I J) : Closed I (Ideal.span {z} ⊔ J) := by
  intro b hb
  simp only [sup_assoc, mem_sup] at hb ⊢
  choose c hb using hb
  choose m hm using h
  obtain ⟨L, hL⟩ := exists_approx I (fun n c => b - z * c ∈ J ⊔ I ^ (m n + n)) ⟨_, hb _⟩ fun n a ha => by
    have h1 := hb (m n + m (n + 1) + (n + 1))
    generalize c _ = a' at h1
    obtain ⟨j, hj, e, he, E⟩ := Submodule.mem_sup.1 (hm n (a' - a) (mem_of (sub_mem (down ha (by omega)) (down h1 (by omega)))))
    exact ⟨a + e, mem_of (add_mem (down h1 (by omega)) (Ideal.mem_sup_left (J.mul_mem_left z hj)))
      (by linear_combination z * E), mem_of he⟩
  refine ⟨L, hc _ fun n => ?_⟩
  obtain ⟨a, h1, h2⟩ := hL n
  exact mem_of (sub_mem (down h1 (by omega)) (Ideal.mem_sup_right (Ideal.mul_mem_left _ z h2)))

theorem Strict.completion (hI : I.FG) (h : Strict I J z) :
    Strict (I.map (algebraMap B (AdicCompletion I B))) (J.map (algebraMap B _)) (algebraMap B _ z) := by
  have h1 := completion_approx hI
  have h2 := completion_algebraMap_mem hI
  generalize algebraMap B (AdicCompletion I B) = f at *
  have key : ∀ (n : ℕ) b, f b ∈ J.map f ⊔ I.map f ^ n ↔ b ∈ J ⊔ I ^ n := fun n b => by
    rw [← Ideal.mem_quotient_iff_mem_sup, Ideal.map_map, ← RingHom.comp_apply, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective', show RingHom.ker ((Ideal.Quotient.mk (I.map f ^ n)).comp f) = I ^ n from
        Ideal.ext fun a => Ideal.Quotient.eq_zero_iff_mem.trans (h2 n a)]
    exact Ideal.Quotient.mk_surjective.forall.2 fun w => (h1 n w).imp fun a h => (Ideal.Quotient.eq.2 h).symm
  intro n
  obtain ⟨m, hm⟩ := h n
  refine ⟨m, fun b hb => ?_⟩
  obtain ⟨a, ha⟩ := h1 (m + n) b
  replace ha : _ ∈ J.map f ⊔ _ := Ideal.mem_sup_right ha
  exact mem_of (add_mem (down ha (by omega)) ((key n a).2 (hm a ((key _ _).1
    (mem_of (sub_mem hb (Ideal.mul_mem_left _ (f z) (down ha (by omega)))) (by rw [map_mul]; ring))))))

def Prim (I : Ideal B) (x : ι → B) : Prop := (∀ i, x i ∈ I) ∧ I ≤ (Ideal.span (Set.range x)).radical

theorem Prim.map (h : Prim I x) (f : B →+* C) : Prim (I.map f) fun i => f (x i) :=
  ⟨fun i => Ideal.mem_map_of_mem _ (h.1 i), map_span_range f x ▸ (Ideal.map_mono h.2).trans (Ideal.map_radical_le f)⟩

variable [DecidableEq ι]

theorem spanOn_insert : SubfamilySpan x (insert i s) = Ideal.span {x i} ⊔ SubfamilySpan x s := by
  simp [SubfamilySpan, Set.image_insert_eq, Ideal.span_insert]
theorem spanOn_eq_sup_erase (h : i ∈ s) : SubfamilySpan x s = Ideal.span {x i} ⊔ SubfamilySpan x (s.erase i) := by
  rw [← spanOn_insert, Finset.insert_erase h]

def Last (x : ι → B) (s : Finset ι) : Prop := ∀ (n : ι → ℕ), ∀ i ∈ s, Reg (SubfamilySpan (fun j => x j ^ n j) (s.erase i)) (x i)

theorem spanOn_pow_update (h : i ∈ s) (n : ι → ℕ) (k : ℕ) :
    SubfamilySpan (fun j => x j ^ Function.update n i k j) s = Ideal.span {x i ^ k} ⊔ SubfamilySpan (fun j => x j ^ n j) (s.erase i) := by
  rw [spanOn_eq_sup_erase h, Function.update_self, spanOn_congr (x' := fun j => x j ^ n j)]
  intro j hj; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem Last.insert (h : Last x s) (hz : i ∉ s → Reg (SubfamilySpan x s) (x i)) : Last x (insert i s) := by
  by_cases hi : i ∈ s
  · rwa [Finset.insert_eq_of_mem hi]
  have key : ∀ t ⊆ s, ∀ n : ι → ℕ, (∀ j ∈ s, j ∉ t → n j = 1) → Reg (SubfamilySpan (fun j => x j ^ n j) s) (x i) := fun t => by
    induction t using Finset.induction_on with
    | empty => intro _ n hn; rw [spanOn_congr (x' := x) fun j hj => by simp [hn j hj]]; exact hz hi
    | insert j t _ ih =>
      intro ht n hn
      rw [Finset.insert_subset_iff] at ht
      have := ih ht.2 (Function.update n j 1) (by grind)
      rw [spanOn_pow_update ht.1, pow_one] at this
      rw [spanOn_eq_sup_erase ht.1]
      exact (h n j ht.1).mod_pow this _
  intro n j hj
  have := key s le_rfl n (by tauto)
  obtain rfl | hj := Finset.mem_insert.1 hj
  · rwa [Finset.erase_insert hi]
  · rw [Finset.erase_insert_of_ne (by grind), spanOn_insert]
    have := key s le_rfl (Function.update n j 1) (by tauto)
    rw [spanOn_pow_update hj, pow_one] at this
    exact (h n j hj).swap (this.pow _)

def Blocks (x : ι → B) (t : Finset ι) : Prop := ∀ s i, i ∉ s → insert i s ⊆ t ∨ t ⊆ s → Reg (SubfamilySpan x s) (x i)

theorem Full.blocks (h : Full x) : Blocks x ∅ := fun s i hi _ => h s i hi

theorem closed_of_strict [IsAdicComplete I B] (h : ∀ s i, i ∉ s → Strict I (SubfamilySpan x s) (x i)) (s : Finset ι) :
    Closed I (SubfamilySpan x s) := by
  induction s using Finset.induction_on with
  | empty => simpa [Closed, SubfamilySpan] using fun b => eq_zero_of_mem_pow I (x := b)
  | insert i s hi ih => rw [spanOn_insert]; exact (h s i hi).closed ih

theorem full_of_strict [IsAdicComplete I B] (h : ∀ s i, i ∉ s → Strict I (SubfamilySpan x s) (x i)) : Full x :=
  fun s i hi b hb => closed_of_strict h s b fun n => (h s i hi n).elim fun _ hm => hm b (Ideal.mem_sup_left hb)

variable [Fintype ι]

theorem Blocks.last (h : Blocks x t) : Last x Finset.univ := by
  have h1 : ∀ s ⊆ t, Last x s := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [Last]
    | insert i s _ ih => exact fun hs => (ih (Finset.insert_subset_iff.1 hs).2).insert fun hi => h s i hi (.inl hs)
  have h2 : ∀ s, Last x (t ∪ s) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact h1 _ (by simp)
    | insert i s _ ih => rw [Finset.union_insert]; exact ih.insert fun hi => h _ i hi (.inr (by simp))
  simpa using h2 tᶜ

theorem Last.strict (h : Last x Finset.univ) (hI : I.FG) (hx : Prim I x) (s : Finset ι) (i : ι) (hi : i ∉ s) :
    Strict I (SubfamilySpan x s) (x i) := by
  intro n
  let e : ι → ℕ := fun j => if j ∈ s then 1 else n + 1
  have he := fun j => mem_spanOn_of_mem (fun j => x j ^ e j) (Finset.mem_univ j)
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := SubfamilySpan (fun j => x j ^ e j) Finset.univ)
    (hx.2.trans (Ideal.radical_le_radical_iff.2 (span_range_le.2 fun j => ⟨_, he j⟩))) hI
  refine ⟨m, fun b hb => ?_⟩
  have := sup_le (spanOn_le_iff.2 fun j hj => mem_of (he j) (by simp [e, hj])) hm hb
  rw [spanOn_eq_sup_erase (Finset.mem_univ i), mem_sup] at this
  obtain ⟨c, hc⟩ := this
  have h1 := h e i (by simp) (b - x i ^ n * c) (mem_of hc (by simp only [e, if_neg hi]; ring))
  have h2 : ∀ j c, x j ^ n * c ∈ SubfamilySpan x s ⊔ I ^ n := fun j c =>
    Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hx.1 j) n))
  refine mem_of (add_mem (spanOn_le_iff.2 (fun j _ => ?_) h1) (h2 i c))
  by_cases hj : j ∈ s
  · exact Ideal.mem_sup_left (by simpa [e, hj] using mem_spanOn_of_mem x hj)
  · simpa [e, hj, pow_succ] using h2 j (x j)

theorem Last.monomial (h : Last x Finset.univ) (d : Multiset ι) (b : B)
    (hb : b * (d.map x).prod ∈ SubfamilySpan (fun j => x j ^ (d.count j + 1)) Finset.univ) : b ∈ Ideal.span (Set.range x) := by
  induction d using Multiset.induction_on with
  | empty => simpa [spanOn_univ] using hb
  | cons i d ih =>
    rw [spanOn_eq_sup_erase (Finset.mem_univ i), mem_sup] at ih hb
    rw [spanOn_congr (x' := fun j => x j ^ (d.count j + 1)) fun j hj => by simp [Finset.ne_of_mem_erase hj]] at hb
    exact ih (hb.imp fun c hc => h _ i (by simp) _ (mem_of hc (by simp; ring)))

theorem Full.exchange [IsAdicComplete I B] (hI : I.FG) (h : Full x) (hx : Prim I x) (hx' : Prim I x')
    (e : ∀ j ≠ i, x' j = x j) : Full x' := by
  refine full_of_strict ((Blocks.last (t := Finset.univ.erase i) ?_).strict hI hx')
  rintro s j hj (hs | hs)
  · rw [e j (Finset.ne_of_mem_erase (hs (by simp))),
      spanOn_congr (x' := x) fun k hk => e k (Finset.ne_of_mem_erase (hs (by simp [hk])))]
    exact h s j hj
  · obtain rfl : j = i := by by_contra hne; exact hj (hs (by simpa))
    obtain rfl : s = Finset.univ.erase j := by grind
    obtain ⟨n, hn⟩ := hx'.2 (hx.1 j)
    rw [← spanOn_univ, spanOn_eq_sup_erase (Finset.mem_univ j), mem_sup] at hn
    rw [spanOn_congr (x' := x) fun k hk => e k (by grind)] at hn ⊢
    obtain ⟨c, hc⟩ := hn
    exact fun b hb => (h _ j hj).pow n b (mem_of (add_mem (Ideal.mul_mem_left _ b hc) (Ideal.mul_mem_left _ c hb)))

variable [IsNoetherianRing R] [IsLocalRing R]

theorem Prim.finite_primes {x : ι → R} (h : Prim (maximalIdeal R) x) (i : ι) :
    {P : Ideal R | P.IsPrime ∧ ¬ maximalIdeal R ≤ P ∧ ∀ j ≠ i, x j ∈ P}.Finite := by
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing R (SubfamilySpan x (Finset.univ.erase i))).subset ?_
  rintro P ⟨h1, h2, h3⟩
  refine ⟨⟨h1, spanOn_le_iff.2 (by simpa using h3)⟩, fun Q hQ hle => ?_⟩
  by_contra hn
  have hd := dim_quot_le_card (I := SubfamilySpan x (Finset.univ.erase i)) (y := fun _ : Unit => x i) (fun _ => h.1 i) (by
    rw [Set.range_const, sup_comm, ← spanOn_eq_sup_erase (Finset.mem_univ i), spanOn_univ]; exact h.2)
  rw [ringKrullDim_quotient] at hd
  have hm := le_maximalIdeal h1.ne_top
  obtain H | H := Order.krullDim_le_one_iff.1 hd ⟨⟨P, h1⟩, hQ.2.trans hle⟩
  · exact hn (H (b := ⟨⟨Q, hQ.1⟩, hQ.2⟩) hle)
  · exact h2 (H (b := ⟨⟨maximalIdeal R, inferInstance⟩, (hQ.2.trans hle).trans hm⟩) hm)

theorem Prim.exists_update {x y : ι → R} (hx : Prim (maximalIdeal R) x) (hy : Prim (maximalIdeal R) y) (i : ι) :
    ∃ z, Prim (maximalIdeal R) (Function.update x i z) ∧ Prim (maximalIdeal R) (Function.update y i z) := by
  obtain ⟨z, hz, hn⟩ := Set.not_subset.1 ((Ideal.subset_union_prime_finite ((hx.finite_primes i).union (hy.finite_primes i))
    (f := id) ⊥ ⊥ (fun P h _ _ => h.elim And.left And.left) (I := maximalIdeal R)).not.2
      (by rintro ⟨P, h | h, h'⟩ <;> exact h.2.1 h'))
  have key : ∀ x : ι → R, Prim (maximalIdeal R) x →
      (∀ P : Ideal R, (P.IsPrime ∧ ¬ maximalIdeal R ≤ P ∧ ∀ j ≠ i, x j ∈ P) → z ∉ P) →
      Prim (maximalIdeal R) (Function.update x i z) := fun x hx H => by
    refine ⟨(Function.forall_update_iff x fun _ a => a ∈ maximalIdeal R).2 ⟨hz, fun j _ => hx.1 j⟩, ?_⟩
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P hP => by_contra fun hm => ?_
    have := (Function.forall_update_iff x fun _ a => a ∈ P).1 (span_range_le.1 hP.1)
    exact H P ⟨hP.2, hm, this.2⟩ this.1
  exact ⟨z, key x hx fun P h h' => hn (Set.mem_biUnion (Or.inl h) h'), key y hy fun P h h' => hn (Set.mem_biUnion (Or.inr h) h')⟩

theorem fg_map (f : R →+* B) : ((maximalIdeal R).map f).FG := Ideal.FG.map (IsNoetherian.noetherian _) f

theorem Full.all (f : R →+* B) [IsAdicComplete ((maximalIdeal R).map f) B] {x y : ι → R} (h : Full fun i => f (x i))
    (hx : Prim (maximalIdeal R) x) (hy : Prim (maximalIdeal R) y) : Full fun i => f (y i) := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ι, ∀ j ∉ s, x j = y j := ⟨Finset.univ, by simp⟩
  induction s using Finset.induction_on generalizing x y with
  | empty => simpa [hs] using h
  | insert i s _ ih =>
    obtain ⟨z, h1, h2⟩ := hx.exists_update hy i
    exact (ih (h.exchange (i := i) (fg_map f) (hx.map f) (h1.map f) (by simp +contextual)) h1 h2 (by grind)).exchange
      (i := i) (fg_map f) (h2.map f) (hy.map f) (by simp +contextual)

theorem isBigCM_of_full [Algebra R B] (hI : (maximalIdeal R).map (algebraMap R B) = I) [IsAdicComplete I B] [Nontrivial B]
    (hn : ∀ b : B, ¬ IsUnit b → b ∈ I.radical) {x : ι → R} (hx : Prim (maximalIdeal R) x)
    (h : Full fun i => algebraMap R B (x i)) : IsBigCM R B := by
  subst hI
  refine ⟨.of_isUnit_or_isUnit_one_sub_self fun b => or_iff_not_imp_left.2 fun hb => ?_,
    (IsAdicComplete.map_algebraMap_iff (S := B) _ _).1 ‹_›, hn, ?_⟩
  · have := (Ideal.isRadical_jacobson ⊥).radical_le_iff.2 (IsAdicComplete.le_jacobson_bot _) (hn b hb)
    convert Ideal.mem_jacobson_bot.1 this (-1) using 1; ring
  intro κ _ z hz i b hb
  classical
  obtain ⟨n, y, hd, hy, hr⟩ := exists_system_of_parameters (span_range_le.2 hz.mem)
  have hc := hz.dim.trans (dim_le_card hx.1 hx.2)
  rw [hd] at hc
  norm_cast at hc
  obtain ⟨e⟩ : Nonempty (Fin n ⊕ κ ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using hc)
  have he := e.injective.extend_apply (Sum.elim y z) 0
  have hp : Prim (maximalIdeal R) (Function.extend e (Sum.elim y z) 0) := by
    refine ⟨fun j => ?_, hr.trans (Ideal.radical_mono (sup_le (span_range_le.2 fun j => Ideal.subset_span ⟨_, he (.inr j)⟩)
      (span_range_le.2 fun j => Ideal.subset_span ⟨_, he (.inl j)⟩)))⟩
    by_cases hj : ∃ k, e k = j
    · obtain ⟨k | k, rfl⟩ := hj <;> rw [he]
      exacts [hy k, hz.mem k]
    · rw [Function.extend_apply' _ _ _ hj]; exact zero_mem _
  have := h.all _ hx hp (({i}ᶜ : Finset κ).image fun j => e (.inr j)) (e (.inr i)) (by simp) b
  simp only [SubfamilySpan, Finset.coe_image, Set.image_image, he, Sum.elim_inr, Finset.coe_compl, Finset.coe_singleton] at this
  rw [Ideal.map_span, Set.image_image] at hb ⊢
  exact this (by rwa [← Algebra.smul_def])

theorem hasBigCM_of_almost (f : R →+* B) {c : B} (hc : c ∉ ((maximalIdeal R).map f).radical) {x : ι → R}
    (hx : Prim (maximalIdeal R) x) (t : Finset ι)
    (h : ∀ s i, i ∉ s → insert i s ⊆ t ∨ t ⊆ s → ∀ b, f (x i) * b ∈ SubfamilySpan (fun j => f (x j)) s → c * b ∈ SubfamilySpan (fun j => f (x j)) s) :
    HasBigCM R := by
  obtain ⟨C, _, _, g, hr, hb⟩ : ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (g : R →+* C),
      ((maximalIdeal R).map g).radical = maximalIdeal C ∧ Blocks (fun i => g (x i)) t := by
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf] at hc
    push Not at hc
    obtain ⟨P, hP, hc⟩ := hc
    have := hP.1.1
    refine ⟨Localization.AtPrime P, inferInstance, inferInstance, (algebraMap _ _).comp f, ?_, fun s i hi hs b hb => ?_⟩
    · rw [← Ideal.map_map, IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes _ P _ hP, Localization.AtPrime.map_eq_maximalIdeal]
    · obtain ⟨b, w, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl b
      simp only [RingHom.comp_apply, IsLocalization.mul_mk'_eq_mk'_of_mul] at hb ⊢
      rw [← map_spanOn, IsLocalization.mk'_mem_map_algebraMap_iff] at hb ⊢
      obtain ⟨v, hv, hb⟩ := hb
      exact ⟨c * v, P.primeCompl.mul_mem hc hv, mem_of (h s i hi hs (v * b) (mem_of hb))⟩
  have hI := fg_map g
  have hs := hb.last.strict hI (hx.map g)
  generalize e : (maximalIdeal R).map g = I at hI hs hr
  have := AdicCompletion.isAdicComplete_self I hI
  let _ := ((algebraMap C (AdicCompletion I C)).comp g).toAlgebra
  have : Nontrivial (AdicCompletion I C) := nontrivial_of_ne 1 0 fun h0 => by
    have := (completion_algebraMap_mem hI 1 1).1 (by rw [map_one, h0]; exact zero_mem _)
    rw [pow_one] at this
    exact hr.le (Ideal.le_radical this) isUnit_one
  refine ⟨AdicCompletion I C, inferInstance, inferInstance, isBigCM_of_full (I := I.map (algebraMap C _))
    ((Ideal.map_map g (algebraMap C _)).symm.trans (congrArg _ e)) (fun b hb => ?_) hx
    (full_of_strict (I := I.map (algebraMap C _)) fun s i hi => ?_)⟩
  · obtain ⟨a, ha⟩ := completion_approx hI 1 b
    rw [pow_one] at ha
    have := isLocalHom_of_le_jacobson_bot _ (IsAdicComplete.le_jacobson_bot (I.map (algebraMap C (AdicCompletion I C))))
    have : a ∈ I.radical := hr.ge fun hu => hb (this.1 _ (by rw [Ideal.Quotient.eq.2 ha]; exact (hu.map _).map _))
    exact mem_of (add_mem (Ideal.le_radical ha) (Ideal.map_radical_le _ (Ideal.mem_map_of_mem _ this)))
  · have := (hs s i hi).completion hI
    rwa [map_spanOn] at this

end ArtinSoluble.CA.Seq
