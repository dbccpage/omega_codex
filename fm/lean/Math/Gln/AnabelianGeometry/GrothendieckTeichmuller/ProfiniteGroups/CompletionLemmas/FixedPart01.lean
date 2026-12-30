import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace FreeProfiniteGroupLemmas

theorem IntervalTwistConjugation.commute_segment_prod {P : Type} [Group P] (x : ℕ → P) (g : P) (a b : ℕ)
    (h : ∀ i, a ≤ i → i < b → Commute g (x i)) : Commute g (seg x a b) := by
  apply Commute.list_prod_right
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  rw [List.mem_range'_1] at hi
  exact h i hi.1 (by omega)

theorem IntervalTwistConjugation.split {P : Type} [Group P] (x : ℕ → P) {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    seg x a c = seg x a b * seg x b c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h2
  unfold seg
  rw [← List.prod_append, ← List.map_append, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
    List.range'_append_1, show a + d + e - a = d + e by omega]

theorem IntervalTwistConjugation.map_segment_prod {G P : Type} [Group G] [Group P] (f : G →* P) (y : ℕ → G) (x : ℕ → P)
    (a b : ℕ) (h : ∀ i < b, f (y i) = x i) : f (seg y a b) = seg x a b := by
  unfold seg
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range'_1] at hi
  exact h i (by omega)

theorem IntervalTwistConjugation.mono {P : Type} [Group P] {n : ℕ} {x : ℕ → P} {L M : List (ℕ × ℕ)}
    {t : ℕ × ℕ → P} (T : CommutingIntervalTwists n x L t) (h : ∀ A ∈ M, A ∈ L) : CommutingIntervalTwists n x M t :=
  ⟨fun A a => T.le A (h A a), fun A a B b => T.lam A (h A a) B (h B b),
    fun A a B b => T.cm A (h A a) B (h B b), fun A a => T.ins A (h A a),
    fun A a => T.out A (h A a)⟩

theorem IntervalTwistConjugation.self {P : Type} [Group P] {n : ℕ} {x : ℕ → P} {L : List (ℕ × ℕ)}
    {t : ℕ × ℕ → P} (T : CommutingIntervalTwists n x L t) {A} (a : A ∈ L) : Commute (t A) (seg x A.1 A.2) := by
  have h := IntervalTwistConjugation.commute_segment_prod x _ A.1 A.2 fun i h1 h2 => T.ins A a i ⟨h1, h2⟩
  have := h.mul_left (Commute.refl (seg x A.1 A.2)).inv_left
  simpa using this

theorem IntervalTwistConjugation.long {P : Type} [Group P] {n : ℕ} {x : ℕ → P} {L : List (ℕ × ℕ)}
    {t : ℕ × ℕ → P} (T : CommutingIntervalTwists n x L t) {A B} (a : A ∈ L) (b : B ∈ L)
    (hl : A.2 - A.1 ≤ B.2 - B.1) : Commute (t A) (seg x B.1 B.2) := by
  have hB := T.le B b
  by_cases hd : ∀ i, InIndexRange A i → ¬InIndexRange B i
  · exact IntervalTwistConjugation.commute_segment_prod x _ _ _ fun i h1 h2 => T.out A a i (by omega) fun h => hd i h ⟨h1, h2⟩
  have hd' := hd
  push Not at hd'
  obtain ⟨j, ⟨j1, j2⟩, j3, j4⟩ := hd'
  have key : B.1 ≤ A.1 ∧ A.2 ≤ B.2 := by
    rcases T.lam A a B b with h | h | h
    · have h1 := (h A.1 ⟨le_rfl, by omega⟩).1
      have h2 := (h (A.2 - 1) ⟨by omega, by omega⟩).2
      omega
    · have h1 := (h B.1 ⟨le_rfl, by omega⟩).1
      have h2 := (h (B.2 - 1) ⟨by omega, by omega⟩).2
      omega
    · exact absurd h hd
  rw [IntervalTwistConjugation.split x key.1 (show A.1 ≤ B.2 by omega),
    IntervalTwistConjugation.split x (show A.1 ≤ A.2 by omega) key.2]
  refine Commute.mul_right ?_ ((IntervalTwistConjugation.self T a).mul_right ?_)
  · exact IntervalTwistConjugation.commute_segment_prod x _ _ _ fun i h1 h2 => T.out A a i (by omega) fun h => by
      have := h.1; omega
  · exact IntervalTwistConjugation.commute_segment_prod x _ _ _ fun i h1 h2 => T.out A a i (by omega) fun h => by
      have := h.2; omega

open Classical in
theorem IntervalTwistConjugation.conj {P : Type} [Group P] {n : ℕ} {x : ℕ → P} {t : ℕ × ℕ → P} (N : ℕ) {i : ℕ}
    (hi : i < n) (L : List (ℕ × ℕ)) (T : CommutingIntervalTwists n x L t)
    (hs : L.Pairwise fun A B => A.2 - A.1 ≤ B.2 - B.1) :
    (L.map t).prod ^ N * x i * ((L.map t).prod ^ N)⁻¹ =
      (((L.filter (InIndexRange · i)).map fun A => seg x A.1 A.2 ^ N).prod)⁻¹ * x i *
        ((L.filter (InIndexRange · i)).map fun A => seg x A.1 A.2 ^ N).prod := by
  induction L with
  | nil => simp
  | cons A L ih =>
    rw [List.pairwise_cons] at hs
    have a : A ∈ A :: L := List.mem_cons_self
    have ih := ih (IntervalTwistConjugation.mono T fun B b => List.mem_cons_of_mem _ b) hs.2
    have c1 : Commute (t A) (L.map t).prod := by
      apply Commute.list_prod_right
      intro y hy
      obtain ⟨B, b, rfl⟩ := List.mem_map.1 hy
      exact T.cm A a B (List.mem_cons_of_mem _ b)
    have c2 : Commute (t A ^ N) ((L.filter (InIndexRange · i)).map fun A => seg x A.1 A.2 ^ N).prod := by
      apply Commute.list_prod_right
      intro y hy
      obtain ⟨B, b, rfl⟩ := List.mem_map.1 hy
      have b := (List.mem_filter.1 b).1
      exact (IntervalTwistConjugation.long T a (List.mem_cons_of_mem _ b) (hs.1 B b)).pow_pow N N
    rw [List.map_cons, List.prod_cons, c1.mul_pow]
    have e : ∀ s r w y : P, r * y * r⁻¹ = w⁻¹ * y * w → Commute s w →
        s * r * y * (s * r)⁻¹ = w⁻¹ * (s * y * s⁻¹) * w := by
      intro s r w y h c
      calc s * r * y * (s * r)⁻¹ = s * (r * y * r⁻¹) * s⁻¹ := by group
        _ = (s * w⁻¹) * y * (w * s⁻¹) := by rw [h]; group
        _ = _ := by rw [c.inv_right.eq, ← c.inv_left.eq]; group
    rw [e _ _ _ _ ih c2]
    by_cases hA : InIndexRange A i
    · rw [List.filter_cons_of_pos (by simpa using hA), List.map_cons, List.prod_cons]
      have c3 := (T.ins A a i hA).pow_left N
      rw [(IntervalTwistConjugation.self T a).eq, (IntervalTwistConjugation.self T a).symm.mul_pow] at c3
      have e2 : ∀ s c w y : P, Commute (c * s) y →
          w⁻¹ * (s * y * s⁻¹) * w = (c * w)⁻¹ * y * (c * w) := by
        intro s c w y h
        calc w⁻¹ * (s * y * s⁻¹) * w = w⁻¹ * c⁻¹ * (c * s * y) * s⁻¹ * w := by group
          _ = _ := by rw [h.eq]; group
      exact e2 _ _ _ _ c3
    · rw [List.filter_cons_of_neg (by simpa using hA), ((T.out A a i hi hA).pow_left N).eq,
        mul_inv_cancel_right]

open Classical in
theorem multiTwistFixedPointsDisc_of_fixedDiscreteCore (h : P1.All) (hf : FreenessUniversalProperty₂) (hd : FixedDiscreteCore) : MultiTwistFixedPointsDisc := by
  intro P _ _ _ n x L0 t V k hx T0 hV hk hc0 p hp hcm
  obtain ⟨L, hL, hs⟩ : ∃ L : List (ℕ × ℕ), L0.Perm L ∧
      L.Pairwise fun A B => A.2 - A.1 ≤ B.2 - B.1 := by
    refine ⟨L0.mergeSort fun A B => decide (A.2 - A.1 ≤ B.2 - B.1),
      (List.mergeSort_perm _ _).symm, ?_⟩
    have := List.pairwise_mergeSort (le := fun A B : ℕ × ℕ => decide (A.2 - A.1 ≤ B.2 - B.1))
      (fun a b c => by simp only [decide_eq_true_eq]; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L0
    simpa only [decide_eq_true_eq] using this
  have T : CommutingIntervalTwists n x L t := IntervalTwistConjugation.mono T0 fun A a => hL.mem_iff.2 a
  have hpr : (L0.map t).prod = (L.map t).prod :=
    (hL.map t).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall_mem_list T0.cm))
  rw [hpr] at hcm
  have c4 := (h.cl P P).2.2.2.1
  change p ∈ (V : Set P)
  rw [← hV.closure_eq, c4]
  intro N0
  let f : FreeGroup (Fin n) →* P := FreeGroup.lift fun i : Fin n => x i
  let y : ℕ → FreeGroup (Fin n) := fun i => if h : i < n then .of ⟨i, h⟩ else 1
  have hy : ∀ i : Fin n, y i = .of i := fun i => by simp [y]
  have hfy : ∀ i < n, f (y i) = x i := fun i hi => by simp [f, y, hi]
  have hsg : ∀ A ∈ L, f (seg y A.1 A.2) = seg x A.1 A.2 := fun A a =>
    IntervalTwistConjugation.map_segment_prod f y x _ _ fun i hi => hfy i (lt_of_lt_of_le hi (T.le A a))
  haveI : Finite (P ⧸ N0.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N0.isOpen
  let N := k * Nat.card (P ⧸ N0.toSubgroup)
  let φ : FreeGroup (Fin n) →* FreeGroup (Fin n) := FreeGroup.lift fun i : Fin n =>
    (((L.filter (InIndexRange · i)).map fun A => seg y A.1 A.2 ^ N).prod)⁻¹ * y i *
      ((L.filter (InIndexRange · i)).map fun A => seg y A.1 A.2 ^ N).prod
  have hφ : ∀ i < n, φ (y i) = (((L.filter (InIndexRange · i)).map fun A => seg y A.1 A.2 ^ N).prod)⁻¹ *
      y i * ((L.filter (InIndexRange · i)).map fun A => seg y A.1 A.2 ^ N).prod := fun i hi =>
    (congrArg φ (hy ⟨i, hi⟩)).trans FreeGroup.lift_apply_of
  obtain ⟨K, K1, K2, hK⟩ := hd n N (P ⧸ N0.toSubgroup) ((QuotientGroup.mk' _).comp f) y L φ
    (V.map (QuotientGroup.mk' _)) hy (Nat.mul_pos hk Nat.card_pos)
    (fun g => by rw [pow_mul, pow_card_eq_one']) T.le T.lam hφ (fun i hi => by
      rcases hc0 i hi with h1 | ⟨A, a, h1, h2⟩
      · exact Or.inl ⟨_, h1, by rw [MonoidHom.comp_apply, hfy i hi]⟩
      · have a := hL.mem_iff.1 a
        exact Or.inr ⟨A, a, h1, _, h2, by rw [MonoidHom.comp_apply, hsg A a]⟩)
  obtain ⟨N1, hN1⟩ := (h.inj _ P f).1 hx K K1 K2
  have hτ : f.comp φ = (MulAut.conj ((L.map t).prod ^ N)).toMonoidHom.comp f := by
    apply FreeGroup.ext_hom
    intro i
    have hw : f ((L.filter (InIndexRange · i)).map fun A => seg y A.1 A.2 ^ N).prod =
        ((L.filter (InIndexRange · i)).map fun A => seg x A.1 A.2 ^ N).prod := by
      rw [map_list_prod, List.map_map]
      congr 1
      apply List.map_congr_left
      intro A a
      rw [Function.comp_apply, map_pow, hsg A (List.mem_filter.1 a).1]
    change f (φ _) = _ * f _ * _
    rw [← hy, hφ i i.2, map_mul, map_mul, map_inv, hw, hfy i i.2, IntervalTwistConjugation.conj N i.2 L T hs]
  obtain ⟨s, hs1, hs2⟩ := (c4 _ p).1 hp (N0 ⊓ N1)
  have hle : Subgroup.closure (x '' Set.Iio n) ≤ f.range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨y i, hfy i hi⟩
  obtain ⟨q, rfl⟩ := hle hs1
  have u0 : (f q)⁻¹ * p ∈ N0.toSubgroup := hs2.1
  have u1 : (f q)⁻¹ * p ∈ N1.toSubgroup := hs2.2
  have cτ : Commute ((L.map t).prod ^ N) p := by
    rw [pow_mul]; exact hcm.pow_left _
  have e : f (φ q) = (L.map t).prod ^ N * f q * ((L.map t).prod ^ N)⁻¹ := DFunLike.congr_fun hτ q
  generalize (L.map t).prod ^ N = τ at cτ e
  obtain ⟨v, hv, hvq⟩ := hK q (hN1 (by
    rw [Subgroup.mem_comap, map_mul, map_inv, e]
    have := N1.toSubgroup.mul_mem u1 (N1.isNormal'.conj_mem _ (N1.toSubgroup.inv_mem u1) τ)
    convert this using 1
    calc (f q)⁻¹ * (τ * f q * τ⁻¹) = (f q)⁻¹ * (τ * p) * p⁻¹ * f q * τ⁻¹ := by group
      _ = _ := by rw [cτ.eq]; group))
  have hv2 : v⁻¹ * f q ∈ N0.toSubgroup := QuotientGroup.eq.1 hvq
  refine ⟨v, hv, ?_⟩
  have := N0.toSubgroup.mul_mem hv2 u0
  rw [mul_assoc, mul_inv_cancel_left] at this
  exact this

end FreeProfiniteGroupLemmas
end PadicSections.GrothendieckTeichmullerTheory
end
