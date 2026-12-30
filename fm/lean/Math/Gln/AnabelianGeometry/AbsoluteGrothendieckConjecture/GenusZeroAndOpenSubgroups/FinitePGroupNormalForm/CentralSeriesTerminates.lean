import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.FinitePGroupNormalForm
variable (p : ℕ) [Fact p.Prime]

theorem lowerPCentralSeries_normal (P : Type) [Group P] : ∀ k, (lam p P k).Normal
  | 0 => by
    show (⊤ : Subgroup P).Normal
    infer_instance
  | k + 1 => by
    have := lowerPCentralSeries_normal P k
    have h1 : (Subgroup.closure {z | ∃ a ∈ lam p P k, z = a ^ p}).Normal := by
      constructor
      intro n hn g
      induction hn using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact Subgroup.subset_closure ⟨g * a * g⁻¹, Subgroup.Normal.conj_mem inferInstance a ha g,
          (conj_pow).symm⟩
      | one => simp
      | mul x y _ _ hx hy =>
        have e : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
        rw [e]
        exact mul_mem hx hy
      | inv x _ hx =>
        have e : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
        rw [e]
        exact inv_mem hx
    show (Subgroup.closure {z | ∃ a ∈ lam p P k, z = a ^ p} ⊔ ⁅lam p P k, (⊤ : Subgroup P)⁆).Normal
    infer_instance

theorem lowerPCentralSeries_succ_le (P : Type) [Group P] (k : ℕ) : lam p P (k + 1) ≤ lam p P k := by
  have := lowerPCentralSeries_normal p P k
  show Subgroup.closure {z | ∃ a ∈ lam p P k, z = a ^ p} ⊔ ⁅lam p P k, (⊤ : Subgroup P)⁆ ≤ _
  refine sup_le ((Subgroup.closure_le _).2 ?_) (Subgroup.commutator_le_left _ _)
  rintro _ ⟨a, ha, rfl⟩
  exact pow_mem ha p

theorem lowerPCentralSeries_antitone (P : Type) [Group P] : Antitone (lam p P) :=
  antitone_nat_of_succ_le (lowerPCentralSeries_succ_le p P)

theorem pow_mem_lowerPCentralSeries_succ (P : Type) [Group P] (k : ℕ) {a : P} (ha : a ∈ lam p P k) :
    a ^ p ∈ lam p P (k + 1) :=
  (le_sup_left : Subgroup.closure {z | ∃ a ∈ lam p P k, z = a ^ p} ≤
    Subgroup.closure {z | ∃ a ∈ lam p P k, z = a ^ p} ⊔ ⁅lam p P k, (⊤ : Subgroup P)⁆)
    (Subgroup.subset_closure ⟨a, ha, rfl⟩)

theorem commutator_le_lowerPCentralSeries_succ (P : Type) [Group P] (k : ℕ) :
    ⁅lam p P k, (⊤ : Subgroup P)⁆ ≤ lam p P (k + 1) :=
  (le_sup_right : ⁅lam p P k, (⊤ : Subgroup P)⁆ ≤
    Subgroup.closure {z | ∃ a ∈ lam p P k, z = a ^ p} ⊔ ⁅lam p P k, (⊤ : Subgroup P)⁆)

theorem lowerPCentralSeries_map_le {P P' : Type} [Group P] [Group P'] (f : P →* P') :
    ∀ k, (lam p P k).map f ≤ lam p P' k
  | 0 => le_top
  | k + 1 => by
    have ih := lowerPCentralSeries_map_le f k
    show (Subgroup.closure {z | ∃ a ∈ lam p P k, z = a ^ p} ⊔ ⁅lam p P k, (⊤ : Subgroup P)⁆).map f ≤
      Subgroup.closure {z | ∃ a ∈ lam p P' k, z = a ^ p} ⊔ ⁅lam p P' k, (⊤ : Subgroup P')⁆
    rw [Subgroup.map_sup, MonoidHom.map_closure, Subgroup.map_commutator]
    refine sup_le_sup ((Subgroup.closure_le _).2 ?_) (Subgroup.commutator_mono ih le_top)
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact Subgroup.subset_closure ⟨f a, ih (Subgroup.mem_map_of_mem f ha), map_pow f a p⟩

theorem exists_lowerPCentralSeries_eq_bot_of_card_le : ∀ (n : ℕ) (P : Type) [Group P] [Finite P], IsPGroup p P → Nat.card P ≤ n →
    ∃ k, lam p P k = ⊥ := by
  intro n
  induction n with
  | zero =>
    intro P _ _ _ h
    exact absurd h (by have := Nat.card_pos (α := P); omega)
  | succ n ih =>
    intro P _ _ hP hn
    rcases subsingleton_or_nontrivial P with hs | hs
    · exact ⟨0, Subsingleton.elim _ _⟩
    · have := hP.center_nontrivial
      have hd : p ∣ Nat.card (Subgroup.center P) := by
        rcases (hP.to_subgroup (Subgroup.center P)).card_eq_or_dvd with h | h
        · exact absurd h (by have := Finite.one_lt_card (α := Subgroup.center P); omega)
        · exact h
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hd
      have hzp : (z : P) ^ p = 1 := by
        have := pow_orderOf_eq_one z
        rw [hz] at this
        exact_mod_cast congrArg Subtype.val this
      have hz1 : (z : P) ≠ 1 := by
        intro h
        have : z = 1 := Subtype.ext h
        rw [this, orderOf_one] at hz
        exact (Fact.out : p.Prime).one_lt.ne hz
      have hZc : ∀ a ∈ Subgroup.zpowers (z : P), a ∈ Subgroup.center P := by
        intro a ha
        exact (Subgroup.zpowers_le.2 z.2) ha
      have hZp : ∀ a ∈ Subgroup.zpowers (z : P), a ^ p = 1 := by
        intro a ha
        obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hzp, one_zpow]
      have hZn : (Subgroup.zpowers (z : P)).Normal := by
        constructor
        intro a ha g
        have := Subgroup.mem_center_iff.1 (hZc a ha) g
        rw [this, mul_inv_cancel_right]
        exact ha
      have hlt : Nat.card (P ⧸ Subgroup.zpowers (z : P)) ≤ n := by
        have h1 := Subgroup.index_mul_card (Subgroup.zpowers (z : P))
        have h2 : 1 < Nat.card (Subgroup.zpowers (z : P)) := by
          have : Nontrivial (Subgroup.zpowers (z : P)) :=
            ⟨⟨⟨(z : P), Subgroup.mem_zpowers _⟩, 1, fun h => hz1 (congrArg Subtype.val h)⟩⟩
          exact Finite.one_lt_card
        have h3 : 0 < (Subgroup.zpowers (z : P)).index := Nat.card_pos
        have h4 : (Subgroup.zpowers (z : P)).index = Nat.card (P ⧸ Subgroup.zpowers (z : P)) := rfl
        rw [← h4]
        nlinarith
      obtain ⟨k, hk⟩ := ih (P ⧸ Subgroup.zpowers (z : P)) (hP.to_quotient _) hlt
      have hle : lam p P k ≤ Subgroup.zpowers (z : P) := by
        intro x hx
        have := lowerPCentralSeries_map_le p (QuotientGroup.mk' (Subgroup.zpowers (z : P))) k
          (Subgroup.mem_map_of_mem _ hx)
        rw [hk, Subgroup.mem_bot] at this
        exact (QuotientGroup.eq_one_iff x).1 this
      refine ⟨k + 1, ?_⟩
      rw [eq_bot_iff]
      show Subgroup.closure {z | ∃ a ∈ lam p P k, z = a ^ p} ⊔ ⁅lam p P k, (⊤ : Subgroup P)⁆ ≤ ⊥
      refine sup_le ((Subgroup.closure_le _).2 ?_) (Subgroup.commutator_le.2 ?_)
      · rintro _ ⟨a, ha, rfl⟩
        exact Subgroup.mem_bot.2 (hZp a (hle ha))
      · intro a ha t _
        rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
        exact (Subgroup.mem_center_iff.1 (hZc a (hle ha)) t).symm

theorem exists_lowerPCentralSeries_eq_bot (P : Type) [Group P] [Finite P] (hP : IsPGroup p P) : ∃ k, lam p P k = ⊥ :=
  exists_lowerPCentralSeries_eq_bot_of_card_le p _ P hP le_rfl

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.FinitePGroupNormalForm
