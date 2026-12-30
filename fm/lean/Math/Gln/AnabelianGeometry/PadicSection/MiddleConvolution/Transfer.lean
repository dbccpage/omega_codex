import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Characters

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution

variable {G : Type} [Group G] [TopologicalSpace G] {H K : Subgroup G} {I : Set G}

theorem IsCharacterOn.map_mul_pow_relIndex {R : Type} [Field R] [CharZero R] [TopologicalSpace R]
    {c : G → R} (hc : IsCharacterOn K c) [(K.subgroupOf H).Normal] (hi : K.relIndex H ≠ 0)
    (hinv : ∀ a ∈ H, ∀ b, c (a⁻¹ * b * a) = c b) (a b : H) :
    c ((a * b) ^ K.relIndex H) = c (a ^ K.relIndex H) + c (b ^ K.relIndex H) := by
  have := Subgroup.fintypeOfIndexNeZero hi
  let u (a : H) (q : H ⧸ K.subgroupOf H) : H := ((a : H ⧸ K.subgroupOf H) * q).out⁻¹ * (a * q.out)
  have hu (a q) : (u a q).1 ∈ K := QuotientGroup.eq (s := K.subgroupOf H) |>.1 (by simp)
  let T (a : H) := ∑ q, c (u a q)
  have hT (a b : H) : T (a * b) = T a + T b := by
    simp only [T]
    rw [← Equiv.sum_comp (Equiv.mulLeft (b : H ⧸ K.subgroupOf H)) fun q => c (u a q),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← hc.map_mul (hu _ _) (hu _ _)]
    simp [u, mul_assoc]
  have hK (a : H) (ha : a ∈ K.subgroupOf H) : T a = K.relIndex H * c a := by
    have e (q) : c (u a q) = c a := by
      simpa [u, (QuotientGroup.eq_one_iff a).2 ha, mul_assoc] using hinv _ q.out.2 a
    simp [T, e, Subgroup.relIndex, Subgroup.index]
  have hpow (a : H) (n : ℕ) : T (a ^ n) = n * T a := by
    induction n with
    | zero => simpa using hT 1 1
    | succ n ih => rw [pow_succ, hT, ih, Nat.cast_succ, add_one_mul]
  have (a : H) : T a = c (a ^ K.relIndex H) := mul_left_cancel₀ (Nat.cast_ne_zero.2 hi) <|
    (hpow a _).symm.trans (hK _ ((K.subgroupOf H).pow_index_mem a))
  rw [← this, ← this, ← hT, this]
  rfl

theorem exists_restriction [IsTopologicalGroup G] (l : ℕ) [Fact l.Prime] (hle : K ≤ H)
    (hn : ∀ a ∈ H, ∀ b ∈ K, a * b * a⁻¹ ∈ K) (hi : K.relIndex H ≠ 0)
    (hI : ∀ a ∈ I, ∀ n : ℕ, a ^ n ∈ I) :
    ∃ r : characters l H I →ₗ[ℚ_[l]] characters l K I, Function.Injective r ∧
      (∀ c, ∀ a ∈ K, (r c).1 a = c.1 a) ∧
      ∀ c, c ∈ LinearMap.range r ↔ ∀ a ∈ H, ∀ b, c.1 (a⁻¹ * b * a) = c.1 b := by
  have : (K.subgroupOf H).Normal := ⟨fun b hb a => hn a a.2 b hb⟩
  have hpow {a} (ha : a ∈ H) : a ^ K.relIndex H ∈ K := (K.subgroupOf H).pow_index_mem ⟨a, ha⟩
  have extend {L : Subgroup G} {c : G → ℚ_[l]} (hc : IsCharacterOn L c) (h : ∀ a ∈ I, c a = 0) :
      (L : Set G).indicator c ∈ characters l L I :=
    ⟨⟨hc.1.congr Set.eqOn_indicator, fun ha hb => by simp [ha, hb, L.mul_mem ha hb, hc.map_mul]⟩,
      fun a ha => by simp [ha], fun a ha => by simp [h a ha]⟩
  let r : characters l H I →ₗ[ℚ_[l]] characters l K I :=
    { toFun c := ⟨_, extend (c.2.1.mono hle) c.2.2.2⟩
      map_add' c d := Subtype.ext (Set.indicator_add' _ c.1 d.1)
      map_smul' t c := Subtype.ext (Set.indicator_const_smul _ t c.1) }
  have hr (c a) (ha : a ∈ K) : (r c).1 a = c.1 a := Set.indicator_of_mem ha _
  refine ⟨r, (injective_iff_map_eq_zero r).2 fun c hc => ?_, hr, fun c => ⟨?_, fun hc => ?_⟩⟩
  · ext a
    by_cases ha : a ∈ H
    · simpa [hc, c.2.1.map_pow ha, hi] using (hr c _ (hpow ha)).symm
    · exact c.2.2.1 a ha
  · rintro ⟨c, rfl⟩ a ha b
    by_cases hb : b ∈ K
    · simpa [hr c b hb] using (hr c _ (hn _ (H.inv_mem ha) b hb)).trans
        (c.2.1.map_conj (H.inv_mem ha) (hle hb))
    · rw [(r c).2.2.1 b hb, (r c).2.2.1 _ fun h => hb (by simpa [mul_assoc] using hn a ha _ h)]
  · have hd : IsCharacterOn H fun a => c.1 (a ^ K.relIndex H) / K.relIndex H :=
      ⟨(c.2.1.1.comp (continuousOn_pow _) fun _ => hpow).div_const _, fun ha hb => by
        rw [← add_div, c.2.1.map_mul_pow_relIndex hi hc ⟨_, ha⟩ ⟨_, hb⟩]⟩
    refine ⟨⟨_, extend hd fun a ha => by simp [c.2.2.2 _ (hI a ha _)]⟩, ?_⟩
    ext a
    by_cases ha : a ∈ K
    · simp [hr _ a ha, hle ha, c.2.1.map_pow ha, hi]
    · rw [(r _).2.2.1 a ha, c.2.2.1 a ha]

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
