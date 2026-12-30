import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Defs

namespace AbsoluteGrothendieck.VertexKernelTriviality.CharacterCentralisers
noncomputable section
variable {l : ℕ} [Fact l.Prime]

theorem exists_injective_character_of_cyclic {R : Type} [Group R] [Finite R] (hp : IsPGroup l R) (g : R) (hg : ∀ x : R, x ∈ Subgroup.zpowers g) :
    ∃ (e : ℕ) (χ : R →* Multiplicative (ZMod (l ^ e))), Function.Injective χ ∧ χ g = Multiplicative.ofAdd 1 ∧
      Nat.card R = l ^ e := by
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hp
  exact ⟨e, (zmodMulEquivOfGenerator hg he).symm.toMonoidHom, (zmodMulEquivOfGenerator hg he).symm.injective,
    zmodMulEquivOfGenerator_symm_apply_generator hg he, he⟩

def zmodReductionHom {m n : ℕ} (h : m ∣ n) : Multiplicative (ZMod n) →* Multiplicative (ZMod m) :=
  (ZMod.castHom h (ZMod m)).toAddMonoidHom.toMultiplicative

theorem zmodReductionHom_intCast {m n : ℕ} (h : m ∣ n) (i : ℤ) :
    zmodReductionHom h (Multiplicative.ofAdd (i : ZMod n)) = Multiplicative.ofAdd (i : ZMod m) := by
  show Multiplicative.ofAdd (ZMod.castHom h (ZMod m) (i : ZMod n)) = _
  rw [map_intCast]

theorem zmodReductionHom_surjective {m n : ℕ} (h : m ∣ n) : Function.Surjective (zmodReductionHom h) := by
  intro y
  obtain ⟨i, hi⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
  exact ⟨_, by rw [zmodReductionHom_intCast h i, hi]; rfl⟩

theorem exists_character_of_not_mem_zpowers {R : Type} [Group R] [Finite R] (hp : IsPGroup l R) (a b : R)
    (hgen : ∀ B : Subgroup R, a ∈ B → b ∈ B → B = ⊤) (h : a ∉ Subgroup.zpowers b) :
    ∃ χ : R →* Multiplicative (ZMod l), χ a = Multiplicative.ofAdd 1 ∧ χ b = 1 := by
  have := hp.isNilpotent
  rcases eq_top_or_exists_le_coatom (Subgroup.zpowers b) with h0 | ⟨B, hB, hb⟩
  · exact absurd (h0 ▸ Subgroup.mem_top a) h
  have hn : B.Normal := Subgroup.NormalizerCondition.normal_of_coatom B normalizerCondition_of_isNilpotent hB
  have hbB : b ∈ B := hb (Subgroup.mem_zpowers b)
  have hb1 : (QuotientGroup.mk' B) b = 1 := (QuotientGroup.eq_one_iff b).2 hbB
  have hg : ∀ x : R ⧸ B, x ∈ Subgroup.zpowers ((QuotientGroup.mk' B) a) := by
    intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective B x
    have := hgen ((Subgroup.zpowers ((QuotientGroup.mk' B) a)).comap (QuotientGroup.mk' B))
      (Subgroup.mem_zpowers _) (by rw [Subgroup.mem_comap, hb1]; exact Subgroup.one_mem _)
    exact Subgroup.mem_comap.1 (this ▸ Subgroup.mem_top x)
  obtain ⟨e, χ, -, h1, hc⟩ := exists_injective_character_of_cyclic (hp.to_quotient B) _ hg
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, Nat.card_eq_one_iff_unique] at hc
    have := hc.1
    have ha : a ∈ B := (QuotientGroup.eq_one_iff a).1 (Subsingleton.elim _ _)
    exact hB.1 (hgen B ha hbB)
  refine ⟨(zmodReductionHom (dvd_pow_self l he)).comp (χ.comp (QuotientGroup.mk' B)), ?_, ?_⟩
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h1]
    simpa using zmodReductionHom_intCast (dvd_pow_self l he) 1
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hb1, map_one, map_one]

theorem exists_subgroup_generated_by_two {Q : Type} [Group Q] (a b : Q) : ∃ (H : Subgroup Q) (ha : a ∈ H) (hb : b ∈ H),
    ∀ B : Subgroup H, (⟨a, ha⟩ : H) ∈ B → (⟨b, hb⟩ : H) ∈ B → B = ⊤ := by
  refine ⟨Subgroup.closure {a, b}, Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp),
    fun B h1 h2 => ?_⟩
  have : Subgroup.closure {a, b} ≤ B.map (Subgroup.subtype _) := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨_, h1, rfl⟩
    · exact ⟨_, h2, rfl⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy, hxy⟩ := this x.2
  have : y = x := Subtype.ext hxy
  exact this ▸ hy

theorem subtype_mk_notMem_zpowers {Q : Type} [Group Q] {H : Subgroup Q} {a b : Q} (ha : a ∈ H) (hb : b ∈ H)
    (h : a ∉ Subgroup.zpowers b) : (⟨a, ha⟩ : H) ∉ Subgroup.zpowers (⟨b, hb⟩ : H) := by
  rintro ⟨i, hi⟩
  exact h ⟨i, congrArg Subtype.val hi⟩

theorem exists_character_pair_on_two_generators {Q : Type} [Group Q] [Finite Q] (hp : IsPGroup l Q) (a b : Q) (h : a ∉ Subgroup.zpowers b)
    (h' : b ∉ Subgroup.zpowers a) : ∃ (H : Subgroup Q) (ha : a ∈ H) (hb : b ∈ H)
      (χ : H →* Multiplicative (ZMod l) × Multiplicative (ZMod l)),
      χ ⟨a, ha⟩ = (Multiplicative.ofAdd 1, 1) ∧ χ ⟨b, hb⟩ = (1, Multiplicative.ofAdd 1) := by
  obtain ⟨H, ha, hb, hg⟩ := exists_subgroup_generated_by_two a b
  obtain ⟨χ1, h1, h2⟩ := exists_character_of_not_mem_zpowers (hp.to_subgroup H) _ _ hg (subtype_mk_notMem_zpowers ha hb h)
  obtain ⟨χ2, h3, h4⟩ := exists_character_of_not_mem_zpowers (hp.to_subgroup H) _ _ (fun B x y => hg B y x) (subtype_mk_notMem_zpowers hb ha h')
  exact ⟨H, ha, hb, χ1.prod χ2, by simp [h1, h4], by simp [h2, h3]⟩

theorem exists_character_separating_two {Q : Type} [Group Q] [Finite Q] (hp : IsPGroup l Q) (a b : Q) :
    ∃ (H : Subgroup Q) (ha : a ∈ H) (hb : b ∈ H) (n e : ℕ) (χ : H →* Multiplicative (ZMod n)),
      n = l ^ e ∧ (χ ⟨a, ha⟩ = χ ⟨b, hb⟩ → a = b) := by
  by_cases h : a ∈ Subgroup.zpowers b
  · obtain ⟨e, χ, hχ, -, -⟩ := exists_injective_character_of_cyclic (hp.to_subgroup (Subgroup.zpowers b)) ⟨b, Subgroup.mem_zpowers b⟩
      (fun x => by obtain ⟨x, i, rfl⟩ := x; exact ⟨i, rfl⟩)
    exact ⟨_, h, Subgroup.mem_zpowers b, _, e, χ, rfl, fun h1 => congrArg Subtype.val (hχ h1)⟩
  · obtain ⟨H, ha, hb, hg⟩ := exists_subgroup_generated_by_two a b
    obtain ⟨χ1, h1, h2⟩ := exists_character_of_not_mem_zpowers (hp.to_subgroup H) _ _ hg (subtype_mk_notMem_zpowers ha hb h)
    refine ⟨H, ha, hb, l, 1, χ1, (pow_one l).symm, fun h3 => ?_⟩
    rw [h1, h2] at h3
    exact absurd (show (1 : ZMod l) = 0 from h3) one_ne_zero

theorem zmodReductionHom_eq_of_zpow_eq (e v : ℕ) (x x' : Multiplicative (ZMod (l ^ (e + v)))) (a : ℤ) (h : x ^ a = x' ^ a)
    (ha : ¬ ((l : ℤ) ^ v ∣ a)) : zmodReductionHom (pow_dvd_pow l (Nat.le_add_right e v)) x =
      zmodReductionHom (pow_dvd_pow l (Nat.le_add_right e v)) x' := by
  obtain ⟨i, hi⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x')
  have hx : x = Multiplicative.ofAdd (i : ZMod (l ^ (e + v))) := by rw [hi]; rfl
  have hx' : x' = Multiplicative.ofAdd (j : ZMod (l ^ (e + v))) := by rw [hj]; rfl
  rw [hx, hx', ← ofAdd_zsmul, ← ofAdd_zsmul] at h
  have h1 : ((a * i : ℤ) : ZMod (l ^ (e + v))) = ((a * j : ℤ) : ZMod (l ^ (e + v))) := by
    have := Multiplicative.ofAdd.injective h
    simpa using this
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← mul_sub] at h1
  rw [hx, hx', zmodReductionHom_intCast, zmodReductionHom_intCast]
  congr 1
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast at h1 ⊢
  have hl : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  by_contra h2
  rw [pow_dvd_iff_le_emultiplicity] at h1 h2 ha
  rw [emultiplicity_mul hl, Nat.cast_add, add_comm] at h1
  exact absurd h1 (not_le.2 (WithTop.add_lt_add (not_le.1 ha) (not_le.1 h2)))

end
end AbsoluteGrothendieck.VertexKernelTriviality.CharacterCentralisers
