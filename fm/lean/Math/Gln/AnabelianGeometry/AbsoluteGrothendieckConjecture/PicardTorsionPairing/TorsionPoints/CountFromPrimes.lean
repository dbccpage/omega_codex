import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.DivisibilityTorsionPairing

namespace AbsoluteGrothendieck.PicTorsionPairing

theorem exists_nsmul_eq_of_torsion_of_primary_divisible {A : Type} [AddCommGroup A] {l : ℕ} (hl : l.Prime)
    (h : ∀ (m : ℕ) (x : A), l ^ m • x = 0 → ∃ y : A, l • y = x) {n : ℕ} (hn : n ≠ 0) {x : A} (hx : n • x = 0) :
    ∃ y : A, l • y = x := by
  obtain ⟨e, c, hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn l hl.ne_one
  obtain ⟨y, hy⟩ := h e (c • x) (by rw [← mul_smul]; exact hx)
  have hco : IsCoprime (l : ℤ) (c : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl).2 hc)
  obtain ⟨a, b, hab⟩ := hco
  refine ⟨a • x + b • y, ?_⟩
  rw [smul_add, smul_comm l b y, hy, ← natCast_zsmul, ← natCast_zsmul, ← mul_smul, ← mul_smul, ← add_smul,
    mul_comm (l : ℤ), hab, one_smul]

def chT (A : Type) [AddCommGroup A] (m : ℕ) : AddSubgroup A := (nsmulAddMonoidHom m : A →+ A).ker

theorem mem_nsmul_torsion_iff {A : Type} [AddCommGroup A] {m : ℕ} {x : A} : x ∈ chT A m ↔ m • x = 0 := Iff.rfl

theorem ncard_nsmul_eq_zero_eq_card_torsion (A : Type) [AddCommGroup A] (m : ℕ) : {x : A | m • x = 0}.ncard = Nat.card (chT A m) := rfl

theorem card_torsion_mul_of_divisible₂ {A : Type} [AddCommGroup A] (l m : ℕ) (h : ∀ x : A, m • x = 0 → ∃ y : A, l • y = x) :
    Nat.card (chT A (m * l)) = Nat.card (chT A m) * Nat.card (chT A l) := by
  let f : chT A (m * l) →+ chT A m :=
    ((nsmulAddMonoidHom l : A →+ A).comp (chT A (m * l)).subtype).codRestrict (chT A m) fun x => by
      have := mem_nsmul_torsion_iff.1 x.2
      rw [mul_smul] at this
      exact this
  have hf : Function.Surjective f := fun x => by
    obtain ⟨y, hy⟩ := h x (mem_nsmul_torsion_iff.1 x.2)
    exact ⟨⟨y, mem_nsmul_torsion_iff.2 (by rw [mul_smul, hy]; exact mem_nsmul_torsion_iff.1 x.2)⟩, Subtype.ext hy⟩
  have e : f.ker ≃ chT A l :=
    { toFun := fun x => ⟨x.1.1, mem_nsmul_torsion_iff.2 (congrArg Subtype.val x.2)⟩
      invFun := fun x => ⟨⟨x.1, mem_nsmul_torsion_iff.2 (by rw [mul_smul, mem_nsmul_torsion_iff.1 x.2, smul_zero])⟩, Subtype.ext (mem_nsmul_torsion_iff.1 x.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv, Nat.card_congr e]

theorem torsion_count_of_prime_torsion_count : Tors_Cut := by
  intro A _ d n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn h
    rcases hn.eq_or_lt with rfl | h1
    · simp
    · obtain ⟨l, hl, m, rfl⟩ := Nat.exists_prime_and_dvd h1.ne'
      have hm : m ≠ 0 := by rintro rfl; simp at h1
      have h2 := h l hl (dvd_mul_right _ _)
      have h3 := ih m (by have := hl.two_le; nlinarith [Nat.pos_of_ne_zero hm]) (Nat.pos_of_ne_zero hm)
        fun q hq hd => h q hq (hd.mul_left _)
      rw [ncard_nsmul_eq_zero_eq_card_torsion, mul_comm, card_torsion_mul_of_divisible₂ l m fun x hx => exists_nsmul_eq_of_torsion_of_primary_divisible hl h2.2 hm hx, ← ncard_nsmul_eq_zero_eq_card_torsion, ← ncard_nsmul_eq_zero_eq_card_torsion, h3, h2.1, mul_pow]

theorem exists_nsmul_eq_of_forall_prime_dvd {A : Type} [AddCommGroup A] (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ l : ℕ, l.Prime → l ∣ n → ∀ x : A, ∃ y : A, l • y = x) : ∀ x : A, ∃ y : A, n • y = x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x
    rcases hn.eq_or_lt with rfl | h1
    · exact ⟨x, one_smul _ _⟩
    · obtain ⟨l, hl, m, rfl⟩ := Nat.exists_prime_and_dvd h1.ne'
      have hm : m ≠ 0 := by rintro rfl; simp at h1
      obtain ⟨y, rfl⟩ := h l hl (dvd_mul_right _ _) x
      obtain ⟨z, rfl⟩ := ih m (by have := hl.two_le; nlinarith [Nat.pos_of_ne_zero hm]) (Nat.pos_of_ne_zero hm)
        (fun q hq hd => h q hq (hd.mul_left _)) y
      exact ⟨z, mul_smul _ _ _⟩

end AbsoluteGrothendieck.PicTorsionPairing
