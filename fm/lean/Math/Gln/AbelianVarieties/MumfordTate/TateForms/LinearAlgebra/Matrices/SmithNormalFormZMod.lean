import Mathlib

open Matrix
namespace MumfordTateTateForms.T

section Ops
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def smithFormRelation (t t' : Matrix ι ι R) : Prop := ∃ U V : (Matrix ι ι R)ˣ, U.1 * t * V.1 = t'

theorem smithFormRelation_refl (t : Matrix ι ι R) : smithFormRelation t t := ⟨1, 1, by simp⟩

theorem smithFormRelation_trans {t t' t'' : Matrix ι ι R} (h : smithFormRelation t t') (h' : smithFormRelation t' t'') :
    smithFormRelation t t'' := by
  obtain ⟨U, V, rfl⟩ := h
  obtain ⟨U', V', rfl⟩ := h'
  exact ⟨U' * U, V * V', by simp [Matrix.mul_assoc]⟩

theorem exists_smithFormRelation_perm_columns (t : Matrix ι ι R) (σ : Equiv.Perm ι) :
    ∃ t', smithFormRelation t t' ∧ ∀ i j, t' i j = t i (σ j) := by
  let P : Matrix ι ι R := of fun l j => if l = σ j then 1 else 0
  let Q : Matrix ι ι R := of fun l j => if l = σ.symm j then 1 else 0
  have hPQ : P * Q = 1 := by
    ext i j
    simp only [P, Q, mul_apply, of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Equiv.apply_symm_apply, one_apply]
  have hQP : Q * P = 1 := by
    ext i j
    simp only [P, Q, mul_apply, of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Equiv.symm_apply_apply, one_apply]
  refine ⟨t * P, ⟨1, ⟨P, Q, hPQ, hQP⟩, by simp⟩, fun i j => ?_⟩
  simp only [P, mul_apply, of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem exists_smithFormRelation_add_row (t : Matrix ι ι R) (c : ι → R) (a : ι) (hc : c a = 0) :
    ∃ t', smithFormRelation t t' ∧ ∀ i j, t' i j = t i j + c i * t a j := by
  let M : Matrix ι ι R := of fun i j => if j = a then c i else 0
  have hM : M * M = 0 := by
    ext i j
    simp [M, mul_apply, hc]
  have h1 : (1 + M) * (1 - M) = 1 := by
    rw [show (1 + M) * (1 - M) = 1 - M * M by noncomm_ring, hM, sub_zero]
  have h2 : (1 - M) * (1 + M) = 1 := by
    rw [show (1 - M) * (1 + M) = 1 - M * M by noncomm_ring, hM, sub_zero]
  refine ⟨(1 + M) * t, ⟨⟨1 + M, 1 - M, h1, h2⟩, 1, by simp⟩, fun i j => ?_⟩
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  simp [M, mul_apply]

theorem exists_smithFormRelation_add_column (t : Matrix ι ι R) (r : ι → R) (a : ι) (hr : r a = 0) :
    ∃ t', smithFormRelation t t' ∧ ∀ i j, t' i j = t i j + t i a * r j := by
  let N : Matrix ι ι R := of fun i j => if i = a then r j else 0
  have hN : N * N = 0 := by
    ext i j
    simp [N, mul_apply, hr]
  have h1 : (1 + N) * (1 - N) = 1 := by
    rw [show (1 + N) * (1 - N) = 1 - N * N by noncomm_ring, hN, sub_zero]
  have h2 : (1 - N) * (1 + N) = 1 := by
    rw [show (1 - N) * (1 + N) = 1 - N * N by noncomm_ring, hN, sub_zero]
  refine ⟨t * (1 + N), ⟨1, ⟨1 + N, 1 - N, h1, h2⟩, by simp⟩, fun i j => ?_⟩
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
  simp [N, mul_apply]

theorem exists_smithFormRelation_scale_rows (t : Matrix ι ι R) (g : ι → Rˣ) :
    ∃ t', smithFormRelation t t' ∧ ∀ i j, t' i j = (g i : R) * t i j := by
  have h1 : diagonal (fun i => (g i : R)) * diagonal (fun i => (((g i)⁻¹ : Rˣ) : R)) = 1 := by
    simp [diagonal_mul_diagonal]
  have h2 : diagonal (fun i => (((g i)⁻¹ : Rˣ) : R)) * diagonal (fun i => (g i : R)) = 1 := by
    simp [diagonal_mul_diagonal]
  refine ⟨diagonal (fun i => (g i : R)) * t, ⟨⟨_, _, h1, h2⟩, 1, by simp⟩, fun i j => ?_⟩
  simp [diagonal_mul]

end Ops

theorem exists_smithFormRelation_diagonal_pow {R : Type} [CommRing R] (π : R) (d : ℕ)
    (hdec : ∀ x : R, ∃ k, k ≤ d ∧ ∃ u : Rˣ, x = u * π ^ k)
    {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ (s : Finset ι) (t : Matrix ι ι R), (∀ i j, i ≠ j → (i ∉ s ∨ j ∉ s) → t i j = 0) →
      (∀ i, i ∉ s → ∃ k, k ≤ d ∧ t i i = π ^ k) →
      ∃ k : ι → ℕ, (∀ i, k i ≤ d) ∧ smithFormRelation t (diagonal fun i => π ^ k i) := by
  choose v hv u hu using hdec
  have hdvd : ∀ x y, v x ≤ v y → x ∣ y := by
    intro x y h
    refine ⟨((u x)⁻¹ : Rˣ) * u y * π ^ (v y - v x), ?_⟩
    have hux := (u x).mul_inv
    calc y = u y * π ^ v y := hu y
      _ = (u x * π ^ v x) * (((u x)⁻¹ : Rˣ) * u y * π ^ (v y - v x)) := by
          rw [show π ^ v y = π ^ (v y - v x) * π ^ v x by rw [← pow_add, Nat.sub_add_cancel h]]
          linear_combination (-((u y : R) * π ^ (v y - v x) * π ^ v x)) * hux
      _ = x * _ := by rw [← hu x]
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro t h1 h2
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst hs
    choose k hk hk' using fun i => h2 i (Finset.notMem_empty i)
    refine ⟨k, hk, ?_⟩
    have ht : t = diagonal fun i => π ^ k i := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hk']
      · simp [diagonal_apply_ne _ hij, h1 i j hij (Or.inl (Finset.notMem_empty i))]
    rw [ht]; exact smithFormRelation_refl _
  · obtain ⟨⟨a, b⟩, hab, hmin⟩ :=
      Finset.exists_min_image (s ×ˢ s) (fun x => v (t x.1 x.2)) (hs.product hs)
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
    have hσs : ∀ j ∈ s, Equiv.swap a b j ∈ s := by
      intro j hj; rw [Equiv.swap_apply_def]; split_ifs <;> assumption
    have hσo : ∀ j, j ∉ s → Equiv.swap a b j = j := fun j hj =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hj (h ▸ ha)) (fun h => hj (h ▸ hb))
    obtain ⟨T1, r1, e1⟩ := exists_smithFormRelation_perm_columns t (Equiv.swap a b)
    have e1a : T1 a a = t a b := by rw [e1, Equiv.swap_apply_left]
    have hd1 : ∀ i ∈ s, ∀ j ∈ s, t a b ∣ T1 i j := by
      intro i hi j hj
      rw [e1]
      exact hdvd _ _ (hmin (i, Equiv.swap a b j) (Finset.mem_product.2 ⟨hi, hσs j hj⟩))
    have hE : ∀ i, ∃ e, i ∈ s → T1 i a = t a b * e := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨e, he⟩ := hd1 i hi a ha; exact ⟨e, fun _ => he⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose e he using hE
    have hF : ∀ j, ∃ f, j ∈ s → T1 a j = t a b * f := by
      intro j
      by_cases hj : j ∈ s
      · obtain ⟨f, hf⟩ := hd1 a ha j hj; exact ⟨f, fun _ => hf⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose f hf using hF
    obtain ⟨T2, r2, e2⟩ := exists_smithFormRelation_add_row T1 (fun i => if i ∈ s ∧ i ≠ a then -e i else 0) a (by simp)
    have e2a : ∀ i, T2 i a = if i = a then t a b else 0 := by
      intro i
      rw [e2]
      by_cases hia : i = a
      · rw [hia]; simp [e1a]
      · by_cases hi : i ∈ s
        · rw [if_pos ⟨hi, hia⟩, if_neg hia, he i hi, e1a]; ring
        · rw [if_neg (fun h => hi h.1), if_neg hia, zero_mul, add_zero, e1, Equiv.swap_apply_left]
          exact h1 i b (fun h => hi (h ▸ hb)) (Or.inl hi)
    obtain ⟨T3, r3, e3⟩ := exists_smithFormRelation_add_column T2 (fun j => if j ∈ s ∧ j ≠ a then -f j else 0) a (by simp)
    have e3a : ∀ j, T3 a j = if j = a then t a b else 0 := by
      intro j
      rw [e3, e2a a, if_pos rfl]
      by_cases hja : j = a
      · rw [hja, e2a a]; simp
      · rw [e2, if_neg hja, if_neg (fun h : a ∈ s ∧ a ≠ a => h.2 rfl), zero_mul, add_zero]
        by_cases hj : j ∈ s
        · rw [if_pos ⟨hj, hja⟩, hf j hj]; simp
        · rw [if_neg (fun h => hj h.1), e1, hσo j hj, h1 a j (Ne.symm hja) (Or.inr hj)]; simp
    have e3o : ∀ i j, i ≠ a → T3 i j = T2 i j := by
      intro i j hia; rw [e3, e2a i, if_neg hia, zero_mul, add_zero]
    obtain ⟨T4, r4, e4⟩ := exists_smithFormRelation_scale_rows T3 (fun i => if i = a then (u (t a b))⁻¹ else 1)
    have hmem : ∀ i, i ≠ a → (i ∈ s.erase a ↔ i ∈ s) := fun i hia => by simp [hia]
    refine (ih (s.erase a) (Finset.erase_ssubset ha) T4 ?_ ?_).imp fun k hk =>
      ⟨hk.1, smithFormRelation_trans r1 (smithFormRelation_trans r2 (smithFormRelation_trans r3 (smithFormRelation_trans r4 hk.2)))⟩
    · intro i j hij hout
      rw [e4]
      by_cases hia : i = a
      · rw [hia] at hij ⊢; rw [e3a, if_neg (Ne.symm hij), mul_zero]
      · rw [if_neg hia, Units.val_one, one_mul, e3o i j hia]
        by_cases hja : j = a
        · rw [hja, e2a, if_neg hia]
        · rw [e2, hmem i hia, hmem j hja] at *
          by_cases hi : i ∈ s
          · have hj : j ∉ s := by tauto
            rw [e1, e1, hσo j hj, h1 i j hij (Or.inr hj), h1 a j (Ne.symm hja) (Or.inr hj)]
            simp
          · rw [if_neg (fun h => hi h.1), zero_mul, add_zero, e1]
            apply h1 i _ _ (Or.inl hi)
            intro h
            have : Equiv.swap a b i = j := by rw [h, Equiv.swap_apply_self]
            rw [hσo i hi] at this
            exact hij this
    · intro i hi
      by_cases hia : i = a
      · refine ⟨v (t a b), hv _, ?_⟩
        rw [hia, e4, e3a, if_pos rfl, if_pos rfl]
        calc (((u (t a b))⁻¹ : Rˣ) : R) * t a b
            = (((u (t a b))⁻¹ : Rˣ) : R) * ((u (t a b) : R) * π ^ v (t a b)) := by rw [← hu]
          _ = π ^ v (t a b) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      · have his : i ∉ s := fun h => hi ((hmem i hia).2 h)
        obtain ⟨k, hk, hk'⟩ := h2 i his
        refine ⟨k, hk, ?_⟩
        rw [e4, if_neg hia, Units.val_one, one_mul, e3o i i hia, e2, e1, e1,
          if_neg (fun h => his h.1), zero_mul, add_zero, hσo i his, hk']

theorem zmod_prime_pow_eq_unit_mul_pow (q d : ℕ) (hq : q.Prime) (x : ZMod (q ^ d)) :
    ∃ k, k ≤ d ∧ ∃ u : (ZMod (q ^ d))ˣ, x = u * (q : ZMod (q ^ d)) ^ k := by
  haveI : NeZero (q ^ d) := ⟨pow_ne_zero _ hq.ne_zero⟩
  by_cases hx : x = 0
  · refine ⟨d, le_rfl, 1, ?_⟩
    rw [hx, Units.val_one, one_mul, ← Nat.cast_pow, ZMod.natCast_self]
  · have hn : x.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
    obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.ne_one
    have hlt := ZMod.val_lt x
    have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hkm; exact hn hkm
    have hk : k ≤ d := by
      by_contra h
      have h1 : q ^ d ≤ q ^ k := Nat.pow_le_pow_right hq.pos (by omega)
      have h2 : q ^ k ≤ x.val := by rw [hkm]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
      omega
    have hcop : Nat.Coprime m (q ^ d) :=
      (Nat.Coprime.pow_left d ((Nat.Prime.coprime_iff_not_dvd hq).2 hm)).symm
    refine ⟨k, hk, ZMod.unitOfCoprime m hcop, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ← ZMod.natCast_zmod_val x, hkm]
    push_cast; ring

theorem card_range_pow_mul_zmod_prime_pow (q d k : ℕ) (hq : q.Prime) (hk : k ≤ d) :
    Nat.card (Set.range fun y : ZMod (q ^ d) => (q : ZMod (q ^ d)) ^ k * y) = q ^ (d - k) := by
  haveI : NeZero (q ^ d) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hset : (Set.range fun y : ZMod (q ^ d) => (q : ZMod (q ^ d)) ^ k * y) =
      (AddSubgroup.zmultiples (((q ^ k : ℕ)) : ZMod (q ^ d)) : Set (ZMod (q ^ d))) := by
    ext z
    simp only [Set.mem_range, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul,
      Nat.cast_pow]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(y.val : ℤ), by rw [Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]⟩
    · rintro ⟨m, rfl⟩
      exact ⟨(m : ZMod (q ^ d)), mul_comm _ _⟩
  rw [hset, SetLike.coe_sort_coe, Nat.card_zmultiples, ZMod.addOrderOf_coe _ (pow_ne_zero _ hq.ne_zero),
    Nat.gcd_eq_right (Nat.pow_dvd_pow q hk), Nat.pow_div hk hq.pos]

theorem card_range_unit_mul_diagonal_mul_unit {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (U V : (Matrix ι ι R)ˣ) (w : ι → R) :
    Nat.card ((U.1 * diagonal w * V.1).mulVecLin.toAddMonoidHom.range) =
      ∏ i, Nat.card (Set.range fun y : R => w i * y) := by
  have hset : (((U.1 * diagonal w * V.1).mulVecLin.toAddMonoidHom.range : AddSubgroup (ι → R)) :
      Set (ι → R)) = (fun x => U.1 *ᵥ x) '' Set.pi Set.univ (fun i => Set.range fun y : R => w i * y) := by
    ext z
    simp only [AddMonoidHom.coe_range, Set.mem_range, LinearMap.toAddMonoidHom_coe,
      Matrix.mulVecLin_apply, Set.mem_image, Set.mem_univ_pi]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨diagonal w *ᵥ (V.1 *ᵥ x), fun i => ⟨(V.1 *ᵥ x) i, by rw [mulVec_diagonal]⟩, ?_⟩
      rw [mulVec_mulVec, mulVec_mulVec]
    · rintro ⟨y, hy, rfl⟩
      choose g hg using hy
      refine ⟨((V⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) *ᵥ g, ?_⟩
      have hyg : y = diagonal w *ᵥ g := by ext i; rw [mulVec_diagonal, hg]
      rw [hyg, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
        ← mulVec_mulVec]
  have hinj : Function.Injective fun x : ι → R => U.1 *ᵥ x := by
    intro x y h
    have := congrArg (fun z => ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) *ᵥ z) h
    simpa [mulVec_mulVec] using this
  calc Nat.card ((U.1 * diagonal w * V.1).mulVecLin.toAddMonoidHom.range)
      = Nat.card (((U.1 * diagonal w * V.1).mulVecLin.toAddMonoidHom.range : Set (ι → R))) := rfl
    _ = Nat.card ((fun x => U.1 *ᵥ x) '' Set.pi Set.univ (fun i => Set.range fun y : R => w i * y)) := by
        rw [hset]
    _ = Nat.card (Set.pi Set.univ (fun i => Set.range fun y : R => w i * y)) :=
        Nat.card_image_of_injective hinj _
    _ = Nat.card (∀ i, (Set.range fun y : R => w i * y)) := Nat.card_congr (Equiv.Set.univPi _)
    _ = ∏ i, Nat.card (Set.range fun y : R => w i * y) := Nat.card_pi

theorem exists_smithNormalForm_zmod_prime_pow (q d : ℕ) (hq : q.Prime) (ι : Type) [Fintype ι] [DecidableEq ι] (t : Matrix ι ι (ZMod (q ^ d))) :
    ∃ (U V : (Matrix ι ι (ZMod (q ^ d)))ˣ) (k : ι → ℕ), (∀ i, k i ≤ d) ∧
      t = U.1 * diagonal (fun i => (q : ZMod (q ^ d)) ^ k i) * V.1 ∧
      Nat.card (t.mulVecLin.toAddMonoidHom.range) = q ^ ∑ i, (d - k i) := by
  obtain ⟨k, hk, U, V, hUV⟩ := exists_smithFormRelation_diagonal_pow (q : ZMod (q ^ d)) d (zmod_prime_pow_eq_unit_mul_pow q d hq)
    (Finset.univ : Finset ι) t (fun i j _ h => by simp at h) (fun i h => absurd (Finset.mem_univ i) h)
  have ht : t = ((U⁻¹ : (Matrix ι ι (ZMod (q ^ d)))ˣ) : Matrix ι ι (ZMod (q ^ d))) *
      diagonal (fun i => (q : ZMod (q ^ d)) ^ k i) * ((V⁻¹ : (Matrix ι ι (ZMod (q ^ d)))ˣ) : Matrix ι ι (ZMod (q ^ d))) := by
    rw [← hUV]; simp [Matrix.mul_assoc]
  refine ⟨U⁻¹, V⁻¹, k, hk, ht, ?_⟩
  rw [ht, card_range_unit_mul_diagonal_mul_unit, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => card_range_pow_mul_zmod_prime_pow q d (k i) hq (hk i)
end MumfordTateTateForms.T
