import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.TorsionPoints.CountFromPrimes

namespace AbsoluteGrothendieck.PicTorsionPairing
variable {A : Type} [AddCommGroup A]

theorem cg_comap (f : A →+ A) (W : AddSubgroup A) :
    Nat.card (W.comap f) = Nat.card (W ⊓ f.range : AddSubgroup A) * Nat.card f.ker := by
  let g : W.comap f →+ (W ⊓ f.range : AddSubgroup A) :=
    (f.comp (W.comap f).subtype).codRestrict _ fun x => ⟨x.2, x.1, rfl⟩
  have hg : Function.Surjective g := by
    rintro ⟨_, h, y, rfl⟩
    exact ⟨⟨y, h⟩, rfl⟩
  have e : g.ker ≃ f.ker :=
    { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
      invFun := fun x => ⟨⟨x.1, by
        have h : f x.1 = 0 := x.2
        rw [AddSubgroup.mem_comap, h]; exact zero_mem _⟩, Subtype.ext x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv, Nat.card_congr e]

theorem cg_succ (ψ : AddMonoid.End A) (n : ℕ) (x : A) : (ψ ^ (n + 1)) x = (ψ ^ n) (ψ x) := by
  rw [pow_succ]; rfl

theorem cg_fix {ψ : AddMonoid.End A} {w : A} (h : ψ w = w) (n : ℕ) : (ψ ^ n) w = w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cg_succ, h, ih]

theorem cg_step {l : ℕ} {ψ : AddMonoid.End A} (hψ : ∀ w : A, l ^ 2 • w = 0 → ψ w = w) {a : ℕ} {x : A}
    (hx : l ^ a • x = 0) (h : (ψ ^ l) x = x) : ψ (l • x) = l • x := by
  have h1 : ∑ i ∈ Finset.range l, (ψ ^ i) (ψ x - x) = 0 := by
    simp only [map_sub, ← cg_succ]
    rw [Finset.sum_range_sub (fun i => (ψ ^ i) x), h]
    exact sub_self x
  have h2 : ∀ b : ℕ, l ^ (b + 1) • (ψ x - x) = 0 → l • (ψ x - x) = 0 := fun b => by
    induction b with
    | zero => simp
    | succ b ih =>
      intro hb
      refine ih ?_
      have h3 : ψ (l ^ b • (ψ x - x)) = l ^ b • (ψ x - x) := hψ _ (by
        rw [← mul_smul, ← pow_add, add_comm]; exact hb)
      have h4 := congrArg (l ^ b • ·) h1
      simp only [Finset.smul_sum, ← map_nsmul, cg_fix h3, smul_zero, Finset.sum_const, Finset.card_range] at h4
      rw [pow_succ', mul_smul]
      exact h4
  have h5 := h2 a (by rw [pow_succ', mul_smul, smul_sub, ← map_nsmul, hx, map_zero, sub_self, smul_zero])
  rw [smul_sub, sub_eq_zero] at h5
  rw [map_nsmul, h5]

theorem cg_iter {l : ℕ} {ψ : AddMonoid.End A} (hψ : ∀ w : A, l ^ 2 • w = 0 → ψ w = w) {a : ℕ} (i : ℕ) :
    ∀ x : A, l ^ a • x = 0 → (ψ ^ l ^ i) x = x → ψ (l ^ i • x) = l ^ i • x := by
  induction i with
  | zero => intro x _ h; simpa using h
  | succ i ih =>
    intro x hx h
    rw [pow_succ, pow_mul] at h
    have h1 := cg_step (fun w hw => cg_fix (hψ w hw) (l ^ i)) hx h
    rw [pow_succ, mul_smul]
    exact ih _ (by rw [smul_comm, hx, smul_zero]) h1

theorem cg_per {φ : AddMonoid.End A} (hφ : Function.Injective φ) (m : ℕ) [Finite (chT A m)] :
    ∃ j : ℕ, 1 ≤ j ∧ ∀ w : A, m • w = 0 → (φ ^ j) w = w := by
  let g : chT A m → chT A m := fun w => ⟨φ w, mem_nsmul_torsion_iff.2 (by rw [← map_nsmul, mem_nsmul_torsion_iff.1 w.2, map_zero])⟩
  have hg : Function.Injective g := fun a b h => Subtype.ext (hφ (congrArg Subtype.val h))
  let e : Equiv.Perm (chT A m) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)
  have he : ∀ (n : ℕ) (w : chT A m), ((e ^ n) w : A) = (φ ^ n) w := fun n => by
    induction n with
    | zero => intro w; rfl
    | succ n ih => intro w; rw [cg_succ, pow_succ, Equiv.Perm.mul_apply, ih]; rfl
  refine ⟨orderOf e, orderOf_pos e, fun w hw => ?_⟩
  have := he (orderOf e) ⟨w, mem_nsmul_torsion_iff.2 hw⟩
  rw [pow_orderOf_eq_one] at this
  exact this.symm

theorem cg_grow (M K : ℕ) (h : ∀ t : ℕ, (M + 1) ^ t ≤ K * M ^ t) : False := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using h 1
  have h0 : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (K : ℝ) (show (1 : ℝ) < (M + 1) / M by
    rw [one_lt_div h0]; linarith)
  rw [div_pow, lt_div_iff₀ (pow_pos h0 t)] at ht
  have h1 : ((M : ℝ) + 1) ^ t ≤ K * (M : ℝ) ^ t := by exact_mod_cast h t
  linarith

end AbsoluteGrothendieck.PicTorsionPairing
