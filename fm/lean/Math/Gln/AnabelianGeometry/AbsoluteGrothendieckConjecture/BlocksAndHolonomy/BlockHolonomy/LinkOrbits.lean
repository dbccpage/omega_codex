import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialModuleDefs

namespace AbsoluteGrothendieck.HolonomyTower.Holo

theorem ho_step {G L : Type} [Group G] [MulAction G L] (G0 : Subgroup G) [G0.Normal] (g : G) (l r : L)
    {i j : ℕ} (hij : i < j) {a a' : G} (ha : a ∈ G0) (ha' : a' ∈ G0) (h1 : g ^ i • l = a • r)
    (h2 : g ^ j • l = a' • r) : ∃ b ∈ G0, g ^ (j - i) • l = b • l := by
  refine ⟨(g ^ i)⁻¹ * (a' * a⁻¹) * g ^ i, ?_, ?_⟩
  · have := (inferInstance : G0.Normal).conj_mem (a' * a⁻¹) (G0.mul_mem ha' (G0.inv_mem ha)) (g ^ i)⁻¹
    rwa [inv_inv] at this
  · have hj : g ^ j = g ^ i * g ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij.le]
    symm
    rw [mul_smul, mul_smul, mul_smul, h1, inv_smul_smul, ← h2, hj, mul_smul, inv_smul_smul]

theorem ho_iter {G L : Type} [Group G] [MulAction G L] (G0 : Subgroup G) [G0.Normal] (g : G) (l : L)
    (d : ℕ) (hd : ∃ b ∈ G0, g ^ d • l = b • l) : ∀ k : ℕ, ∃ b ∈ G0, g ^ (d * k) • l = b • l := by
  obtain ⟨b, hb, hbl⟩ := hd
  intro k
  induction k with
  | zero => exact ⟨1, G0.one_mem, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc, hcl⟩ := ih
    refine ⟨(g ^ (d * k) * b * (g ^ (d * k))⁻¹) * c,
      G0.mul_mem ((inferInstance : G0.Normal).conj_mem b hb _) hc, ?_⟩
    rw [Nat.mul_succ, pow_add, mul_smul, hbl, mul_smul, ← hcl, ← mul_smul, ← mul_smul,
      inv_mul_cancel_right, mul_smul]

theorem ho_link {G X Ω : Type} [Group G] [MulAction G X] [MulAction G Ω] (m : ℕ) (G0 : Subgroup G)
    [G0.Normal] (ed : X → Ω → Prop) (hinv : ∀ (g : G) x y, ed (g • x) (g • y) ↔ ed x y)
    (hY : ∀ x, ∃ Y : Finset Ω, Y.card ≤ m ∧ Y.Nonempty ∧ ∀ y, ed x y ↔ y ∈ Y)
    (hT : ∃ T : Finset X, T.card ≤ m ∧ ∀ x, ∃ t ∈ T, ∃ g ∈ G0, x = g • t) (g : G) :
    ∀ x y y', ed x y → ed x y' → ∃ g1 ∈ G0, g ^ (m ^ 3).factorial • x = g1 • x ∧
      g ^ (m ^ 3).factorial • y = g1 • y ∧ g ^ (m ^ 3).factorial • y' = g1 • y' := by
  classical
  choose Yf hYf using hY
  obtain ⟨T, hT1, hT2⟩ := hT
  set Rp : Finset (X × Ω × Ω) := T.biUnion (fun t => (Yf t ×ˢ Yf t).image (fun q => (t, q))) with hRp
  have hcard : Rp.card ≤ m ^ 3 := by
    calc Rp.card ≤ ∑ t ∈ T, ((Yf t ×ˢ Yf t).image (fun q => (t, q))).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ T, m * m := Finset.sum_le_sum (fun t _ => (Finset.card_image_le).trans
          (by rw [Finset.card_product]; exact Nat.mul_le_mul (hYf t).1 (hYf t).1))
      _ = T.card * (m * m) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m * (m * m) := Nat.mul_le_mul_right _ hT1
      _ = m ^ 3 := by ring
  have hrep : ∀ l : X × Ω × Ω, ed l.1 l.2.1 → ed l.1 l.2.2 → ∃ r ∈ Rp, ∃ a ∈ G0, l = a • r := by
    rintro ⟨x, y, y'⟩ h1 h2
    obtain ⟨t, ht, a, ha, hx⟩ := hT2 x
    have e1 : ed t (a⁻¹ • y) := by
      rw [← hinv a, smul_inv_smul, ← hx]; exact h1
    have e2 : ed t (a⁻¹ • y') := by
      rw [← hinv a, smul_inv_smul, ← hx]; exact h2
    refine ⟨(t, a⁻¹ • y, a⁻¹ • y'), ?_, a, ha, ?_⟩
    · exact Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨(a⁻¹ • y, a⁻¹ • y'),
        Finset.mem_product.2 ⟨((hYf t).2.2 _).1 e1, ((hYf t).2.2 _).1 e2⟩, rfl⟩⟩
    · rw [Prod.smul_mk, Prod.smul_mk, smul_inv_smul, smul_inv_smul, hx]
  intro x y y' h1 h2
  set l : X × Ω × Ω := (x, y, y') with hl
  have hall : ∀ i : ℕ, ∃ r ∈ Rp, ∃ a ∈ G0, g ^ i • l = a • r := by
    intro i
    apply hrep
    · simp only [hl, Prod.smul_mk]; exact (hinv _ x y).2 h1
    · simp only [hl, Prod.smul_mk]; exact (hinv _ x y').2 h2
  choose f hfR a ha hfa using hall
  obtain ⟨i, hi, j, hj, hij, hfij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (m ^ 3 + 1)) (t := Rp) (by rw [Finset.card_range]; omega)
    (f := f) (fun i _ => hfR i)
  rw [Finset.mem_range] at hi hj
  have hd : ∃ d : ℕ, 0 < d ∧ d ≤ m ^ 3 ∧ ∃ b ∈ G0, g ^ d • l = b • l := by
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, by omega, ?_⟩
      exact ho_step G0 g l (f i) h (ha i) (ha j) (hfa i) (by rw [hfij]; exact hfa j)
    · refine ⟨i - j, by omega, by omega, ?_⟩
      exact ho_step G0 g l (f j) h (ha j) (ha i) (hfa j) (by rw [← hfij]; exact hfa i)
  obtain ⟨d, hd0, hdm, hdb⟩ := hd
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hd0 hdm
  obtain ⟨b, hb, hbl⟩ := ho_iter G0 g l d hdb k
  rw [← hk] at hbl
  simp only [hl, Prod.smul_mk, Prod.mk.injEq] at hbl
  exact ⟨b, hb, hbl.1, hbl.2.1, hbl.2.2⟩

end AbsoluteGrothendieck.HolonomyTower.Holo
