import Gln.ArtinConjecture.AllFieldsProofs.Statements.LocalEulerCharacteristic.IntegralRepresentation
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Classical

namespace ArtinGaloisProofs.IntegralLimitGrowth
open ArtinGalois.TateEulerIntegralRep
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem card_kill (k E : ℕ) : Nat.card {t : ZMod (p ^ k) // (p : ZMod (p ^ k)) ^ E * t = 0} ≤ p ^ E := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne'⟩
  by_cases hEk : k ≤ E
  · calc Nat.card {t : ZMod (p ^ k) // (p : ZMod (p ^ k)) ^ E * t = 0} ≤ Nat.card (ZMod (p ^ k)) :=
          Finite.card_subtype_le _
      _ = p ^ k := Nat.card_zmod _
      _ ≤ p ^ E := Nat.pow_le_pow_right hp hEk
  · rw [not_le] at hEk
    have hsplit : p ^ k = p ^ E * p ^ (k - E) := by rw [← pow_add]; congr 1; omega
    have hd : ∀ t : {t : ZMod (p ^ k) // (p : ZMod (p ^ k)) ^ E * t = 0}, p ^ (k - E) ∣ t.1.val := by
      rintro ⟨t, ht⟩
      have h1 : ((p ^ E * t.val : ℕ) : ZMod (p ^ k)) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val]; exact ht
      rw [ZMod.natCast_eq_zero_iff] at h1
      have h2 : p ^ E * p ^ (k - E) ∣ p ^ E * t.val := by rw [← hsplit]; exact h1
      exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h2
    have hlt : ∀ t : {t : ZMod (p ^ k) // (p : ZMod (p ^ k)) ^ E * t = 0}, t.1.val / p ^ (k - E) < p ^ E := by
      intro t
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← hsplit]
      exact ZMod.val_lt _
    calc Nat.card {t : ZMod (p ^ k) // (p : ZMod (p ^ k)) ^ E * t = 0} ≤ Nat.card (Fin (p ^ E)) := by
          refine Nat.card_le_card_of_injective (fun t => ⟨t.1.val / p ^ (k - E), hlt t⟩) ?_
          intro t s h
          simp only [Fin.mk.injEq] at h
          apply Subtype.ext; apply ZMod.val_injective
          rw [← Nat.div_mul_cancel (hd t), ← Nat.div_mul_cancel (hd s), h]
      _ = p ^ E := by simp

variable {n m : ℕ} (f : Fin n ↪ Fin m)

def zeroOnRange {Z : Type} [Zero Z] (y : Fin m → Z) : Fin m → Z := fun l => if l ∈ Set.range f then 0 else y l

theorem zeroOnRange_apply {Z : Type} [Zero Z] (y : Fin m → Z) (i : Fin n) : zeroOnRange f y (f i) = 0 := by
  simp [zeroOnRange]

theorem eq_of_zeroOnRange_eq {Z : Type} [Zero Z] {y z : Fin m → Z} (h1 : zeroOnRange f y = zeroOnRange f z) (h2 : ∀ i, y (f i) = z (f i)) :
    y = z := by
  funext l
  by_cases hl : l ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hl; exact h2 i
  · have := congrFun h1 l; simpa [zeroOnRange, hl] using this

theorem n_le_m (g : Fin n ↪ Fin m) : n ≤ m := by simpa using Fintype.card_le_of_embedding g

theorem card_K_le (k : ℕ) : Nat.card {y : Fin m → ZMod (p ^ k) // ∀ i, y (f i) = 0} ≤ (p ^ k) ^ (m - n) := by
  calc Nat.card {y : Fin m → ZMod (p ^ k) // ∀ i, y (f i) = 0}
        ≤ Nat.card ({l // l ∉ Set.range f} → ZMod (p ^ k)) := by
          refine Nat.card_le_card_of_injective (fun y l => y.1 l.1) ?_
          intro y z h
          apply Subtype.ext
          refine eq_of_zeroOnRange_eq f ?_ (fun i => by rw [y.2 i, z.2 i])
          funext l
          by_cases hl : l ∈ Set.range f
          · simp only [zeroOnRange, if_pos hl]
          · simp only [zeroOnRange, if_neg hl]; exact congrFun h ⟨l, hl⟩
    _ = (p ^ k) ^ (m - n) := by
          rw [Nat.card_fun, Nat.card_zmod]
          congr 1
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin]
          congr 1
          rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.ofInjective f f.injective).symm, Nat.card_fin]

theorem card_K_ge (k : ℕ) : (p ^ k) ^ (m - n) ≤ Nat.card {y : Fin m → ZMod (p ^ k) // ∀ i, y (f i) = 0} := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hinj : (p ^ k) ^ m ≤ Nat.card {y : Fin m → ZMod (p ^ k) // ∀ i, y (f i) = 0} * (p ^ k) ^ n := by
    calc (p ^ k) ^ m = Nat.card (Fin m → ZMod (p ^ k)) := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
      _ ≤ Nat.card ({y : Fin m → ZMod (p ^ k) // ∀ i, y (f i) = 0} × (Fin n → ZMod (p ^ k))) := by
          refine Nat.card_le_card_of_injective (fun y => (⟨zeroOnRange f y, zeroOnRange_apply f y⟩, fun i => y (f i))) ?_
          intro y z h
          simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
          exact eq_of_zeroOnRange_eq f h.1 (fun i => congrFun h.2 i)
      _ = _ := by rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hnm := n_le_m f
  have hsplit : (p ^ k) ^ m = (p ^ k) ^ (m - n) * (p ^ k) ^ n := by rw [← pow_add]; congr 1; omega
  rw [hsplit] at hinj
  exact Nat.le_of_mul_le_mul_right hinj (by positivity)

theorem card_V_le (k E : ℕ) :
    Nat.card {y : Fin m → ZMod (p ^ k) // ∀ i, (p : ZMod (p ^ k)) ^ E * y (f i) = 0} ≤
      (p ^ k) ^ (m - n) * (p ^ E) ^ n := by
  calc Nat.card {y : Fin m → ZMod (p ^ k) // ∀ i, (p : ZMod (p ^ k)) ^ E * y (f i) = 0}
        ≤ Nat.card ({y : Fin m → ZMod (p ^ k) // ∀ i, y (f i) = 0} ×
            (Fin n → {t : ZMod (p ^ k) // (p : ZMod (p ^ k)) ^ E * t = 0})) := by
          refine Nat.card_le_card_of_injective (fun y => (⟨zeroOnRange f y.1, zeroOnRange_apply f y.1⟩, fun i => ⟨y.1 (f i), y.2 i⟩)) ?_
          intro y z h
          simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
          exact Subtype.ext (eq_of_zeroOnRange_eq f h.1 (fun i => congrArg Subtype.val (congrFun h.2 i)))
    _ ≤ (p ^ k) ^ (m - n) * (p ^ E) ^ n := by
          rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
          exact Nat.mul_le_mul (card_K_le f k) (Nat.pow_le_pow_left (card_kill k E) n)

theorem grows_of_sandwich (E : ℕ) (P : (k : ℕ) → (Fin m → ZMod (p ^ k)) → Prop)
    (h1 : ∀ k y, (∀ i, y (f i) = 0) → P k y)
    (h2 : ∀ k y, P k y → ∀ i, (p : ZMod (p ^ k)) ^ E * y (f i) = 0) :
    Grows p (fun k => Nat.card {y // P k y}) (m - n) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨(p ^ E) ^ n, fun k => ⟨?_, ?_⟩⟩
  · calc Nat.card {y // P k y} ≤ Nat.card {y : Fin m → ZMod (p ^ k) // ∀ i, (p : ZMod (p ^ k)) ^ E * y (f i) = 0} :=
          Nat.card_le_card_of_injective (fun y => ⟨y.1, h2 k y.1 y.2⟩) (by
            intro y z h; simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)
      _ ≤ (p ^ k) ^ (m - n) * (p ^ E) ^ n := card_V_le f k E
      _ = (p ^ E) ^ n * p ^ (k * (m - n)) := by rw [pow_mul, mul_comm]
  · calc p ^ (k * (m - n)) = (p ^ k) ^ (m - n) := pow_mul _ _ _
      _ ≤ Nat.card {y : Fin m → ZMod (p ^ k) // ∀ i, y (f i) = 0} := card_K_ge f k
      _ ≤ Nat.card {y // P k y} :=
          Nat.card_le_card_of_injective (fun y => ⟨y.1, h1 k y.1 y.2⟩) (by
            intro y z h; simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)
      _ ≤ (p ^ E) ^ n * Nat.card {y // P k y} := Nat.le_mul_of_pos_left _ (by positivity)

end
end ArtinGaloisProofs.IntegralLimitGrowth
