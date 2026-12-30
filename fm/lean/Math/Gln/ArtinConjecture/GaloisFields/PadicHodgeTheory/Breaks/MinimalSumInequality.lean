import Mathlib

set_option autoImplicit false
namespace ArtinGaloisProofs.b1_b11

theorem sum_nat (T : Finset ℕ) {i : ℕ} (hT : T.card = i) :
    i * (i - 1) ≤ 2 * ∑ x ∈ T, x ∧ (i * (i - 1) = 2 * ∑ x ∈ T, x → T = Finset.range i) := by
  set f := T.orderEmbOfFin hT
  have hs : ∑ x ∈ T, x = ∑ k : Fin i, f k := by
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ T hT]
    rw [Finset.sum_map]; rfl
  have hr : (∑ k : Fin i, (k : ℕ)) * 2 = i * (i - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k) i, Finset.sum_range_id_mul_two]
  have hle : ∀ k : Fin i, (k : ℕ) ≤ f k := fun k => by
    have h1 : ((Finset.Iio k).image f) ⊆ Finset.range (f k) := fun x hx => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (f.strictMono (Finset.mem_Iio.1 hl))
    have h2 := Finset.card_le_card h1
    rwa [Finset.card_image_of_injective _ f.injective, Fin.card_Iio, Finset.card_range] at h2
  have hsum : ∑ k : Fin i, (k : ℕ) ≤ ∑ k : Fin i, f k := Finset.sum_le_sum fun k _ => hle k
  refine ⟨by rw [hs]; omega, fun he => ?_⟩
  have heq : ∑ k : Fin i, (k : ℕ) = ∑ k : Fin i, f k := by rw [hs] at he; omega
  have hall := (Finset.sum_eq_sum_iff_of_le fun k _ => hle k).1 heq
  rw [← Finset.map_orderEmbOfFin_univ T hT]
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding, Finset.mem_range]
  constructor
  · rintro ⟨k, rfl⟩; rw [← hall k (Finset.mem_univ _)]; exact k.2
  · intro hx; exact ⟨⟨x, hx⟩, (hall ⟨x, hx⟩ (Finset.mem_univ _)).symm⟩

theorem comb {n : ℕ} (κ : ℕ) (hκ : 0 < κ) (v : Fin n → ℤ)
    (hv : Finset.univ.val.map v =
      (Finset.Icc (-(((n : ℤ) - 1) / 2)) (((n : ℤ) - 1) / 2)).val.map (· * (κ : ℤ)))
    {i : ℕ} (hi : 0 < i) (hin : i < n) (I : Finset (Fin n)) (hI : I.card = i) :
    0 ≤ ((κ * i * (n - i) / 2 : ℕ) : ℤ) + ∑ a ∈ I, v a ∧
    (((κ * i * (n - i) / 2 : ℕ) : ℤ) + ∑ a ∈ I, v a = 0 ↔ ∀ a ∈ I, ∀ b ∉ I, v a < v b) := by
  set B := ((n : ℤ) - 1) / 2 with hB
  have hcard := congrArg Multiset.card hv
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, Int.card_Icc] at hcard
  have hB0 : 0 ≤ B := by omega
  have ht0 := Int.toNat_of_nonneg (show 0 ≤ B + 1 - -B by omega)
  have hn : (n : ℤ) = 2 * B + 1 := by omega
  have hmem : ∀ a, v a ∈ (Finset.Icc (-B) B).val.map (· * (κ : ℤ)) := fun a =>
    hv ▸ Multiset.mem_map_of_mem _ (by simp)
  choose j hj hjv using fun a => Multiset.mem_map.1 (hmem a)
  have hjB : ∀ a, -B ≤ j a ∧ j a ≤ B := fun a => Finset.mem_Icc.1 (by simpa using hj a)
  have hκ' : (0 : ℤ) < κ := by exact_mod_cast hκ
  have vinj : Function.Injective v := by
    have nd : (Finset.univ.val.map v).Nodup := by
      rw [hv]; exact (Finset.Icc (-B) B).nodup.map (mul_left_injective₀ hκ'.ne')
    intro a b hab
    exact Multiset.inj_on_of_nodup_map nd a (by simp) b (by simp) hab
  let t : Fin n → ℕ := fun a => (j a + B).toNat
  have ht : ∀ a, (t a : ℤ) = j a + B := fun a => Int.toNat_of_nonneg (by linarith [hjB a])
  have hva : ∀ a, v a = (t a - B) * κ := fun a => by rw [← hjv a, ht]; ring
  have hlt : ∀ a b, v a < v b ↔ t a < t b := fun a b => by
    rw [hva, hva]
    constructor
    · intro h; have := lt_of_mul_lt_mul_right h hκ'.le; omega
    · intro h; have : (t a : ℤ) < t b := by exact_mod_cast h
      nlinarith
  have tinj : Function.Injective t := fun a b h => vinj (by rw [hva, hva, h])
  have tlt : ∀ a, t a < n := fun a => by have := ht a; have := hjB a; omega
  have timg : Finset.univ.image t = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact Finset.mem_range.2 (tlt a)
    · rw [Finset.card_image_of_injective _ tinj, Finset.card_range, Finset.card_univ, Fintype.card_fin]
  set T := I.image t with hTdef
  have hTc : T.card = i := by rw [Finset.card_image_of_injective _ tinj, hI]
  have hTs : ∑ a ∈ I, (t a : ℤ) = ((∑ x ∈ T, x : ℕ) : ℤ) := by
    rw [Finset.sum_image fun x _ y _ h => tinj h]; push_cast; rfl
  have hsum : ∑ a ∈ I, v a = κ * (((∑ x ∈ T, x : ℕ) : ℤ) - i * B) := by
    rw [← hTs, Finset.sum_congr rfl fun a _ => hva a, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, hI]
    simp; ring
  have hev : 2 ∣ κ * i * (n - i) := by
    rcases Nat.even_or_odd i with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left ⟨c, by omega⟩ _) _
    · exact Dvd.dvd.mul_left ⟨B.toNat - c, by omega⟩ _
  have hm : (((κ * i * (n - i) / 2 : ℕ) : ℤ)) * 2 = κ * i * ((n : ℤ) - i) := by
    have h3 : ((κ * i * (n - i) / 2 * 2 : ℕ) : ℤ) = (κ : ℤ) * i * ((n : ℤ) - i) := by
      rw [Nat.div_mul_cancel hev]; push_cast [Nat.cast_sub hin.le]; ring
    rw [← h3]; push_cast; ring
  obtain ⟨hsn1, hsn2⟩ := sum_nat T hTc
  have hi1 : ((i * (i - 1) : ℕ) : ℤ) = (i : ℤ) * ((i : ℤ) - 1) := by
    push_cast [Nat.cast_sub (show 1 ≤ i by omega)]; ring
  have key : (((κ * i * (n - i) / 2 : ℕ) : ℤ) + ∑ a ∈ I, v a) * 2 =
      κ * (2 * ((∑ x ∈ T, x : ℕ) : ℤ) - ((i * (i - 1) : ℕ) : ℤ)) := by
    rw [add_mul, hm, hsum, hi1, hn]; ring
  have hle' : ((i * (i - 1) : ℕ) : ℤ) ≤ 2 * ((∑ x ∈ T, x : ℕ) : ℤ) := by exact_mod_cast hsn1
  refine ⟨by nlinarith, ⟨fun h0 => ?_, fun hlow => ?_⟩⟩
  · have e : i * (i - 1) = 2 * ∑ x ∈ T, x := by
      have : κ * (2 * ((∑ x ∈ T, x : ℕ) : ℤ) - ((i * (i - 1) : ℕ) : ℤ)) = 0 := by rw [← key, h0, zero_mul]
      have := (mul_eq_zero.1 this).resolve_left hκ'.ne'
      exact_mod_cast (by linarith : ((i * (i - 1) : ℕ) : ℤ) = 2 * ((∑ x ∈ T, x : ℕ) : ℤ))
    have hTr := hsn2 e
    intro a ha b hb
    rw [hlt]
    have h1 : t a < i := Finset.mem_range.1 (hTr ▸ Finset.mem_image_of_mem t ha)
    have h2 : ¬ t b < i := fun h => by
      have : t b ∈ T := hTr ▸ Finset.mem_range.2 h
      obtain ⟨a', ha', e'⟩ := Finset.mem_image.1 this
      exact hb (tinj e' ▸ ha')
    omega
  · set J := Finset.univ.filter fun a => t a < i
    have hJi : J.image t = Finset.range i := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, J]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx
        have : x ∈ Finset.univ.image t := by rw [timg]; exact Finset.mem_range.2 (by omega)
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 this
        exact ⟨a, hx, rfl⟩
    have hJc : J.card = i := by
      rw [← Finset.card_image_of_injective J tinj, hJi, Finset.card_range]
    have hIJ : I = J := by
      by_contra hne
      have h1 : ¬ I ⊆ J := fun hs => hne (Finset.eq_of_subset_of_card_le hs (by rw [hI, hJc]))
      have h2 : ¬ J ⊆ I := fun hs => hne (Finset.eq_of_subset_of_card_le hs (by rw [hI, hJc])).symm
      obtain ⟨a, haI, haJ⟩ := Finset.not_subset.1 h1
      obtain ⟨b, hbJ, hbI⟩ := Finset.not_subset.1 h2
      have := (hlt a b).1 (hlow a haI b hbI)
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at haJ hbJ
      omega
    have hT : T = Finset.range i := by rw [hTdef, hIJ, hJi]
    have e : 2 * ∑ x ∈ T, x = i * (i - 1) := by
      rw [hT, mul_comm, Finset.sum_range_id_mul_two]
    have : κ * (2 * ((∑ x ∈ T, x : ℕ) : ℤ) - ((i * (i - 1) : ℕ) : ℤ)) = 0 := by
      rw [show (2 * ((∑ x ∈ T, x : ℕ) : ℤ)) = ((i * (i - 1) : ℕ) : ℤ) by exact_mod_cast e, sub_self, mul_zero]
    rw [← key] at this
    linarith

end ArtinGaloisProofs.b1_b11
