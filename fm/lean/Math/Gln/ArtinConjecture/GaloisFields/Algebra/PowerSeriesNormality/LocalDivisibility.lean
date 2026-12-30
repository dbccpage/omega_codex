import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.HeightOneValuativeCriterion

variable {T B : Type} [CommRing T] [CommRing B] [Algebra T B]

theorem dvd_of_flat [Module.Flat T B] {δ t : T} (ht : ∀ a : T, δ ∣ t * a → δ ∣ a) {u v : B}
    (h : algebraMap T B δ * v = algebraMap T B t * u) : algebraMap T B δ ∣ u := by
  have hrel : ∑ i : Fin 2, (![t, -δ] i) • (![u, v] i) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, map_neg]
    linear_combination -h
  obtain ⟨k, a, y, hx, hrel'⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := T) (M := B)
    (f := ![t, -δ]) (x := ![u, v]) hrel
  have hc : ∀ j, δ ∣ a 0 j := fun j => ht _ ⟨a 1 j, by
    have := hrel' j
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    linear_combination this⟩
  choose c hc using hc
  refine ⟨∑ j, c j • y j, ?_⟩
  have hu : u = ∑ j, a 0 j • y j := hx 0
  rw [hu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc j, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]

theorem cancel [IsDomain T] [Module.Flat T B] {t : T} (ht : t ≠ 0) {u w : B}
    (h : algebraMap T B t * u = algebraMap T B t * w) : u = w := by
  have := dvd_of_flat (δ := 0) (t := t) (u := u - w) (v := 0)
    (fun a ha => by rw [zero_dvd_iff] at ha ⊢; exact (mul_eq_zero.1 ha).resolve_left ht)
    (by rw [map_zero, zero_mul, mul_sub, h, sub_self])
  rw [map_zero, zero_dvd_iff, sub_eq_zero] at this
  exact this

theorem not_mem_mul {P : Ideal T} [P.IsPrime] {a b : T} (ha : a ∉ P) (hb : b ∉ P) : a * b ∉ P :=
  fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim ha hb

theorem of_mem_map (P : Ideal T) [P.IsPrime] {π : T} (hPπ : ∀ p ∈ P, ∃ s ∉ P, π ∣ s * p) {y : B}
    (hy : y ∈ P.map (algebraMap T B)) : ∃ s ∉ P, algebraMap T B π ∣ algebraMap T B s * y := by
  let J : Ideal B :=
    { carrier := {y | ∃ s ∉ P, algebraMap T B π ∣ algebraMap T B s * y}
      add_mem' := by
        rintro a b ⟨s, hs, c, hc⟩ ⟨s', hs', c', hc'⟩
        exact ⟨s * s', not_mem_mul hs hs', algebraMap T B s' * c + algebraMap T B s * c', by
          rw [map_mul]; linear_combination algebraMap T B s' * hc + algebraMap T B s * hc'⟩
      zero_mem' := ⟨1, fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h), 0, by simp⟩
      smul_mem' := by
        rintro c a ⟨s, hs, d, hd⟩
        exact ⟨s, hs, c * d, by rw [smul_eq_mul]; linear_combination c * hd⟩ }
  have hle : P.map (algebraMap T B) ≤ J := Ideal.map_le_iff_le_comap.2 fun p hp => by
    obtain ⟨s, hs, d, hd⟩ := hPπ p hp
    exact ⟨s, hs, algebraMap T B d, by rw [← map_mul, hd, map_mul]⟩
  exact hle hy

end ArtinGaloisProofs.HeightOneValuativeCriterion
