import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.MatrixIdentityNearUnits
open PadicHodge
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem small_zero₃ (s : ℕ) : IsPowMultipleOfAmax p A s 0 := ⟨0, by simp⟩

theorem small_add₃ {s : ℕ} {x y : BmaxPlusWithCoefficients p A} (hx : IsPowMultipleOfAmax p A s x) (hy : IsPowMultipleOfAmax p A s y) : IsPowMultipleOfAmax p A s (x + y) := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨z + w, by rw [map_add, mul_add]⟩

theorem small_neg₂ {s : ℕ} {x : BmaxPlusWithCoefficients p A} (hx : IsPowMultipleOfAmax p A s x) : IsPowMultipleOfAmax p A s (-x) := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨-z, by rw [map_neg, mul_neg]⟩

theorem small_sub₂ {s : ℕ} {x y : BmaxPlusWithCoefficients p A} (hx : IsPowMultipleOfAmax p A s x) (hy : IsPowMultipleOfAmax p A s y) : IsPowMultipleOfAmax p A s (x - y) := by
  rw [sub_eq_add_neg]; exact small_add₃ hx (small_neg₂ hy)

theorem small_algebraMap_mul {s : ℕ} (w : AmaxWithCoefficients p A) {x : BmaxPlusWithCoefficients p A} (hx : IsPowMultipleOfAmax p A s x) :
    IsPowMultipleOfAmax p A s (algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) w * x) := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨w * z, by rw [map_mul]; ring⟩

theorem small_mul_algebraMap {s : ℕ} (w : AmaxWithCoefficients p A) {x : BmaxPlusWithCoefficients p A} (hx : IsPowMultipleOfAmax p A s x) :
    IsPowMultipleOfAmax p A s (x * algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) w) := by
  rw [mul_comm]; exact small_algebraMap_mul w hx

theorem small_sum₃ {s : ℕ} {ι : Type} (t : Finset ι) (f : ι → BmaxPlusWithCoefficients p A) (h : ∀ i ∈ t, IsPowMultipleOfAmax p A s (f i)) :
    IsPowMultipleOfAmax p A s (∑ i ∈ t, f i) :=
  Finset.sum_induction _ _ (fun _ _ => small_add₃) (small_zero₃ s) h

theorem small_galois {s : ℕ} (g : Γ p) {x : BmaxPlusWithCoefficients p A} (hx : IsPowMultipleOfAmax p A s x) : IsPowMultipleOfAmax p A s ((mσ A g).B x) := by
  obtain ⟨z, rfl⟩ := hx
  refine ⟨(mσ A g).M z, ?_⟩
  rw [map_mul, map_pow, map_natCast]
  congr 1
  exact IsLocalization.map_eq _ _

theorem φ_mem (a : A) : ∃ w : AmaxWithCoefficients p A, rB p A (aR p A a) = algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) w :=
  ⟨algebraMap (AinfWithCoefficients p A) (AmaxWithCoefficients p A) (aR p A a), rfl⟩

theorem small_matrix_mul_left {m : ℕ} {s : ℕ} (Y X : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A))
    (hY : ∀ i j, ∃ w : AmaxWithCoefficients p A, Y i j = algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) w) (hX : ∀ i j, IsPowMultipleOfAmax p A s (X i j)) :
    ∀ i j, IsPowMultipleOfAmax p A s ((Y * X) i j) := fun i j => by
  rw [Matrix.mul_apply]
  refine small_sum₃ _ _ fun l _ => ?_
  obtain ⟨w, hw⟩ := hY i l
  rw [hw]; exact small_algebraMap_mul w (hX l j)

theorem small_matrix_mul_right {m : ℕ} {s : ℕ} (X Y : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A))
    (hX : ∀ i j, IsPowMultipleOfAmax p A s (X i j)) (hY : ∀ i j, ∃ w : AmaxWithCoefficients p A, Y i j = algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) w) :
    ∀ i j, IsPowMultipleOfAmax p A s ((X * Y) i j) := fun i j => by
  rw [Matrix.mul_apply]
  refine small_sum₃ _ _ fun l _ => ?_
  obtain ⟨w, hw⟩ := hY l j
  rw [hw]; exact small_mul_algebraMap w (hX i l)

end ArtinAllFieldsProofs.MatrixIdentityNearUnits
