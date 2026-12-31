import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.AugmentationNilpotence.AugmentationPowers
namespace AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
open MonoidAlgebra
noncomputable section

variable {F : Type} [Group F]

theorem powerMultiples_mul (q a b : ℕ) : powMultiples (F := F) q a * powMultiples q b ≤ powMultiples q (a + b) := by
  rw [powMultiples, powMultiples, Submodule.span_mul_span, powMultiples]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨y, rfl⟩, _, ⟨z, rfl⟩, rfl⟩
  refine ⟨y * z, ?_⟩
  have hc : y * (q : MonoidAlgebra ℤ F) ^ b = (q : MonoidAlgebra ℤ F) ^ b * y :=
    ((Nat.cast_commute q y).pow_left b).eq.symm
  show (q : MonoidAlgebra ℤ F) ^ a * y * ((q : MonoidAlgebra ℤ F) ^ b * z) = _
  rw [pow_add, mul_assoc ((q : MonoidAlgebra ℤ F) ^ a), ← mul_assoc y, hc]
  simp only [mul_assoc]

theorem sup_pow_le_pow_sup_of_twoSided (X Y : Submodule ℤ (MonoidAlgebra ℤ F)) (h1 : Y * ⊤ ≤ Y) (h2 : ⊤ * Y ≤ Y)
    (n : ℕ) : (X ⊔ Y) ^ n ≤ X ^ n ⊔ Y := by
  induction n with
  | zero => exact le_sup_left
  | succ n ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.sup_mul, Submodule.mul_sup, Submodule.mul_sup]
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · rw [← pow_succ]; exact le_sup_left
    · exact ((mul_le_mul' le_top le_rfl).trans h2).trans le_sup_right
    · exact ((mul_le_mul' le_rfl le_top).trans h1).trans le_sup_right
    · exact ((mul_le_mul' le_rfl le_top).trans h1).trans le_sup_right

theorem sup_powerMultiples_one_pow_le (q : ℕ) (K : Submodule ℤ (MonoidAlgebra ℤ F)) (h1 : K * ⊤ ≤ K) (h2 : ⊤ * K ≤ K)
    (a : ℕ) : (K ⊔ powMultiples q 1) ^ a ≤ K ⊔ powMultiples q a := by
  induction a with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨1, by simp⟩)
  | succ a ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.sup_mul, Submodule.mul_sup, Submodule.mul_sup]
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · exact ((mul_le_mul' le_rfl le_top).trans h1).trans le_sup_left
    · exact ((mul_le_mul' le_rfl le_top).trans h1).trans le_sup_left
    · exact ((mul_le_mul' le_top le_rfl).trans h2).trans le_sup_left
    · exact (powerMultiples_mul q a 1).trans le_sup_right

theorem pow_dvd_linearExtension_of_mem_powerMultiples (p : ℕ) [Fact p.Prime] (f : F → ℤ_[p]) (a : ℕ) (x : MonoidAlgebra ℤ F) (hx : x ∈ powMultiples p a) :
    (p : ℤ_[p]) ^ a ∣ groupAlgebraLinearExtension f x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    have : (p : MonoidAlgebra ℤ F) ^ a * y = ((p : ℤ) ^ a) • y := by
      rw [zsmul_eq_mul]; push_cast; rfl
    rw [this, map_zsmul, zsmul_eq_mul]; push_cast
    exact Dvd.intro _ rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact dvd_add hx hy
  | smul c x _ hx => rw [map_zsmul, zsmul_eq_mul]; exact Dvd.dvd.mul_left hx _

end
end AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
