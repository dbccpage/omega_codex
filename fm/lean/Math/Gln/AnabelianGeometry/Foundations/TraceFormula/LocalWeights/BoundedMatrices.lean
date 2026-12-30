import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.DualLatticeRiemannRoch
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical Matrix Pointwise
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ}

def BoundedValuationMatrices (k : ℕ) (V : P ka K) (g : V.1.ValueGroup) : Submodule ka (Matrix (Fin k) (Fin k) K) where
  carrier := {y | ∀ a b, V.1.valuation (y a b) ≤ g}
  add_mem' := fun hy hz a b => Valuation.map_add_le _ (hy a b) (hz a b)
  zero_mem' := fun a b => by simp
  smul_mem' := fun c y hy a b => by
    rw [Matrix.smul_apply, Algebra.smul_def, map_mul]
    have := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    simpa using mul_le_mul' this (hy a b)

theorem mul_mem_boundedValuationMatrices {V : P ka K} {g h : V.1.ValueGroup} {y z} (hy : y ∈ BoundedValuationMatrices k V g) (hz : z ∈ BoundedValuationMatrices k V h) :
    y * z ∈ BoundedValuationMatrices k V (g * h) := fun a b => by
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_le _ fun c _ => by rw [map_mul]; exact mul_le_mul' (hy a c) (hz c b)

theorem one_mem_boundedValuationMatrices (V : P ka K) : (1 : Matrix (Fin k) (Fin k) K) ∈ BoundedValuationMatrices k V 1 := fun a b => by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem pow_mem_boundedValuationMatrices {V : P ka K} {g : V.1.ValueGroup} {y} (hy : y ∈ BoundedValuationMatrices k V g) (n : ℕ) : y ^ n ∈ BoundedValuationMatrices k V (g ^ n) := by
  induction n with
  | zero => simpa using one_mem_boundedValuationMatrices V
  | succ n ih => rw [pow_succ, pow_succ]; exact mul_mem_boundedValuationMatrices ih hy

theorem mem_boundedValuationMatrices_one_of_mem_Kx {V : P ka K} {g : GL (Fin k) K} (h : g ∈ Kx k V) : g.val ∈ BoundedValuationMatrices k V 1 := by
  obtain ⟨u, rfl⟩ := h
  exact fun a b => (V.1.valuation_le_one_iff _).2 (u.val a b).2

theorem exists_mapMatrix_eq_of_mem_boundedValuationMatrices {V : P ka K} {y} (h : y ∈ BoundedValuationMatrices k V 1) : ∃ Y : Matrix (Fin k) (Fin k) V.1, V.1.subtype.mapMatrix Y = y :=
  ⟨fun a b => ⟨y a b, (V.1.valuation_le_one_iff _).1 (h a b)⟩, rfl⟩

theorem residue_mapMatrix_eq_zero_iff {V : P ka K} (Y : Matrix (Fin k) (Fin k) V.1) :
    (IsLocalRing.residue V.1).mapMatrix Y = 0 ↔ ∀ a b, V.1.valuation (V.1.subtype.mapMatrix Y a b) < 1 := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun a b => ?_
  exact (IsLocalRing.residue_eq_zero_iff _).trans (V.1.valuation_lt_one_iff _)

theorem exists_mem_Kx_eq_one_add_of_pow_valuation_lt_one {V : P ka K} {y} (h : y ∈ BoundedValuationMatrices k V 1) {m : ℕ} (hm : ∀ a b, V.1.valuation ((y ^ m) a b) < 1) :
    ∃ g ∈ Kx k V, g.val = 1 + y := by
  obtain ⟨Y, rfl⟩ := exists_mapMatrix_eq_of_mem_boundedValuationMatrices h
  rw [← map_pow, ← residue_mapMatrix_eq_zero_iff, map_pow] at hm
  have h1 : IsUnit ((IsLocalRing.residue V.1).mapMatrix (1 + Y)) := by
    rw [map_add, map_one]; exact IsNilpotent.isUnit_one_add ⟨m, hm⟩
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det] at h1
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_map_unit _ _ h1)
  refine ⟨_, ⟨u, rfl⟩, ?_⟩
  have : (GeneralLinearGroup.map V.1.subtype u).val = V.1.subtype.mapMatrix u.val := rfl
  rw [this, hu, map_add, map_one]

theorem cong_iff_sub_one_mem_boundedValuationMatrices {V : P ka K} {t : K} (ht : B.IsUnif V t) (N : ℤ) (g : GL (Fin k) K) :
    Cong V N g ↔ g ∈ Kx k V ∧ g.val - 1 ∈ BoundedValuationMatrices k V (V.1.valuation t ^ N) := by
  refine and_congr_right fun _ => ⟨fun h => h t ht, fun h s hs => ?_⟩
  rw [le_antisymm (ht.2 s hs.1) (hs.2 t ht.1)]; exact h

theorem cong_mul_inv {V : P ka K} {N : ℤ} {g h : GL (Fin k) K} (hg : Cong V N g) (hh : Cong V N h) : Cong V N (g * h⁻¹) := by
  refine ⟨mul_mem hg.1 (inv_mem hh.1), fun t ht => ?_⟩
  have h1 : (g.val - 1) - (h.val - 1) ∈ BoundedValuationMatrices k V (V.1.valuation t ^ N) := sub_mem (hg.2 t ht) (hh.2 t ht)
  have h2 := mul_mem_boundedValuationMatrices h1 (mem_boundedValuationMatrices_one_of_mem_Kx (inv_mem hh.1))
  rw [mul_one, sub_sub_sub_cancel_right, sub_mul, Units.mul_inv] at h2
  exact h2

theorem cong_zero_of_mem_Kx₂ {V : P ka K} {g : GL (Fin k) K} (hg : g ∈ Kx k V) : Cong V 0 g :=
  ⟨hg, fun t _ => by rw [zpow_zero]; exact sub_mem (mem_boundedValuationMatrices_one_of_mem_Kx hg) (one_mem_boundedValuationMatrices V)⟩

theorem ne_zero_of_isUnif₁₂ {V : P ka K} {t : K} (ht : B.IsUnif V t) : t ≠ 0 := by
  rintro rfl
  refine V.2.2 (eq_top_iff.2 fun a _ => ?_)
  by_contra h
  have h0 : a ≠ 0 := by rintro rfl; exact h (zero_mem _)
  have h1 : 1 < V.1.valuation a := not_le.1 fun h' => h ((V.1.valuation_le_one_iff _).1 h')
  have := ht.2 a⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1)
  simp [h0] at this

theorem exists_cong_eq_one_add_of_mem_boundedValuationMatrices {V : P ka K} {t : K} (ht : B.IsUnif V t) {N : ℤ} (hN : 1 ≤ N) {y}
    (hy : y ∈ BoundedValuationMatrices k V (V.1.valuation t ^ N)) : ∃ g : GL (Fin k) K, Cong V N g ∧ g.val = 1 + y := by
  have h0 : 0 < V.1.valuation t := by simpa [pos_iff_ne_zero] using ne_zero_of_isUnif₁₂ ht
  have h1 : V.1.valuation t ^ N < 1 := zpow_lt_one₀ h0 ht.1 hN
  obtain ⟨g, hg, e⟩ := exists_mem_Kx_eq_one_add_of_pow_valuation_lt_one (y := y) (fun a b => ((hy a b).trans_lt h1).le) (m := 1)
    (fun a b => by rw [pow_one]; exact (hy a b).trans_lt h1)
  exact ⟨g, (cong_iff_sub_one_mem_boundedValuationMatrices ht N g).2 ⟨hg, by rwa [e, add_sub_cancel_left]⟩, e⟩

theorem exists_pow_eq_zero_of_nil_nonUnitalSubring {R : Type} [Ring R] [Finite R] (S : NonUnitalSubring R) (h : ∀ s ∈ S, IsNilpotent s) :
    ∃ m : ℕ, ∀ y ∈ (S : Set R) ^ m, y = 0 := by
  let A : Subring R :=
    { carrier := {r | ∀ s ∈ S, r * s ∈ S}
      mul_mem' := fun ha hb s hs => by rw [mul_assoc]; exact ha _ (hb s hs)
      one_mem' := fun s hs => by rwa [one_mul]
      add_mem' := fun ha hb s hs => by rw [add_mul]; exact add_mem (ha s hs) (hb s hs)
      zero_mem' := fun s _ => by rw [zero_mul]; exact zero_mem _
      neg_mem' := fun ha s hs => by rw [neg_mul]; exact neg_mem (ha s hs) }
  have : IsArtinianRing A := isArtinian_of_finite
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  have key : ∀ n : ℕ, ∀ y ∈ (S : Set R) ^ n, ∃ a ∈ Ideal.jacobson (⊥ : Ideal A) ^ n, a.1 = y := by
    intro n
    induction n with
    | zero => intro y hy; exact ⟨1, by simp [Submodule.pow_zero, Ideal.one_eq_top], by simpa using Eq.symm hy⟩
    | succ n ih =>
      intro y hy
      rw [pow_succ] at hy
      obtain ⟨u, hu, s, hs, rfl⟩ := hy
      obtain ⟨a, ha, rfl⟩ := ih u hu
      refine ⟨a * ⟨s, fun s' hs' => mul_mem hs hs'⟩, ?_, rfl⟩
      rw [Submodule.pow_succ]
      refine Ideal.mul_mem_mul ha (Ideal.mem_jacobson_iff.2 fun b => ?_)
      obtain ⟨j, hj⟩ := h _ (b.2 s hs)
      obtain ⟨w, hw⟩ := IsNilpotent.isUnit_add_one (r := b * (⟨s, fun s' hs' => mul_mem hs hs'⟩ : A)) ⟨j, Subtype.ext (by simpa using hj)⟩
      refine ⟨↑w⁻¹, ?_⟩
      rw [Ideal.mem_bot, mul_assoc, ← mul_add_one, ← hw, Units.inv_mul, sub_self]
  refine ⟨m, fun y hy => ?_⟩
  obtain ⟨a, ha, rfl⟩ := key m y hy
  rw [hm] at ha
  rw [show a = 0 from ha]; rfl

theorem exists_pow_valuation_lt_one_of_nil {x : P ka K} [Finite (IsLocalRing.ResidueField x.1)] {J : NonUnitalMatrixSubalgebra ka K k} (hJ : Nil x J) :
    ∃ m : ℕ, ∀ y ∈ (J : Set (Matrix (Fin k) (Fin k) K)) ^ m, ∀ a b, x.1.valuation (y a b) < 1 := by
  let ι := (x.1.subtype.mapMatrix : Matrix (Fin k) (Fin k) x.1 →+* _)
  let ρ := ((IsLocalRing.residue x.1).mapMatrix : Matrix (Fin k) (Fin k) x.1 →+* _)
  let S0 := J.toNonUnitalSubring.comap ι.toNonUnitalRingHom
  obtain ⟨m, hm⟩ := exists_pow_eq_zero_of_nil_nonUnitalSubring (S0.map ρ.toNonUnitalRingHom) (by
    rintro _ ⟨Y, hY, rfl⟩
    refine ⟨k, ?_⟩
    show ρ Y ^ k = 0
    rw [← map_pow, residue_mapMatrix_eq_zero_iff, map_pow]
    exact (hJ _ hY).2)
  have e : (J : Set (Matrix (Fin k) (Fin k) K)) = ι '' S0 := by
    ext y
    refine ⟨fun hy => ?_, by rintro ⟨Y, hY, rfl⟩; exact hY⟩
    obtain ⟨Y, rfl⟩ := exists_mapMatrix_eq_of_mem_boundedValuationMatrices (V := x) (y := y) fun a b => (x.1.valuation_le_one_iff _).2 ((hJ y hy).1 a b)
    exact ⟨Y, hy, rfl⟩
  refine ⟨m, fun y hy => ?_⟩
  rw [e, ← Set.image_pow] at hy
  obtain ⟨Y, hY, rfl⟩ := hy
  refine (residue_mapMatrix_eq_zero_iff Y).1 (hm _ ?_)
  have : ((S0.map ρ.toNonUnitalRingHom : NonUnitalSubring _) : Set _) = ρ '' S0 := rfl
  rw [this, ← Set.image_pow]
  exact ⟨Y, hY, rfl⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
