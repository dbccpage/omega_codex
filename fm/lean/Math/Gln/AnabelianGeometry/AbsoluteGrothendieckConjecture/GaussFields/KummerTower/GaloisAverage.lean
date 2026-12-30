import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.FixedElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.Orthonormality

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

def galoisMultiPower {K : Subfield CC} {g N : ℕ} (s : Fin g → isometricAutFixing K) (b : Fin g → Fin N) :
    isometricAutFixing K :=
  (List.ofFn fun j => s j ^ (b j : ℕ)).prod

def galoisMultiPowerMean {K : Subfield CC} {g : ℕ} (p k : ℕ) (s : Fin g → isometricAutFixing K) (a : CC) : CC :=
  ((p ^ (k * g) : ℕ) : CC)⁻¹ * ∑ b : Fin g → Fin (p ^ k), (galoisMultiPower s b).1 a

theorem isometricAutFixing_pow_apply_of_eigen {K : Subfield CC} (σ : isometricAutFixing K) {z ζ : CC} (hζ : ζ ∈ K)
    (h : σ.1 z = ζ * z) (t : ℕ) : (σ ^ t).1 z = ζ ^ t * z := by
  induction t with
  | zero => rw [pow_zero, pow_zero, one_mul]; rfl
  | succ t ih =>
    rw [pow_succ, isometricAutFixing_mul_apply, h, map_mul, isometricAutFixing_fix (σ ^ t) hζ, ih]
    ring

theorem isometricAutFixing_listProd_apply_of_eigen {K : Subfield CC} : ∀ {g : ℕ} (f : Fin g → isometricAutFixing K) (ζ : Fin g → CC)
    (z : CC), (∀ j, ζ j ∈ K) → (∀ j, (f j).1 z = ζ j * z) →
    (List.ofFn f).prod.1 z = (∏ j, ζ j) * z
  | 0, f, ζ, z, _, _ => by
    rw [List.ofFn_zero, List.prod_nil, Fin.prod_univ_zero, one_mul]
    rfl
  | g + 1, f, ζ, z, hζ, hf => by
    rw [List.ofFn_succ, List.prod_cons, isometricAutFixing_mul_apply,
      isometricAutFixing_listProd_apply_of_eigen (fun j => f j.succ) (fun j => ζ j.succ) z (fun j => hζ _) (fun j => hf _),
      map_mul, hf 0, isometricAutFixing_fix (f 0) (prod_mem fun j _ => hζ j.succ), Fin.prod_univ_succ]
    ring

theorem galoisMultiPower_gen {K : Subfield CC} {g N : ℕ} (s : Fin g → isometricAutFixing K) (b : Fin g → Fin N)
    (z : CC) (ζ : Fin g → CC) (hζ : ∀ j, ζ j ∈ K) (hs : ∀ j, (s j).1 z = ζ j * z) :
    (galoisMultiPower s b).1 z = (∏ j, ζ j ^ (b j : ℕ)) * z :=
  isometricAutFixing_listProd_apply_of_eigen _ (fun j => ζ j ^ (b j : ℕ)) z (fun j => pow_mem (hζ j) _)
    (fun j => isometricAutFixing_pow_apply_of_eigen (s j) (hζ j) (hs j) _)

theorem G_eq_on {K : Subfield CC} (σ τ : isometricAutFixing K) (T : Set CC)
    (hT : ∀ a ∈ T, σ.1 a = τ.1 a) :
    ∀ a ∈ closure (Subfield.closure T : Set CC), σ.1 a = τ.1 a := by
  have hfix := isometricAut_fix_closure_subfield (τ⁻¹ * σ) T (fun a ha => by
    show τ.1.symm (σ.1 a) = a
    rw [hT a ha]
    exact τ.1.symm_apply_apply a)
  intro a ha
  have h1 : τ.1.symm (σ.1 a) = a := hfix a ha
  calc σ.1 a = τ.1 (τ.1.symm (σ.1 a)) := (τ.1.apply_symm_apply _).symm
    _ = τ.1 a := by rw [h1]

theorem galoisMultiPowerMean_add {K : Subfield CC} {g : ℕ} (k : ℕ) (s : Fin g → isometricAutFixing K) (a b : CC) :
    galoisMultiPowerMean p k s (a + b) = galoisMultiPowerMean p k s a + galoisMultiPowerMean p k s b := by
  unfold galoisMultiPowerMean
  simp only [map_add, Finset.sum_add_distrib, mul_add]

theorem galoisMultiPowerMean_neg {K : Subfield CC} {g : ℕ} (k : ℕ) (s : Fin g → isometricAutFixing K) (a : CC) :
    galoisMultiPowerMean p k s (-a) = -galoisMultiPowerMean p k s a := by
  unfold galoisMultiPowerMean
  simp only [map_neg, Finset.sum_neg_distrib, mul_neg]

theorem galoisMultiPowerMean_sum {K : Subfield CC} {g : ℕ} (k : ℕ) (s : Fin g → isometricAutFixing K) {ι : Type*}
    (T : Finset ι) (f : ι → CC) :
    galoisMultiPowerMean p k s (∑ i ∈ T, f i) = ∑ i ∈ T, galoisMultiPowerMean p k s (f i) := by
  unfold galoisMultiPowerMean
  simp only [map_sum]
  rw [Finset.sum_comm, Finset.mul_sum]

theorem galoisMultiPowerMean_mul {K : Subfield CC} {g : ℕ} (k : ℕ) (s : Fin g → isometricAutFixing K) (c : CC) {y : CC}
    (hy : y ∈ K) : galoisMultiPowerMean p k s (c * y) = galoisMultiPowerMean p k s c * y := by
  unfold galoisMultiPowerMean
  simp only [map_mul, isometricAutFixing_fix _ hy]
  rw [← Finset.sum_mul, mul_assoc]

theorem galoisMultiPowerMean_fix [CharZero CC] {K : Subfield CC} {g : ℕ} (k : ℕ) (s : Fin g → isometricAutFixing K)
    {a : CC} (ha : a ∈ K) : galoisMultiPowerMean p k s a = a := by
  have hp := (Fact.out : p.Prime)
  unfold galoisMultiPowerMean
  simp only [isometricAutFixing_fix _ ha, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ← pow_mul, mul_comm k g]
  have h0 : ((p ^ (g * k) : ℕ) : CC) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hp.ne_zero)
  rw [inv_mul_cancel₀ h0, one_mul]

theorem sum_primitiveRoot_pow_mul_eq_ite {ζ : CC} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) {c : ℕ} (hc : c < N) :
    ∑ t : Fin N, ζ ^ ((t : ℕ) * c) = if c = 0 then (N : CC) else 0 := by
  split_ifs with h0
  · subst h0
    simp
  · have hne : ζ ^ c ≠ 1 := hζ.pow_ne_one_of_pos_of_lt h0 hc
    rw [Fin.sum_univ_eq_sum_range (fun t => ζ ^ (t * c)) N]
    have e : ∀ t : ℕ, ζ ^ (t * c) = (ζ ^ c) ^ t := fun t => by rw [← pow_mul, mul_comm]
    simp_rw [e]
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
