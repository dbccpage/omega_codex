import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.ComplexIsomorphism
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.LimitOverOpenIdeals
set_option autoImplicit false
open Matrix ArtinGalois.Fam
open DworkFamily.St (Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InverseLimitModelComplex
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

variable (D c n) in
def J : Ideal (LevelWeightDiamondAlgebra D c n) := Ideal.span {(B.p : LevelWeightDiamondAlgebra D c n)} ⊔ RingHom.ker (levelAlgebraAugmentation D c n)

variable (D c n) in
def AugmentationPowerChain (k : ℕ) : OpenIwasawaIdeal D c n :=
  ⟨J D c n ^ (2 ^ k), ⟨2 ^ k, Ideal.pow_mem_pow (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) _⟩,
    2 ^ k, Ideal.pow_right_mono le_sup_right _⟩

theorem I_anti {j k : ℕ} (h : j ≤ k) : (AugmentationPowerChain D c n k).1 ≤ (AugmentationPowerChain D c n j).1 :=
  Ideal.pow_le_pow_right (Nat.pow_le_pow_right (by norm_num) h)

theorem I_le (k : ℕ) : (AugmentationPowerChain D c n (k + 1)).1 ≤ (AugmentationPowerChain D c n k).1 := I_anti (Nat.le_succ k)

theorem sqz (k : ℕ) (x y : LevelWeightDiamondAlgebra D c n ⧸ (AugmentationPowerChain D c n (k + 1)).1) (hx : Ideal.Quotient.factor (I_le k) x = 0)
    (hy : Ideal.Quotient.factor (I_le k) y = 0) : x * y = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx hy
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  show a * b ∈ J D c n ^ (2 ^ (k + 1))
  rw [pow_succ, pow_mul, sq]
  exact Ideal.mul_mem_mul hx hy

theorem cofinal (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (h : IsOpenLevelIdeal n 𝔞) : ∃ k, (AugmentationPowerChain D c n k).1 ≤ 𝔞 := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  refine ⟨a + b, ?_⟩
  show J D c n ^ (2 ^ (a + b)) ≤ 𝔞
  calc J D c n ^ (2 ^ (a + b)) ≤ J D c n ^ (a + b) := Ideal.pow_le_pow_right (Nat.lt_two_pow_self).le
    _ ≤ Ideal.span {(B.p : LevelWeightDiamondAlgebra D c n)} ^ a ⊔ RingHom.ker (levelAlgebraAugmentation D c n) ^ b := Ideal.sup_pow_add_le_pow_sup_pow
    _ ≤ 𝔞 := sup_le (by rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]; exact ha) hb

theorem ker_augmentation_le_augmentationPowerChain_zero : RingHom.ker (levelAlgebraAugmentation D c n) ≤ (AugmentationPowerChain D c n 0).1 := by
  show _ ≤ J D c n ^ (2 ^ 0)
  rw [pow_zero, pow_one]
  exact le_sup_right

theorem augmentation_algebraMap (o : c.O) : levelAlgebraAugmentation D c n (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o) = o := ArtinGaloisProofs.CochainHomotopyLifting.resS_algebraMap₂ o

theorem norm_le_one (o : c.O) : ‖(o : Ql B.p)‖ ≤ 1 := by
  have := o.2.2
  exact_mod_cast this

theorem inMax_of_nonunit {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} (hk : RingHom.ker (levelAlgebraAugmentation D c n) ≤ 𝔞) (x : LevelWeightDiamondAlgebra D c n)
    (hx : ¬ IsUnit (Ideal.Quotient.mk 𝔞 x)) : InMax D c n x := by
  by_contra hm
  set o := levelAlgebraAugmentation D c n x with ho
  have h2 : ‖(o : Ql B.p)‖ = 1 := le_antisymm (norm_le_one o) (not_lt.1 hm)
  have hne : (o : Ql B.p) ≠ 0 := by intro h; rw [h, norm_zero] at h2; exact zero_ne_one h2
  have hy : ((o : Ql B.p)⁻¹) ∈ Oof B c.Ep := by
    refine Subring.mem_inf.2 ⟨?_, ?_⟩
    · have h0 : (o : Ql B.p) ∈ c.Ep := (Subring.mem_inf.1 o.2).1
      show _ ∈ c.Ep
      exact inv_mem h0
    · refine (Valuation.mem_valuationSubring_iff _ _).2 ?_
      have : ‖(o : Ql B.p)⁻¹‖ ≤ 1 := by rw [norm_inv, h2, inv_one]
      exact_mod_cast (show ((Valued.v ((o : Ql B.p)⁻¹) : NNReal) : ℝ) ≤ 1 from this)
  let y : LevelWeightDiamondAlgebra D c n := algebraMap c.O (LevelWeightDiamondAlgebra D c n) ⟨_, hy⟩
  have hker : x * y - 1 ∈ RingHom.ker (levelAlgebraAugmentation D c n) := by
    rw [RingHom.mem_ker, map_sub, map_mul, augmentation_algebraMap, map_one, sub_eq_zero]
    exact Subtype.ext (by push_cast; exact mul_inv_cancel₀ hne)
  apply hx
  have h : Ideal.Quotient.mk 𝔞 x * Ideal.Quotient.mk 𝔞 y = 1 := by
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔞), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hk hker
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem I0_ne_top : (AugmentationPowerChain D c n 0).1 ≠ ⊤ := by
  intro h
  have h1 : (1 : LevelWeightDiamondAlgebra D c n) ∈ J D c n := by
    have : (1 : LevelWeightDiamondAlgebra D c n) ∈ (AugmentationPowerChain D c n 0).1 := h ▸ Submodule.mem_top
    simpa [AugmentationPowerChain] using this
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h1
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  have e := congrArg (levelAlgebraAugmentation D c n) hyz
  rw [map_add, map_mul, map_natCast, RingHom.mem_ker.1 hz, add_zero, map_one] at e
  have e2 := congrArg (fun o : c.O => ‖(o : Ql B.p)‖) e
  simp only [Subring.coe_mul, SubringClass.coe_natCast, norm_mul, OneMemClass.coe_one, norm_one] at e2
  have hlt : ‖(B.p : Ql B.p)‖ < 1 := by
    rw [show (B.p : Ql B.p) = algebraMap ℚ_[B.p] (Ql B.p) (B.p : ℚ_[B.p]) from (map_natCast _ _).symm, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have := norm_le_one (levelAlgebraAugmentation D c n a)
  nlinarith [norm_nonneg ((levelAlgebraAugmentation D c n a : c.O) : Ql B.p), norm_nonneg (B.p : Ql B.p)]

theorem red_chain (z : ∀ k, LevelWeightDiamondAlgebra D c n ⧸ (AugmentationPowerChain D c n k).1)
    (hz : ∀ k, Ideal.Quotient.factor (I_le k) (z (k + 1)) = z k) (j k : ℕ) (h : j ≤ k) :
    Ideal.Quotient.factor (I_anti h) (z k) = z j := by
  induction k, h using Nat.le_induction with
  | base => show Ideal.Quotient.factor (le_refl _) (z j) = z j; rw [Ideal.Quotient.factor_eq]; rfl
  | succ k hjk ih => rw [← ih, ← hz k, Ideal.Quotient.factor_comp_apply]

theorem indep (z : ∀ k, LevelWeightDiamondAlgebra D c n ⧸ (AugmentationPowerChain D c n k).1)
    (hz : ∀ k, Ideal.Quotient.factor (I_le k) (z (k + 1)) = z k) {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} (j k : ℕ)
    (hj : (AugmentationPowerChain D c n j).1 ≤ 𝔞) (hk : (AugmentationPowerChain D c n k).1 ≤ 𝔞) :
    Ideal.Quotient.factor hj (z j) = Ideal.Quotient.factor hk (z k) := by
  rw [← red_chain z hz j (max j k) (le_max_left _ _), ← red_chain z hz k (max j k) (le_max_right _ _),
    Ideal.Quotient.factor_comp_apply, Ideal.Quotient.factor_comp_apply]

theorem exists_limit_of_compatible (hc : IwasawaCompleteForOpenIdeals) (z : ∀ k, LevelWeightDiamondAlgebra D c n ⧸ (AugmentationPowerChain D c n k).1)
    (hz : ∀ k, Ideal.Quotient.factor (I_le k) (z (k + 1)) = z k) :
    ∃ s : LevelWeightDiamondAlgebra D c n, ∀ k, Ideal.Quotient.mk (AugmentationPowerChain D c n k).1 s = z k := by
  choose K hK using fun 𝔞 : OpenIwasawaIdeal D c n => cofinal 𝔞.1 𝔞.2
  obtain ⟨s, hs, -⟩ := hc B D c n (fun 𝔞 => Ideal.Quotient.factor (hK 𝔞) (z (K 𝔞))) (fun 𝔞 𝔞' h => by
    rw [Ideal.Quotient.factor_comp_apply]; exact indep z hz _ _ _ _)
  refine ⟨s, fun k => ?_⟩
  rw [hs (AugmentationPowerChain D c n k), indep z hz _ k _ le_rfl]
  show Ideal.Quotient.factor (le_refl _) (z k) = z k
  rw [Ideal.Quotient.factor_eq]; rfl

theorem eq_of_forall_quotient_mk_eq (hc : IwasawaCompleteForOpenIdeals) (x y : LevelWeightDiamondAlgebra D c n)
    (h : ∀ k, Ideal.Quotient.mk (AugmentationPowerChain D c n k).1 x = Ideal.Quotient.mk (AugmentationPowerChain D c n k).1 y) : x = y := by
  choose K hK using fun 𝔞 : OpenIwasawaIdeal D c n => cofinal 𝔞.1 𝔞.2
  exact (hc B D c n (fun 𝔞 => Ideal.Quotient.mk 𝔞.1 x) fun _ _ h => Ideal.Quotient.factor_mk h x).unique
    (fun _ => rfl) (fun 𝔞 => by rw [← Ideal.Quotient.factor_mk (hK 𝔞) y, ← h, Ideal.Quotient.factor_mk])

theorem matrix_eq_of_forall_map_augmentationPowerChain_eq (hc : IwasawaCompleteForOpenIdeals) {ι κ : Type} (M M' : Matrix ι κ (LevelWeightDiamondAlgebra D c n))
    (h : ∀ k, M.map (Ideal.Quotient.mk (AugmentationPowerChain D c n k).1) = M'.map (Ideal.Quotient.mk (AugmentationPowerChain D c n k).1)) : M = M' :=
  Matrix.ext fun a b => eq_of_forall_quotient_mk_eq hc _ _ fun k => congrFun (congrFun (h k) a) b
end ArtinGaloisProofs.InverseLimitModelComplex
