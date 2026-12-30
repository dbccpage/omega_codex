import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.FirstCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.PrimitiveElement

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F]

def co_k (χ : F →* Multiplicative (ZMod p)) (x f : F) : ℤ :=
  ((Multiplicative.toAdd (χ f) * (Multiplicative.toAdd (χ x))⁻¹).val : ℤ)

def co_Lt (χ : F →* Multiplicative (ZMod p)) (x : F) (lam : F → ZMod p) (f : F) : ZMod p :=
  lam (f * x ^ (- co_k p χ x f))

theorem co_k_cast (χ : F →* Multiplicative (ZMod p)) (x f : F) :
    ((co_k p χ x f : ℤ) : ZMod p) = Multiplicative.toAdd (χ f) * (Multiplicative.toAdd (χ x))⁻¹ := by
  simp [co_k]

theorem co_k_mem (χ : F →* Multiplicative (ZMod p)) {x : F} (hx : χ x ≠ 1) (f : F) :
    f * x ^ (- co_k p χ x f) ∈ χ.ker := by
  have hc : Multiplicative.toAdd (χ x) ≠ 0 := fun h => hx (by
    have : χ x = Multiplicative.ofAdd (Multiplicative.toAdd (χ x)) := rfl
    rw [this, h]; rfl)
  rw [MonoidHom.mem_ker, map_mul, map_zpow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_mul, toAdd_zpow, toAdd_one, zsmul_eq_mul, Int.cast_neg, co_k_cast, neg_mul, mul_assoc,
    inv_mul_cancel₀ hc, mul_one, add_neg_cancel]

theorem co_lam_z (χ : F →* Multiplicative (ZMod p)) {x : F} {lam : F → ZMod p}
    (hinv : ∀ y ∈ χ.ker, lam (x * y * x⁻¹) = lam y) (a : ℤ) :
    ∀ w ∈ χ.ker, lam (x ^ a * w * (x ^ a)⁻¹) = lam w := by
  have hinv' : ∀ y ∈ χ.ker, lam (x⁻¹ * y * x) = lam y := fun y hy => by
    have h := hinv _ ((co_conj_ker p χ x⁻¹ y).2 hy)
    rw [inv_inv] at h
    rw [← h]; congr 1; group
  induction a using Int.induction_on with
  | zero => intro w _; simp
  | succ i ih =>
    intro w hw
    have e : x ^ ((i : ℤ) + 1) * w * (x ^ ((i : ℤ) + 1))⁻¹ = x * (x ^ (i : ℤ) * w * (x ^ (i : ℤ))⁻¹) * x⁻¹ := by group
    rw [e, hinv _ ((co_conj_ker p χ _ _).2 hw), ih w hw]
  | pred i ih =>
    intro w hw
    have e : x ^ (-(i : ℤ) - 1) * w * (x ^ (-(i : ℤ) - 1))⁻¹ = x⁻¹ * (x ^ (-(i : ℤ)) * w * (x ^ (-(i : ℤ)))⁻¹) * x := by group
    rw [e, hinv' _ ((co_conj_ker p χ _ _).2 hw), ih w hw]

theorem co_Lt_add (χ : F →* Multiplicative (ZMod p)) {x : F} (hx : χ x ≠ 1) {lam : F → ZMod p}
    (hl : ∀ y ∈ χ.ker, ∀ z ∈ χ.ker, lam (y * z) = lam y + lam z)
    (hinv : ∀ y ∈ χ.ker, lam (x * y * x⁻¹) = lam y) {K : Subgroup F} (hKW : K ≤ χ.ker) (hxK : x ^ p ∈ K)
    (hK : ∀ y ∈ K, lam y = 0) (f g : F) : co_Lt p χ x lam (f * g) = co_Lt p χ x lam f + co_Lt p χ x lam g := by
  set a := co_k p χ x f
  set b := co_k p χ x g
  set c := co_k p χ x (f * g)
  have hd : ((a + b - c : ℤ) : ZMod p) = 0 := by
    simp only [a, b, c, Int.cast_sub, Int.cast_add, co_k_cast, map_mul, toAdd_mul]; ring
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hd
  have e : f * g * x ^ (-c) = (f * x ^ (-a)) * (x ^ a * (g * x ^ (-b)) * (x ^ a)⁻¹) * x ^ (a + b - c) := by group
  have h3 : x ^ (a + b - c) ∈ K := by
    rw [hm, zpow_mul, zpow_natCast]; exact K.zpow_mem hxK m
  have h1 := co_k_mem p χ hx f
  have h2 := co_k_mem p χ hx g
  have h2' := (co_conj_ker p χ (x ^ a) _).2 h2
  unfold co_Lt
  rw [e, hl _ (χ.ker.mul_mem h1 h2') _ (hKW h3), hl _ h1 _ h2', hK _ h3, co_lam_z p χ hinv a _ h2, add_zero]

theorem co_Lt_W (χ : F →* Multiplicative (ZMod p)) (x : F) (lam : F → ZMod p) {w : F} (hw : w ∈ χ.ker) :
    co_Lt p χ x lam w = lam w := by
  have : co_k p χ x w = 0 := by
    have hw' : χ w = 1 := hw
    simp [co_k, hw']
  simp [co_Lt, this]

theorem co_Lt_x (χ : F →* Multiplicative (ZMod p)) {x : F} (hx : χ x ≠ 1) {lam : F → ZMod p} (h1 : lam 1 = 0) :
    co_Lt p χ x lam x = 0 := by
  haveI : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  have hc : Multiplicative.toAdd (χ x) ≠ 0 := fun h => hx (by
    have : χ x = Multiplicative.ofAdd (Multiplicative.toAdd (χ x)) := rfl
    rw [this, h]; rfl)
  have : co_k p χ x x = 1 := by simp [co_k, mul_inv_cancel₀ hc, ZMod.val_one]
  simp [co_Lt, this, h1]

end

end
end AbsoluteGrothendieck.UniformWeights.Core
