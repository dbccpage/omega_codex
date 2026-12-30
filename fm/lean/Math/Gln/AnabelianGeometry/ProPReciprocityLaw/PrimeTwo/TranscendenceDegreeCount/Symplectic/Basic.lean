import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Rosati
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Symplectic.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Count
open Matrix ProP.Family ProP.Count
open ProP.Reduction.Rosati (transpose_riemannForm riemannForm_mul_riemannForm map_riemannForm)
open scoped Pointwise

variable {g : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {u u' : Mat (g + g) R} {χ χ' : R}

def riemannPairing : LinearMap.BilinForm R (Fin (g + g) → R) := toBilin' (riemannForm R g)

theorem riemannPairing_apply (x y : Fin (g + g) → R) : riemannPairing x y = x ⬝ᵥ riemannForm R g *ᵥ y :=
  toBilin'_apply' _ _ _

@[simp] theorem riemannPairing_self (x : Fin (g + g) → R) : riemannPairing x x = 0 := by
  rw [riemannPairing_apply, riemannForm, reindex_apply, submatrix_mulVec_equiv, dotProduct_comp_equiv_symm,
    fromBlocks_mulVec]
  simp [dotProduct, neg_mulVec, mul_comm]

theorem riemannPairing_swap (x y : Fin (g + g) → R) : riemannPairing y x = -riemannPairing x y :=
  (LinearMap.IsAlt.neg (B := riemannPairing (g := g) (R := R)) riemannPairing_self x y).symm

theorem exists_riemannPairing_eq (b : Fin (g + g)) : ∃ d : Fin (g + g) → R, ∀ x, riemannPairing x d = x b :=
  ⟨riemannForm R g *ᵥ -Pi.single b 1, fun x => by
    rw [riemannPairing_apply, mulVec_mulVec, riemannForm_mul_riemannForm, neg_mulVec_neg, one_mulVec,
      dotProduct_single_one]⟩

theorem hasMultiplier_iff :
    HasMultiplier u χ ↔ ∀ x y, riemannPairing (u *ᵥ x) (u *ᵥ y) = χ * riemannPairing x y := by
  rw [HasMultiplier, ← toBilin'.injective.eq_iff, ← toBilin'_comp, map_smul, LinearMap.ext_iff₂]
  rfl

namespace HasMultiplier

protected theorem one : HasMultiplier (1 : Mat (g + g) R) 1 := by simp [HasMultiplier]

protected theorem mul (h : HasMultiplier u χ) (h' : HasMultiplier u' χ') : HasMultiplier (u * u') (χ * χ') := by
  rw [hasMultiplier_iff] at *
  simp only [← mulVec_mulVec, h, h', mul_assoc, implies_true]

protected theorem smul (h : HasMultiplier u χ) (a : R) : HasMultiplier (a • u) (a ^ 2 * χ) := by
  rw [hasMultiplier_iff] at *
  simp [smul_mulVec, h, mul_assoc, sq]

protected theorem map (h : HasMultiplier u χ) (f : R →+* R') : HasMultiplier (u.map f) (f χ) := by
  rw [HasMultiplier, ← map_riemannForm f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h]
  ext; simp

protected theorem isUnit (h : HasMultiplier u χ) (hχ : IsUnit χ) : IsUnit u := by
  obtain ⟨χ', e⟩ := hχ.exists_right_inv
  refine .of_mul_eq_one_right (-χ' • riemannForm R g * (uᵀ * riemannForm R g)) ?_
  rw [mul_assoc, h]
  simp [riemannForm_mul_riemannForm, smul_smul, e]

protected theorem inv (h : HasMultiplier u χ) (e : χ' * χ = 1) : HasMultiplier u⁻¹ χ' := by
  have unit := (isUnit_iff_isUnit_det _).1 (h.isUnit (.of_mul_eq_one_right _ e))
  refine hasMultiplier_iff.2 fun x y => ?_
  have := hasMultiplier_iff.1 h (u⁻¹ *ᵥ x) (u⁻¹ *ᵥ y)
  simp only [mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec] at this
  rw [this, ← mul_assoc, e, one_mul]

end HasMultiplier

section transvection
variable (v x : Fin (g + g) → R) (a b : R)

theorem vecMulVec_mul_riemannForm_mulVec :
    (vecMulVec v v * riemannForm R g) *ᵥ x = riemannPairing v x • v := by
  simp [← mulVec_mulVec, vecMulVec_mulVec, riemannPairing_apply]

theorem symplecticTransvection_mulVec :
    symplecticTransvection v a *ᵥ x = x + (a * riemannPairing v x) • v := by
  rw [symplecticTransvection, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mul_riemannForm_mulVec, smul_smul]

@[simp] theorem symplecticTransvection_zero : symplecticTransvection v 0 = 1 := by
  simp [symplecticTransvection]

theorem symplecticTransvection_mul :
    symplecticTransvection v a * symplecticTransvection v b = symplecticTransvection v (a + b) := by
  refine mulVec_injective (funext fun x => ?_)
  simp only [← mulVec_mulVec, symplecticTransvection_mulVec, map_add, map_smul, riemannPairing_self, smul_zero]
  module

theorem symplecticTransvection_pow (n : ℕ) :
    symplecticTransvection v a ^ n = symplecticTransvection v (n * a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, symplecticTransvection_mul, Nat.cast_succ, add_one_mul]

theorem map_symplecticTransvection (f : R →+* R') :
    (symplecticTransvection v a).map f = symplecticTransvection (f ∘ v) (f a) := by
  rw [symplecticTransvection, symplecticTransvection, ← map_riemannForm f]
  ext
  simp [mul_apply, vecMulVec_apply, one_apply]

theorem hasMultiplier_symplecticTransvection : HasMultiplier (symplecticTransvection v a) 1 :=
  hasMultiplier_iff.2 fun x y => by
    simp [symplecticTransvection_mulVec, riemannPairing_swap v x]
    ring

end transvection

namespace Symplectic

variable (g R) in
def transvections : Set (Mat (g + g) R) := {t | ∃ v a, symplecticTransvection v a = t}

theorem hasMultiplier_of_mem_pow {k : ℕ} (h : u ∈ transvections g R ^ k) : HasMultiplier u 1 := by
  induction k generalizing u with
  | zero => exact Set.mem_one.1 h ▸ .one
  | succ k ih =>
    obtain ⟨t, ht, _, ⟨v, a, rfl⟩, rfl⟩ := pow_succ (transvections g R) k ▸ h
    simpa using (ih ht).mul (hasMultiplier_symplecticTransvection v a)

theorem exists_transvection {x y : Fin (g + g) → R} (h : IsUnit (riemannPairing y x)) :
    ∃ t ∈ transvections g R, t *ᵥ x = y ∧ ∀ w, riemannPairing w x = riemannPairing w y → t *ᵥ w = w := by
  obtain ⟨a, ha⟩ := h.exists_left_inv
  refine ⟨_, ⟨y - x, a, rfl⟩, by simp [symplecticTransvection_mulVec, ha], fun w hw => ?_⟩
  simp [symplecticTransvection_mulVec, riemannPairing_swap w x, riemannPairing_swap w y, hw]

variable [IsLocalRing R]

theorem isUnit_add {a b : R} (ha : ¬IsUnit a) (hb : IsUnit b) : IsUnit (a + b) :=
  (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := -a) (by simpa)).resolve_left (by simpa)

theorem exists_transvections {x y d d' : Fin (g + g) → R} (hx : IsUnit (riemannPairing x d))
    (hy : IsUnit (riemannPairing y d')) : ∃ t ∈ transvections g R ^ 2, t *ᵥ x = y ∧ ∀ w,
      riemannPairing w x = riemannPairing w y → riemannPairing w d = 0 → riemannPairing w d' = 0 → t *ᵥ w = w := by
  rw [sq]
  by_cases h : IsUnit (riemannPairing y x)
  · obtain ⟨t, ht, e, fixes⟩ := exists_transvection h
    exact ⟨t, ⟨t, ht, 1, ⟨0, 0, by simp⟩, mul_one t⟩, e, fun w hw _ _ => fixes w hw⟩
  obtain ⟨z, hxz, hyz, hz⟩ : ∃ z, IsUnit (riemannPairing x z) ∧ IsUnit (riemannPairing y z) ∧
      ∀ w, riemannPairing w d = 0 → riemannPairing w d' = 0 → riemannPairing w z = 0 := by
    by_cases h₁ : IsUnit (riemannPairing y d)
    · exact ⟨d, hx, h₁, fun _ h _ => h⟩
    by_cases h₂ : IsUnit (riemannPairing x d')
    · exact ⟨d', h₂, hy, fun _ _ h => h⟩
    exact ⟨d + d', by simpa [add_comm] using isUnit_add h₂ hx, by simpa using isUnit_add h₁ hy, by simp +contextual⟩
  obtain ⟨t, ht, e, fixes⟩ := exists_transvection (x := x) (y := x + z) (by simpa [riemannPairing_swap x z])
  obtain ⟨t', ht', e', fixes'⟩ := exists_transvection (x := x + z) (y := y) (by simpa using isUnit_add h hyz)
  refine ⟨t' * t, Set.mul_mem_mul ht' ht, by rw [← mulVec_mulVec, e, e'], fun w hw hd hd' => ?_⟩
  rw [← mulVec_mulVec, fixes w (by simp [hz w hd hd']), fixes' w (by simp [hz w hd hd', hw])]

theorem exists_mem_transvections_pow (hu : HasMultiplier u 1) (F : Finset (Fin (g + g))) :
    ∃ t ∈ transvections g R ^ (2 * F.card), ∀ b ∈ F, t *ᵥ Pi.single b 1 = u *ᵥ Pi.single b 1 := by
  induction F using Finset.induction with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert b F hb ih =>
    obtain ⟨t, ht, agree⟩ := ih
    obtain ⟨d, hd⟩ := exists_riemannPairing_eq (R := R) b
    have kt := hasMultiplier_iff.1 (hasMultiplier_of_mem_pow ht)
    have ku := hasMultiplier_iff.1 hu
    obtain ⟨s, hs, e, fixes⟩ := exists_transvections (x := t *ᵥ Pi.single b 1) (y := u *ᵥ Pi.single b 1)
      (d := t *ᵥ d) (d' := u *ᵥ d) (by rw [kt, hd]; simp) (by rw [ku, hd]; simp)
    refine ⟨s * t, ?_, Finset.forall_mem_insert _ _ _ |>.2 ⟨by rwa [← mulVec_mulVec], fun c hc => ?_⟩⟩
    · rw [Finset.card_insert_of_notMem hb, mul_add_one, add_comm _ 2, pow_add]
      exact Set.mul_mem_mul hs ht
    have ne : b ≠ c := fun h => hb (h ▸ hc)
    rw [← mulVec_mulVec, fixes _ (by rw [kt, agree c hc, ku]) (by rw [kt, hd]; simp [ne])
      (by rw [agree c hc, ku, hd]; simp [ne]), agree c hc]

end Symplectic

theorem transvectionsGenerate : TransvectionsGenerate := fun g => by
  refine ⟨2 * (Finset.univ : Finset (Fin (g + g))).card, fun R _ _ u hu => ?_⟩
  obtain ⟨t, ht, agree⟩ := Symplectic.exists_mem_transvections_pow hu .univ
  obtain rfl : t = u := ext_of_mulVec_single fun b => agree b (Finset.mem_univ b)
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 ht
  choose v a h using fun x => (f x).2
  exact ⟨v, a, by simp only [h]⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Count
