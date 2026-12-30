import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FrobeniusGaloisGroup
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace AutomorphismDegreeMod

open HE

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem charP_cl : CharP (HE.Cl K) p :=
  charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p

theorem pow_iter {x : HE.Cl K} {M : ℕ} (hx : x ^ (p ^ M) = x) (k r : ℕ) :
    x ^ (p ^ (M * k + r)) = x ^ (p ^ r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show M * (k + 1) + r = M + (M * k + r) by ring, pow_add, pow_mul, hx, ih]

theorem card_zmod : Nat.card (ZMod p) = p := by
  rw [Nat.card_zmod]

def res (M : ℕ) : HE.GK K →*
    (letI := charP_cl (K := K) p; letI := ZMod.algebra (HE.Cl K) p;
      absDegE (ZMod p) (HE.Cl K) M ≃ₐ[ZMod p] absDegE (ZMod p) (HE.Cl K) M) :=
  letI := charP_cl (K := K) p
  letI := ZMod.algebra (HE.Cl K) p
  { toFun := fun g =>
      { toFun := fun x => ⟨g x, by
          have hx := x.2
          rw [absDegE_mem] at hx ⊢
          rw [← map_pow, hx]⟩
        invFun := fun x => ⟨g.symm x, by
          have hx := x.2
          rw [absDegE_mem] at hx ⊢
          rw [← map_pow, hx]⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun x => Subtype.ext (by simp)
        map_mul' := fun x y => Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by simp)
        commutes' := fun c => Subtype.ext (by
          have h := RingHom.ext_zmod ((g : HE.Cl K →+* HE.Cl K).comp (algebraMap (ZMod p) (HE.Cl K)))
            (algebraMap (ZMod p) (HE.Cl K))
          exact congrArg (fun f => f c) h) }
    map_one' := by ext x; rfl
    map_mul' := by intro g h; ext x; rfl }



def autDegreeMod {M : ℕ} (hM : 0 < M) : HE.GK K →* Multiplicative (ZMod M) :=
  letI := charP_cl (K := K) p
  letI := ZMod.algebra (HE.Cl K) p
  (absDegPhiE (ZMod p) (HE.Cl K) hM).symm.toMonoidHom.comp (res p M)

theorem apply_eq_pow_autDegreeMod {M : ℕ} (hM : 0 < M) (g : HE.GK K) {x : HE.Cl K} (hx : x ^ (p ^ M) = x) :
    g x = x ^ (p ^ (Multiplicative.toAdd (autDegreeMod p hM g)).val) := by
  letI := charP_cl (K := K) p
  letI := ZMod.algebra (HE.Cl K) p
  have hxE : x ∈ absDegE (ZMod p) (HE.Cl K) M := by
    rw [absDegE_mem, card_zmod]; exact hx
  have h := (absDegPhiE (ZMod p) (HE.Cl K) hM).apply_symm_apply (res p M g)
  have h2 := congrArg (fun σ => ((σ ⟨x, hxE⟩ : absDegE (ZMod p) (HE.Cl K) M) : HE.Cl K)) h
  rw [absDegPhiE_apply, absDegFr_pow_apply, card_zmod] at h2
  exact h2.symm

theorem autDegreeMod_eq_ofAdd {M : ℕ} (hM : 0 < M) (g : HE.GK K) (j : ℕ)
    (hj : ∀ x : HE.Cl K, x ^ (p ^ M) = x → g x = x ^ (p ^ j)) :
    autDegreeMod p hM g = Multiplicative.ofAdd (j : ZMod M) := by
  letI := charP_cl (K := K) p
  letI := ZMod.algebra (HE.Cl K) p
  have h : res p M g = absDegPhiE (ZMod p) (HE.Cl K) hM (Multiplicative.ofAdd (j : ZMod M)) := by
    ext x
    have hx := x.2
    rw [absDegE_mem, card_zmod] at hx
    rw [absDegPhiE_apply, absDegFr_pow_apply, card_zmod, toAdd_ofAdd, ZMod.val_natCast]
    show g x = _
    rw [hj _ hx]
    have := pow_iter p hx (j / M) (j % M)
    rw [Nat.div_add_mod] at this
    exact this
  show (absDegPhiE (ZMod p) (HE.Cl K) hM).symm (res p M g) = _
  rw [h, MulEquiv.symm_apply_apply]

end AutomorphismDegreeMod
end G
end PadicSections

namespace PadicSections
namespace G
namespace AutomorphismDegreeMod

open HE

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem isOpen_ker_autDegreeMod {M : ℕ} (hM : 0 < M) : IsOpen (((autDegreeMod (K := K) p hM).ker : Subgroup (HE.GK K)) : Set (HE.GK K)) := by
  letI := charP_cl (K := K) p
  letI := ZMod.algebra (HE.Cl K) p
  let S : Set (HE.Cl K) := {x | x ^ (p ^ M) = x}
  have hSE : S = ((absDegE (ZMod p) (HE.Cl K) M : IntermediateField (ZMod p) (HE.Cl K)) : Set (HE.Cl K)) := by
    ext x
    show x ^ (p ^ M) = x ↔ x ∈ absDegE (ZMod p) (HE.Cl K) M
    rw [absDegE_mem, card_zmod]
  haveI : Finite S := by
    rw [hSE]; exact absDegE_finite (ZMod p) (HE.Cl K) hM
  have hI : ∀ x ∈ S, IsIntegral K x := fun x _ => Algebra.IsIntegral.isIntegral x
  haveI := IntermediateField.finiteDimensional_adjoin hI
  refine Subgroup.isOpen_mono ?_ (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin K S))
  intro g hg
  rw [MonoidHom.mem_ker, autDegreeMod_eq_ofAdd p hM g 0]
  · simp
  · intro x hx
    rw [pow_zero, pow_one]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (IntermediateField.subset_adjoin _ _ hx)

theorem inv_eq_pow {y : HE.Cl K} {M : ℕ} (hM : 1 ≤ M) (hy0 : y ≠ 0) (hy : y ^ (p ^ M) = y) :
    y⁻¹ = y ^ (p ^ M - 2) := by
  have hp := (Fact.out : p.Prime).two_le
  have h2 : 2 ≤ p ^ M := le_trans hp (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ M := Nat.pow_le_pow_right (by omega) hM)
  have h1 : y ^ (p ^ M - 2) * y * y = 1 * y := by
    rw [mul_assoc, ← pow_two, ← pow_add, Nat.sub_add_cancel h2, hy, one_mul]
  have h3 : y ^ (p ^ M - 2) * y = 1 := mul_right_cancel₀ hy0 h1
  exact (eq_inv_of_mul_eq_one_left h3).symm

theorem mem_u {y : HE.Cl K} {M : ℕ} (hM : 1 ≤ M) (hy : y ^ (p ^ M) = y) (u : ValuationSubring (HE.Cl K)) :
    y ∈ u ∧ y⁻¹ ∈ u := by
  by_cases hy0 : y = 0
  · subst hy0; simp
  have hi := inv_eq_pow p hM hy0 hy
  have hyi : y = y⁻¹ ^ (p ^ M - 2) := by
    rw [inv_pow, ← hi, inv_inv]
  rcases u.mem_or_inv_mem y with h | h
  · exact ⟨h, hi ▸ u.pow_mem h _⟩
  · exact ⟨hyi ▸ u.pow_mem h _, h⟩

theorem eq_of_val_lt {y : HE.Cl K} {M : ℕ} (hM : 1 ≤ M) (hy : y ^ (p ^ M) = y)
    (u : ValuationSubring (HE.Cl K)) (hv : u.valuation y < 1) : y = 0 := by
  by_contra hy0
  obtain ⟨h1, h2⟩ := mem_u p hM hy u
  have hle : u.valuation y⁻¹ ≤ 1 := (u.valuation_le_one_iff _).2 h2
  have : u.valuation (y * y⁻¹) < 1 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hle) hv
  rw [mul_inv_cancel₀ hy0, Valuation.map_one] at this
  exact lt_irrefl _ this

theorem fr_apply {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} {d : ℕ} (hFr : HE.Fr p g u d)
    {M : ℕ} (hM : 1 ≤ M) {x : HE.Cl K} (hx : x ^ (p ^ M) = x) : g x = x ^ (p ^ d) := by
  letI := charP_cl (K := K) p
  obtain ⟨-, -, hv⟩ := hFr
  have hz : (g x - x ^ (p ^ d)) ^ (p ^ M) = g x - x ^ (p ^ d) := by
    rw [sub_pow_char_pow, ← map_pow, hx, ← pow_mul, mul_comm, pow_mul, hx]
  exact sub_eq_zero.1 (eq_of_val_lt p hM hz u (hv x (mem_u p hM hx u).1))

end AutomorphismDegreeMod
end G
end PadicSections

end
