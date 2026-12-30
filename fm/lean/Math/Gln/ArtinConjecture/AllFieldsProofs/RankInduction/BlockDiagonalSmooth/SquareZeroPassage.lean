import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockDiagonalSmooth.Continuity
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalBlockReduction.SquareZeroExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BlockDiagonalPoints.Step
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Smo IsLocalRing ArtinAllFieldsProofs.LocalBlockTriangular.Ext ArtinSoluble.CA

variable {A U D : Type} [CommRing A] [CommRing U] [CommRing D] {n : ℕ}
  {π : PS n A →+* U} {φU : U →+* D} {c : D} {l : PS n A → D} {hl : Fn (φU.comp π) (RingHom.ker π) l}

def scale {R : Type} [CommRing R] (d : R) : DualNumber R →+* DualNumber R where
  toFun z := TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (d * z.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp <;> ring

variable (c hl) in
def σ (d : PS n A) {c' : D} (h : c' = c * φU (π d)) : SquareZeroExtensionRing c hl →+* SquareZeroExtensionRing c' hl :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (scale d)) fun z hz => Ideal.Quotient.eq_zero_iff_mem.2 ⟨by simpa [scale] using hz.1, by
    simp only [scale, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, add_zero, map_mul, h]
    linear_combination φU (π d) * hz.2⟩

variable {d : PS n A} {c' : D} {h : c' = c * φU (π d)}

theorem σ_ι (x : PS n A) : σ c hl d h (ι c hl x) = ι c' hl x := by
  show Ideal.Quotient.mk _ (scale d (TrivSqZeroExt.inl x)) = _
  rw [ι_apply]; congr 1; ext <;> simp [scale]
theorem σ_κ (z : PS n A) : σ c hl d h (κ c hl z) = κ c' hl (d * z) := by
  show Ideal.Quotient.mk _ (scale d (TrivSqZeroExt.inr z)) = _
  rw [κ]; congr 1; ext <;> simp [scale]
theorem ρ_σ (e : SquareZeroExtensionRing c hl) : ρ c' hl (σ c hl d h e) = ρ c hl e := by
  obtain ⟨x, z, rfl⟩ := decomp e
  rw [map_add, σ_ι, σ_κ, map_add, map_add, ρ_ι, ρ_ι, ρ_κ, ρ_κ]

theorem mul_κ (e : SquareZeroExtensionRing c hl) (z : PS n A) : ∃ x, π x = ρ c hl e ∧ e * κ c hl z = κ c hl (x * z) := by
  obtain ⟨x, y, rfl⟩ := decomp e
  refine ⟨x, by rw [map_add, ρ_ι, ρ_κ, add_zero], ?_⟩
  rw [add_mul, ι_mul_κ, κ_mul_κ, add_zero]

theorem ρ_surj (sπ : Function.Surjective π) : Function.Surjective (ρ c hl) := fun y =>
  let ⟨x, hx⟩ := sπ y; ⟨ι c hl x, by rw [ρ_ι, hx]⟩

variable (sφ : Function.Surjective φU) (sπ : Function.Surjective π)
include sφ sπ

theorem inj [IsDomain D] {w : SquareZeroExtensionRing c hl} (hw : φU (ρ c hl w) ≠ 0) (e : SquareZeroExtensionRing c hl) (he : ρ c hl e = 0) (h0 : w * e = 0) : e = 0 := by
  obtain ⟨z, rfl⟩ := ker_ρ he sφ sπ
  obtain ⟨x, hx, hw'⟩ := mul_κ w z
  rw [hw', κ_eq_zero, map_mul, map_mul, hx] at h0
  exact κ_eq_zero.2 ((mul_eq_zero.1 h0).resolve_left hw)

theorem cancel [IsDomain D] {w : SquareZeroExtensionRing c hl} (hw : φU (ρ c hl w) ≠ 0) {e e' : SquareZeroExtensionRing c hl} (h1 : ρ c hl e = ρ c hl e')
    (h2 : w * e = w * e') : e = e' :=
  sub_eq_zero.1 (inj sφ sπ hw _ (by rw [map_sub, h1, sub_self]) (by rw [mul_sub, h2, sub_self]))

theorem div {w a : SquareZeroExtensionRing c hl} {y : U} (hy : ρ c hl w * y = ρ c hl a) (hd : φU (ρ c hl w) ∣ φU (π d)) :
    ∃ Y, ρ c' hl Y = y ∧ σ c hl d h w * Y = σ c hl d h a := by
  obtain ⟨x, rfl⟩ := sπ y
  obtain ⟨z, hz⟩ := ker_ρ (e := a - w * ι c hl x) (by rw [map_sub, map_mul, ρ_ι, hy, sub_self]) sφ sπ
  obtain ⟨q, hq⟩ := hd
  obtain ⟨x', hx'⟩ := (sφ.comp sπ) (q * φU (π z))
  simp only [Function.comp_apply] at hx'
  refine ⟨ι c' hl x + κ c' hl x', by rw [map_add, ρ_ι, ρ_κ, add_zero], ?_⟩
  rw [sub_eq_iff_eq_add] at hz
  rw [hz, map_add, map_mul, σ_κ, σ_ι, mul_add, add_comm]
  congr 1
  obtain ⟨xw, hxw, e⟩ := mul_κ (σ c hl d h w) x'
  rw [e, κ_eq_iff, map_mul, map_mul, hxw, ρ_σ, hx', map_mul, map_mul, hq]
  ring

theorem one_of_pow [IsDomain D] {e : SquareZeroExtensionRing c hl} (h1 : ρ c hl e = 1) {m : ℕ} (hm : e ^ m = 1) (m0 : (m : D) ≠ 0) : e = 1 := by
  obtain ⟨z, hz⟩ := ker_ρ (e := e - 1) (by rw [map_sub, h1, map_one, sub_self]) sφ sπ
  rw [sub_eq_iff_eq_add'] at hz
  have pw (k : ℕ) : (1 + κ c hl z) ^ k = 1 + κ c hl ((k : PS n A) * z) := by
    induction k with
    | zero => simp [κ_zero]
    | succ k ih =>
      rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, κ_mul_κ, add_zero, add_assoc, ← κ_add]
      push_cast; ring_nf
  rw [hz, pw, add_eq_left, κ_eq_zero, map_mul, map_mul, map_natCast, map_natCast] at hm
  rw [hz, add_eq_left.2 (κ_eq_zero.2 ((mul_eq_zero.1 hm).resolve_left m0))]

end ArtinAllFieldsProofs.BlockDiagonalPoints.Step
