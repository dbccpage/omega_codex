import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1UpperBound.CocycleClasses
import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.FiniteLevelDualLattice
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open ArtinSoluble.P PadicHodge
open scoped Classical

namespace ArtinGaloisProofs.TorsionH1UpperBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def iota (k j : ℕ) : ZMod (p ^ j) →+ ZMod (p ^ (k + j)) :=
  ZMod.lift (p ^ j) ⟨(AddMonoidHom.mulLeft ((p : ZMod (p ^ (k + j))) ^ k)).comp (Int.castAddHom _), by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom, AddMonoidHom.coe_mulLeft,
      Nat.cast_pow, Int.cast_pow, Int.cast_natCast]
    rw [← pow_add, ← Nat.cast_pow, ZMod.natCast_self]⟩

theorem iota_natCast (k j n : ℕ) : iota (p := p) k j (n : ZMod (p ^ j)) = (p : ZMod (p ^ (k + j))) ^ k * n := by
  have := ZMod.lift_coe (p ^ j) ⟨(AddMonoidHom.mulLeft ((p : ZMod (p ^ (k + j))) ^ k)).comp (Int.castAddHom _), by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom, AddMonoidHom.coe_mulLeft,
      Nat.cast_pow, Int.cast_pow, Int.cast_natCast]
    rw [← pow_add, ← Nat.cast_pow, ZMod.natCast_self]⟩ (n : ℤ)
  simpa [iota] using this

theorem iota_inj (k j : ℕ) : Function.Injective (iota (p := p) k j) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← ZMod.natCast_zmod_val x, iota_natCast, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    pow_add] at hx
  rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : p.Prime).pos k) hx

abbrev rc (k j : ℕ) : ZMod (p ^ (k + j)) →+* ZMod (p ^ k) := ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k j)) _

theorem rc_natCast (k j n : ℕ) : rc (p := p) k j (n : ZMod (p ^ (k + j))) = n := map_natCast _ n

theorem exists_iota {k j : ℕ} {y : ZMod (p ^ (k + j))} (hy : rc k j y = 0) : ∃ x, iota k j x = y := by
  rw [← ZMod.natCast_zmod_val y, rc_natCast, ZMod.natCast_eq_zero_iff] at hy
  obtain ⟨t, ht⟩ := hy
  refine ⟨(t : ZMod (p ^ j)), ?_⟩
  rw [iota_natCast, ← ZMod.natCast_zmod_val y, ht, Nat.cast_mul, Nat.cast_pow]

theorem rc_iota (k j : ℕ) (x : ZMod (p ^ j)) : rc k j (iota k j x) = 0 := by
  rw [← ZMod.natCast_zmod_val x, iota_natCast, map_mul, map_pow, map_natCast, ← Nat.cast_pow,
    ZMod.natCast_self, zero_mul]

theorem rc_toZModPow (k j : ℕ) (r : ℤ_[p]) : rc k j (PadicInt.toZModPow (k + j) r) = PadicInt.toZModPow k r := by
  have := congrArg (fun f : ℤ_[p] →+* ZMod (p ^ k) => f r) (PadicInt.zmod_cast_comp_toZModPow k (k + j) (Nat.le_add_right k j))
  simpa using this

theorem iota_mul (k j : ℕ) (r : ℤ_[p]) (x : ZMod (p ^ j)) :
    iota k j (PadicInt.toZModPow j r * x) = PadicInt.toZModPow (k + j) r * iota k j x := by
  have e : PadicInt.toZModPow j r = ((PadicInt.toZModPow (k + j) r).val : ZMod (p ^ j)) := by
    have := congrArg (fun f : ℤ_[p] →+* ZMod (p ^ j) => f r)
      (PadicInt.zmod_cast_comp_toZModPow j (k + j) (Nat.le_add_left j k))
    simp only [RingHom.coe_comp, Function.comp_apply] at this
    rw [← this, ZMod.castHom_apply, ← ZMod.natCast_val]
  rw [e, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, iota_natCast, iota_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow (k + j) r)]
  push_cast; ring

variable {H : Subgroup (Γ p)} {m : ℕ} {R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]}

def zmodPowInclusionVec (k j : ℕ) (x : Fin m → ZMod (p ^ j)) : Fin m → ZMod (p ^ (k + j)) := fun i => iota k j (x i)

theorem zmodPowInclusionVec_injective (k j : ℕ) : Function.Injective (zmodPowInclusionVec (p := p) (m := m) k j) := fun x y h =>
  funext fun i => iota_inj k j (congrFun h i)

theorem zmodPowInclusionVec_add (k j : ℕ) (x y : Fin m → ZMod (p ^ j)) : zmodPowInclusionVec k j (x + y) = zmodPowInclusionVec k j x + zmodPowInclusionVec k j y :=
  funext fun i => by simp [zmodPowInclusionVec]

theorem zmodPowInclusionVec_sub (k j : ℕ) (x y : Fin m → ZMod (p ^ j)) : zmodPowInclusionVec k j (x - y) = zmodPowInclusionVec k j x - zmodPowInclusionVec k j y :=
  funext fun i => by simp [zmodPowInclusionVec]

theorem modPrimePowAction_zmodPowInclusionVec (k j : ℕ) (g : Γ p) (x : Fin m → ZMod (p ^ j)) :
    ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (k + j) H R g (zmodPowInclusionVec k j x) = zmodPowInclusionVec k j (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p j H R g x) := by
  unfold ArtinGalois.TateEulerIntegralRep.modPrimePowAction
  by_cases hg : g ∈ H
  · simp only [if_pos hg]
    funext i
    simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      zmodPowInclusionVec, map_sum, iota_mul]
  · simp [if_neg hg]

theorem redL_add (k j : ℕ) (x y : Fin m → ZMod (p ^ (k + j))) : redL k j (x + y) = redL k j x + redL k j y :=
  funext fun i => show rc k j (x i + y i) = rc k j (x i) + rc k j (y i) from map_add _ _ _

theorem redL_sub (k j : ℕ) (x y : Fin m → ZMod (p ^ (k + j))) : redL k j (x - y) = redL k j x - redL k j y :=
  funext fun i => show rc k j (x i - y i) = rc k j (x i) - rc k j (y i) from map_sub _ _ _

theorem reduction_modPrimePowAction (k j : ℕ) (g : Γ p) (y : Fin m → ZMod (p ^ (k + j))) :
    redL k j (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (k + j) H R g y) = ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R g (redL k j y) := by
  unfold ArtinGalois.TateEulerIntegralRep.modPrimePowAction
  by_cases hg : g ∈ H
  · simp only [if_pos hg]
    funext i
    simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      redL, map_sum, map_mul]
    congr 1; funext l; rw [← rc_toZModPow k j]
  · simp [if_neg hg]

theorem redL_surj (k j : ℕ) : Function.Surjective (redL (p := p) (m := m) k j) := by
  intro y
  refine ⟨fun i => Function.surjInv (ZMod.ringHom_surjective (rc (p := p) k j)) (y i), funext fun i => ?_⟩
  exact Function.surjInv_eq (ZMod.ringHom_surjective (rc (p := p) k j)) (y i)

theorem redL_eq_zero {k j : ℕ} {y : Fin m → ZMod (p ^ (k + j))} (h : redL k j y = 0) : ∃ x, zmodPowInclusionVec k j x = y := by
  choose x hx using fun i => exists_iota (p := p) (k := k) (j := j) (y := y i) (congrFun h i)
  exact ⟨x, funext hx⟩

theorem reduction_zmodPowInclusionVec (k j : ℕ) (x : Fin m → ZMod (p ^ j)) : redL k j (zmodPowInclusionVec k j x) = 0 :=
  funext fun i => rc_iota k j (x i)

end
end ArtinGaloisProofs.TorsionH1UpperBound
