module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Grading
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.ReductionAndIntegrality

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

def ThetaSymmetry.typeKey {M : ℕ} (Γ : ThetaSymmetry g M) : Equiv.Perm (Characteristic g M) ×
    (Characteristic g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2) :=
  (Γ.perm, fun a => (Γ.exponent a : ZMod (8 * M ^ 2)), (Γ.gradientExponent : ZMod (8 * M ^ 2)),
    (Γ.volumeExponent : ZMod (8 * M ^ 2)))

private theorem levelRoot_ne_zero' (M : ℕ) : levelRoot M ≠ 0 := exp_ne_zero _

private theorem levelRoot_pow_eq_one {M : ℕ} (hM : 0 < M) : levelRoot M ^ (8 * M ^ 2) = 1 := by
  have hN : ((8 * M ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 8 * M ^ 2 ≠ 0)
  rw [levelRoot, ← Complex.exp_nat_mul]
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem levelRoot_pow_congr {M : ℕ} (hM : 0 < M) {n m : ℕ}
    (h : (n : ZMod (8 * M ^ 2)) = m) : levelRoot M ^ n = levelRoot M ^ m := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← Nat.div_add_mod n (8 * M ^ 2), ← Nat.div_add_mod m (8 * M ^ 2), pow_add, pow_add,
    pow_mul (levelRoot M) (8 * M ^ 2), pow_mul (levelRoot M) (8 * M ^ 2), levelRoot_pow_eq_one hM, one_pow, one_pow, h]

private theorem eq_of_levelRoot_pow_smul_eq {M n : ℕ} {F G : BaseRing g}
    (h : levelRoot M ^ n • F = levelRoot M ^ n • G) : F = G := by
  have hc : levelRoot M ^ n ≠ 0 := pow_ne_zero n (levelRoot_ne_zero' M)
  have h' := congrArg (fun H : BaseRing g => (levelRoot M ^ n)⁻¹ • H) h
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h'

private theorem pullback_thetaNull_eq {M : ℕ} (hM : 0 < M) {Γ Γ' : ThetaSymmetry g M}
    (h : Γ.typeKey = Γ'.typeKey) (b : Characteristic g M) :
    Γ.pullback (thetaNull M b) = Γ'.pullback (thetaNull M b) := by
  have hperm : Γ.perm = Γ'.perm := congrArg Prod.fst h
  have hexp : ∀ a, (Γ.exponent a : ZMod (8 * M ^ 2)) = Γ'.exponent a := fun a =>
    congrFun (congrArg (fun k => k.2.1) h) a
  set a := Γ.perm.symm b
  have h1 := Γ.thetaNull_eq a
  have h2 := Γ'.thetaNull_eq a
  have hb : Γ.perm a = b := Γ.perm.apply_symm_apply b
  have hb' : Γ'.perm a = b := hperm ▸ hb
  rw [hb] at h1
  rw [hb', ← levelRoot_pow_congr hM (hexp a)] at h2
  exact eq_of_levelRoot_pow_smul_eq (h1.symm.trans h2)

private theorem pullback_gradientForm_eq {M : ℕ} (hM : 0 < M) {Γ Γ' : ThetaSymmetry g M}
    (h : Γ.typeKey = Γ'.typeKey) (E : Fin g → Characteristic g M) :
    Γ.pullback (gradientForm M E) = Γ'.pullback (gradientForm M E) := by
  have hperm : Γ.perm = Γ'.perm := congrArg Prod.fst h
  have hexp : ∀ a, (Γ.exponent a : ZMod (8 * M ^ 2)) = Γ'.exponent a := fun a =>
    congrFun (congrArg (fun k => k.2.1) h) a
  have hgrad : (Γ.gradientExponent : ZMod (8 * M ^ 2)) = Γ'.gradientExponent := congrArg (fun k => k.2.2.1) h
  set E' := Γ.perm.symm ∘ E
  have h1 := Γ.gradientForm_eq E'
  have h2 := Γ'.gradientForm_eq E'
  have hb : Γ.perm ∘ E' = E := funext fun j => Γ.perm.apply_symm_apply (E j)
  have hb' : Γ'.perm ∘ E' = E := hperm ▸ hb
  have hsum : ((Γ.gradientExponent + ∑ i, Γ.exponent (E' i) : ℕ) : ZMod (8 * M ^ 2)) =
      ((Γ'.gradientExponent + ∑ i, Γ'.exponent (E' i) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rw [hgrad]
    simp only [hexp]
  rw [hb] at h1
  rw [hb', ← levelRoot_pow_congr hM hsum] at h2
  exact eq_of_levelRoot_pow_smul_eq (h1.symm.trans h2)

theorem ThetaSymmetry.pullback_eq_of_typeKey_eq {M : ℕ} (hM : 0 < M) {Γ Γ' : ThetaSymmetry g M}
    (h : Γ.typeKey = Γ'.typeKey) {F : BaseRing g} (hF : F ∈ modularRing g M) : Γ.pullback F = Γ'.pullback F := by
  have hvol : (Γ.volumeExponent : ZMod (8 * M ^ 2)) = Γ'.volumeExponent := congrArg (fun k => k.2.2.2) h
  refine modularRing_induction (p := fun F => Γ.pullback F = Γ'.pullback F) ?_ ?_ ?_ ?_ ?_ ?_ ?_ F hF
  · rw [AlgHom.commutes, AlgHom.commutes]
  · intro q
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (BaseRing g), AlgHom.commutes, AlgHom.commutes]
  · exact pullback_thetaNull_eq hM h
  · exact pullback_gradientForm_eq hM h
  · intro F G _ _ hF hG
    simp only [map_add, hF, hG]
  · intro F G _ _ hF hG
    simp only [map_mul, hF, hG]
  · intro F _ hF f i
    set v := Function.update (fun s => thetaNull M (f s)) i F
    have hv : (fun s => Γ.pullback (v s)) = fun s => Γ'.pullback (v s) := by
      funext s
      rcases eq_or_ne s i with rfl | hs
      · simp only [v, Function.update_self, hF]
      · simp only [v, Function.update_of_ne hs]
        exact pullback_thetaNull_eq hM h (f s)
    have h1 := Γ.modularJacobian_pullback v
    have h2 := Γ'.modularJacobian_pullback v
    rw [hv, h2, levelRoot_pow_congr hM hvol] at h1
    exact eq_of_levelRoot_pow_smul_eq h1.symm

end AbcNumberFields.ThetaHeights
