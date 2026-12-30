import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction

noncomputable section

open Classical

namespace PadicSections.G.DivisorFieldPrimeToPDescent

open PadicSections.G.ThetaVarieties

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem divisorFieldOfDefinition_zero (hJ5 : J5) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) : C.fl 0 = ⊥ :=
  ((hJ5 p K k Ω hp hU C hC ⊥ 0 0 (B.DegreeZeroDivisors Ω C.F).zero_mem (B.DegreeZeroDivisors Ω C.F).zero_mem).2.1 0
    (B.Prin Ω C.F).zero_mem).2

theorem divisorFieldOfDefinition_sub_le (hJ5 : J5) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) {X Y : C.Dv}
    (hX : X ∈ B.DegreeZeroDivisors Ω C.F) (hY : Y ∈ B.DegreeZeroDivisors Ω C.F) : C.fl (X - Y) ≤ C.fl X ⊔ C.fl Y :=
  (hJ5 p K k Ω hp hU C hC ⊥ X Y hX hY).2.2.2.2.2.1

theorem divisorFieldOfDefinition_neg_le (hJ5 : J5) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) {X : C.Dv}
    (hX : X ∈ B.DegreeZeroDivisors Ω C.F) : C.fl (-X) ≤ C.fl X := by
  have h := divisorFieldOfDefinition_sub_le hJ5 hp hU C hC (B.DegreeZeroDivisors Ω C.F).zero_mem hX
  rw [zero_sub, divisorFieldOfDefinition_zero hJ5 hp hU C hC, bot_sup_eq] at h
  exact h

theorem divisorFieldOfDefinition_add_le (hJ5 : J5) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) {X Y : C.Dv}
    (hX : X ∈ B.DegreeZeroDivisors Ω C.F) (hY : Y ∈ B.DegreeZeroDivisors Ω C.F) : C.fl (X + Y) ≤ C.fl X ⊔ C.fl Y := by
  have h := divisorFieldOfDefinition_sub_le hJ5 hp hU C hC hX ((B.DegreeZeroDivisors Ω C.F).neg_mem hY)
  rw [sub_neg_eq_add] at h
  exact h.trans (sup_le_sup_left (divisorFieldOfDefinition_neg_le hJ5 hp hU C hC hY) _)

theorem divisorFieldOfDefinition_zsmul_le (hJ5 : J5) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) {X : C.Dv}
    (hX : X ∈ B.DegreeZeroDivisors Ω C.F) (z : ℤ) : C.fl (z • X) ≤ C.fl X := by
  induction z using Int.induction_on with
  | zero => rw [zero_smul, divisorFieldOfDefinition_zero hJ5 hp hU C hC]; exact bot_le
  | succ n ih =>
    rw [add_smul, one_smul]
    exact (divisorFieldOfDefinition_add_le hJ5 hp hU C hC ((B.DegreeZeroDivisors Ω C.F).zsmul_mem hX _) hX).trans (sup_le ih le_rfl)
  | pred n ih =>
    rw [sub_smul, one_smul]
    exact (divisorFieldOfDefinition_sub_le hJ5 hp hU C hC ((B.DegreeZeroDivisors Ω C.F).zsmul_mem hX _) hX).trans (sup_le ih le_rfl)

theorem fl_prime_pow_smul_le (hJ5 : J5) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) {X : C.Dv}
    (hX : X ∈ B.DegreeZeroDivisors Ω C.F) (e : ℕ) :
    ∀ L : IntermediateField K Ω, (∀ a ∈ C.fl X, a ^ p ^ e ∈ L) → C.fl ((p ^ e : ℕ) • X) ≤ L := by
  have : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  haveI : ExpChar Ω p := ExpChar.prime hp
  induction e with
  | zero =>
    intro L hL a ha
    simp only [pow_zero, one_smul] at ha
    simpa using hL a ha
  | succ e ih =>
    intro L hL
    let L2 : IntermediateField K Ω :=
      (L.toSubfield.comap (frobenius Ω p)).toIntermediateField (fun c => by
          show frobenius Ω p (algebraMap K Ω c) ∈ L
          rw [frobenius_def, ← map_pow]
          exact L.algebraMap_mem _)
    have hL2 : ∀ a : Ω, a ∈ L2 ↔ a ^ p ∈ L := fun a => by
      show frobenius Ω p a ∈ L ↔ _
      rw [frobenius_def]
    have h2 : C.fl ((p ^ e : ℕ) • X) ≤ L2 := ih L2 (fun a ha => by
      rw [hL2, ← pow_mul, ← pow_succ]
      exact hL a ha)
    have h3 := (hJ5 p K k Ω hp hU C hC L ((p ^ e : ℕ) • X) 0 ((B.DegreeZeroDivisors Ω C.F).nsmul_mem hX _)
      (B.DegreeZeroDivisors Ω C.F).zero_mem).2.2.2.2.2.2 (fun b hb => by
        exact (hL2 b).1 (h2 hb))
    rw [smul_smul, ← pow_succ'] at h3
    exact h3

theorem fl_le_of_not_dvd_of_pow_mem (hJ5 : J5) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) {X : C.Dv}
    (hX : X ∈ B.DegreeZeroDivisors Ω C.F) (L : IntermediateField K Ω) (e n : ℕ) (hrad : ∀ a ∈ C.fl X, a ^ p ^ e ∈ L)
    (hn : ¬ p ∣ n) (hnX : C.fl (n • X) ≤ L) : C.fl X ≤ L := by
  have h1 := fl_prime_pow_smul_le hJ5 hp hU C hC hX e L hrad
  have hcop : Nat.Coprime (p ^ e) n := Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
  have hb := Nat.gcd_eq_gcd_ab (p ^ e) n
  rw [hcop.gcd_eq_one, Nat.cast_one] at hb
  have hXe : X = (Nat.gcdA (p ^ e) n) • (((p ^ e : ℕ) : ℤ) • X) + (Nat.gcdB (p ^ e) n) • ((n : ℤ) • X) := by
    rw [smul_smul, smul_smul, ← add_smul, mul_comm (Nat.gcdA (p ^ e) n), mul_comm (Nat.gcdB (p ^ e) n), ← hb,
      one_smul]
  rw [hXe]
  refine (divisorFieldOfDefinition_add_le hJ5 hp hU C hC ((B.DegreeZeroDivisors Ω C.F).zsmul_mem ((B.DegreeZeroDivisors Ω C.F).zsmul_mem hX _) _)
    ((B.DegreeZeroDivisors Ω C.F).zsmul_mem ((B.DegreeZeroDivisors Ω C.F).zsmul_mem hX _) _)).trans (sup_le ?_ ?_)
  · refine (divisorFieldOfDefinition_zsmul_le hJ5 hp hU C hC ((B.DegreeZeroDivisors Ω C.F).zsmul_mem hX _) _).trans ?_
    rw [natCast_zsmul]
    exact h1
  · refine (divisorFieldOfDefinition_zsmul_le hJ5 hp hU C hC ((B.DegreeZeroDivisors Ω C.F).zsmul_mem hX _) _).trans ?_
    rw [natCast_zsmul]
    exact hnX

end PadicSections.G.DivisorFieldPrimeToPDescent
