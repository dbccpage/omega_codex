import Gln.ForMathlib.NumberTheory.NumberField.Valuations

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def nthPowers (K : Type) [Field K] (n : ℕ) : Subgroup Kˣ := (powMonoidHom n : Kˣ →* Kˣ).range

def unitsAt (v : NonzeroPrime K) : Subgroup Kˣ := Set.unit {v}ᶜ K

lemma mem_unitsAt {v : NonzeroPrime K} {x : Kˣ} : x ∈ unitsAt v ↔ v.valuation K (x : K) = 1 :=
  ⟨fun h => h v (not_not.2 rfl), fun h _ hw => (not_not.1 hw : _ = v) ▸ h⟩

theorem unitsAt_eq_ker (v : NonzeroPrime K) :
    unitsAt v = (Units.map ((v.valuation K).toMonoidWithZeroHom.toMonoidHom)).ker :=
  Subgroup.ext fun _ => by rw [mem_unitsAt, MonoidHom.mem_ker, Units.ext_iff]; rfl

def congruenceUnitsAt (v : NonzeroPrime K) (k : ℕ) : Subgroup Kˣ where
  carrier := {x | v.valuation K (x : K) = 1 ∧ v.valuation K ((x : K) - 1) ≤ WithZero.exp (-(k : ℤ))}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨by simp [hx, hy], ?_⟩
    rw [Units.val_mul, show (x : K) * y - 1 = ((x : K) - 1) * y + ((y : K) - 1) by ring]
    exact Valuation.map_add_le _ (by rw [map_mul, hy, mul_one]; exact hx') hy'
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨by simp [hx], ?_⟩
    have h := x.ne_zero
    rw [Units.val_inv_eq_inv_val,
      show (x : K)⁻¹ - 1 = -((x : K) - 1) * (x : K)⁻¹ by field_simp; ring]
    rw [map_mul, Valuation.map_neg, map_inv₀, hx, inv_one, mul_one]
    exact hx'

lemma mem_congruenceUnitsAt {v : NonzeroPrime K} {k : ℕ} (hk : 0 < k) {x : Kˣ} :
    x ∈ congruenceUnitsAt v k ↔ v.valuation K ((x : K) - 1) ≤ WithZero.exp (-(k : ℤ)) :=
  ⟨fun h => h.2, fun h => ⟨valuation_eq_one_of_sub_one_lt_one v (valuation_lt_one_of_le_exp_neg hk h), h⟩⟩

abbrev congruenceClosure (T : Finset (NonzeroPrime K)) (k : ℕ) : Subgroup Kˣ :=
  Subgroup.closure {x : Kˣ | ∀ v ∈ T, v.valuation K ((x : K) - 1) ≤ WithZero.exp (-(k : ℤ))}

theorem valuation_sub_one_le_of_mem_congruenceClosure (T : Finset (NonzeroPrime K)) (k : ℕ) (hk : 0 < k) (x : Kˣ) (hx : x ∈ congruenceClosure T k) :
    ∀ v ∈ T, v.valuation K ((x : K) - 1) ≤ WithZero.exp (-(k : ℤ)) := fun v hv =>
  ((Subgroup.closure_le (congruenceUnitsAt v k)).2 (by exact fun _ hy => (mem_congruenceUnitsAt hk).2 (hy v hv)) hx).2

variable (v : NonzeroPrime K) (k : ℕ)

def unitResidue (x : unitsAt v) : 𝓞 K ⧸ v.asIdeal ^ k :=
  Ideal.Quotient.mk _ (exists_valuation_coe_sub_le v (mem_unitsAt.1 x.2).le k).choose

lemma unitResidue_eq (x : unitsAt v) (b : 𝓞 K)
    (hb : v.valuation K ((b : K) - ((x : Kˣ) : K)) ≤ WithZero.exp (-(k : ℤ))) :
    unitResidue v k x = Ideal.Quotient.mk _ b := by
  rw [unitResidue, Ideal.Quotient.eq, ← valuation_coe_le_exp_neg_iff]
  have h := (v.valuation K).map_sub_le (exists_valuation_coe_sub_le v (mem_unitsAt.1 x.2).le k).choose_spec hb
  rwa [sub_sub_sub_cancel_right, ← map_sub] at h

def unitResidueHom : unitsAt v →* 𝓞 K ⧸ v.asIdeal ^ k where
  toFun := unitResidue v k
  map_one' := by rw [unitResidue_eq v k 1 1 (by simp)]; simp
  map_mul' x y := by
    have hx := (exists_valuation_coe_sub_le v (mem_unitsAt.1 x.2).le k).choose_spec
    have hy := (exists_valuation_coe_sub_le v (mem_unitsAt.1 y.2).le k).choose_spec
    set a := (exists_valuation_coe_sub_le v (mem_unitsAt.1 x.2).le k).choose
    set b := (exists_valuation_coe_sub_le v (mem_unitsAt.1 y.2).le k).choose
    rw [unitResidue_eq v k (x * y) (a * b), map_mul]
    · rfl
    simp only [map_mul, Subgroup.coe_mul, Units.val_mul]
    rw [show (a : K) * b - ((x : Kˣ) : K) * ((y : Kˣ) : K)
      = ((a : K) - ((x : Kˣ) : K)) * b + ((x : Kˣ) : K) * ((b : K) - ((y : Kˣ) : K)) by ring]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact (mul_le_mul' hx (v.valuation_le_one b)).trans_eq (mul_one _)
    · rw [map_mul, mem_unitsAt.1 x.2, one_mul]; exact hy

def unitResidueUnits : unitsAt v →* (𝓞 K ⧸ v.asIdeal ^ k)ˣ := (unitResidueHom v k).toHomUnits

lemma mem_congruenceUnitsAt_of_unitResidueUnits_eq_one (x : unitsAt v) (h : unitResidueUnits v k x = 1) : (x : Kˣ) ∈ congruenceUnitsAt v k := by
  refine ⟨mem_unitsAt.1 x.2, ?_⟩
  have h' : unitResidue v k x = Ideal.Quotient.mk _ 1 := congr_arg Units.val h
  have hx := (exists_valuation_coe_sub_le v (mem_unitsAt.1 x.2).le k).choose_spec
  rw [unitResidue, Ideal.Quotient.eq, ← valuation_coe_le_exp_neg_iff] at h'
  have := (v.valuation K).map_sub_le h' hx
  simpa using this

end ClassFieldTheory
