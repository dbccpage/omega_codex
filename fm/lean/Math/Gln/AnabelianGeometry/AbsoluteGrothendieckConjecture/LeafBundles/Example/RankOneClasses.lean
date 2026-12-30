import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Norm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.RankTwoBundle

namespace AbsoluteGrothendieck.LeafBundles.LeafBundleExample

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem norm_padicInt_coe_le_one (x : ℤ_[p]) : ‖(x : ℚ_[p])‖ ≤ 1 := x.2

def characterCongruenceSubgroup (P : discreteValuedGaloisData p Cp G) (k : ℕ) : Subgroup G where
  carrier := {σ | ‖(((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ))}
  one_mem' := by
    simp only [Set.mem_setOf_eq, map_one, Units.val_one, PadicInt.coe_one, sub_self, norm_zero]
    exact (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).le
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_mul, Units.val_mul, PadicInt.coe_mul]
    have e : ((P.chi a : ℤ_[p]) : ℚ_[p]) * ((P.chi b : ℤ_[p]) : ℚ_[p]) - 1 =
        ((P.chi a : ℤ_[p]) : ℚ_[p]) * (((P.chi b : ℤ_[p]) : ℚ_[p]) - 1) +
          (((P.chi a : ℤ_[p]) : ℚ_[p]) - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ha)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_padicInt_coe_le_one _)).trans hb
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    have h1 : ((P.chi a⁻¹ : ℤ_[p]) : ℚ_[p]) * ((P.chi a : ℤ_[p]) : ℚ_[p]) = 1 := by
      rw [← PadicInt.coe_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        PadicInt.coe_one]
    have e : ((P.chi a⁻¹ : ℤ_[p]) : ℚ_[p]) - 1 =
        -(((P.chi a⁻¹ : ℤ_[p]) : ℚ_[p]) * (((P.chi a : ℤ_[p]) : ℚ_[p]) - 1)) := by
      rw [mul_sub, h1]; ring
    rw [e, norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_padicInt_coe_le_one _)).trans ha

theorem characterCongruenceSubgroup_open (P : discreteValuedGaloisData p Cp G) (k : ℕ) : IsOpen ((characterCongruenceSubgroup P k : Subgroup G) : Set G) := by
  have e : ((characterCongruenceSubgroup P k : Subgroup G) : Set G) =
      (fun σ => (((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) ⁻¹'
        Metric.closedBall 1 ((p : ℝ) ^ (-(k : ℤ))) := by
    ext σ
    show ‖(((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ↔
      dist (((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) 1 ≤ (p : ℝ) ^ (-(k : ℤ))
    rw [dist_eq_norm]
  rw [e]
  exact (IsUltrametricDist.isOpen_closedBall _
    (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).ne').preimage
    (continuous_subtype_val.comp P.chi_cont)

theorem rankOneBase_ι (P : discreteValuedGaloisData p Cp G) (x : ℤ_[p]) : (rankOneBase P).ι x = P.ιq (x : ℚ_[p]) := rfl

theorem rankOneBase_act (P : discreteValuedGaloisData p Cp G) (σ : G) (a : padicRationalSpace p (rankOneBase P).h)
    (i : Fin (rankOneBase P).h) :
    (rankOneBase P).act σ a i = ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) * a i := rfl

theorem padic_prime_pow_ne_zero (k : ℕ) : ((p : ℚ_[p]) ^ k) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

def rankOneBaseClasses (P : discreteValuedGaloisData p Cp G) (k : ℕ) : twoClassesWithCocycles (rankOneBase P) where
  H := characterCongruenceSubgroup P k
  H_open := characterCongruenceSubgroup_open P k
  x := ![0, P.ιq (((p : ℚ_[p]) ^ k)⁻¹)]
  b := ![fun _ => 0, fun σ _ => ((((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1) / (p : ℚ_[p]) ^ k]
  b_mem := by
    intro i σ
    show ∀ j, _ ≤ (p : ℝ) ^ 0
    intro j
    rw [pow_zero]
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [norm_div, Padic.norm_p_pow]
      exact div_le_one_of_le₀ σ.2 (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).le
  b_one := by
    intro i
    fin_cases i
    · rfl
    · funext j
      simp
  b_mul := by
    intro i σ τ
    fin_cases i
    · funext j
      simp [rankOneBase_act]
    · funext j
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply,
        rankOneBase_act, Subgroup.coe_mul, map_mul, Units.val_mul, PadicInt.coe_mul]
      ring
  cocycle_eq_twisted_coboundary := by
    intro i σ
    fin_cases i
    · simp [W4Base.be, chiTwistedAction]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, chiTwistedAction, rankOneBase_ι]
      have hfix : (σ : G) • P.ιq (((p : ℚ_[p]) ^ k)⁻¹) = P.ιq (((p : ℚ_[p]) ^ k)⁻¹) :=
        P.ιq_fix _ _
      refine (rankOneBase_be P
        (fun _ => ((((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1) / (p : ℚ_[p]) ^ k)).trans ?_
      show P.ιq (((((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1) / (p : ℚ_[p]) ^ k) =
        P.ιq (((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * (σ : G) • P.ιq (((p : ℚ_[p]) ^ k)⁻¹) -
          P.ιq (((p : ℚ_[p]) ^ k)⁻¹)
      rw [hfix, ← map_mul, ← map_sub]
      congr 1
      ring

theorem rankOneBaseClasses_ne (P : discreteValuedGaloisData p Cp G) (k : ℕ) (hk : 1 ≤ k) :
    ∀ i j : Fin 2, i ≠ j → (rankOneBaseClasses P k).x i - (rankOneBaseClasses P k).x j ∉ leafClassLattice (rankOneBase P) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have key : ∀ a : padicRationalSpace p 1, a ∈ (rankOneBase P).lat 0 → ‖a 0‖ ≤ 1 := by
    intro a ha
    have ha' : ∀ i, ‖a i‖ ≤ (p : ℝ) ^ 0 := ha
    simpa using ha' 0
  have hq : 1 < ‖((p : ℚ_[p]) ^ k)⁻¹‖ := by
    rw [norm_inv, Padic.norm_p_pow, ← zpow_neg, neg_neg, zpow_natCast]
    exact one_lt_pow₀ hp (by omega)
  intro i j hij hmem
  obtain ⟨a, ha, hae⟩ := hmem
  have hb : P.ιq ((show padicRationalSpace p 1 from a) 0) = (rankOneBaseClasses P k).x i - (rankOneBaseClasses P k).x j :=
    (rankOneBase_be P a).symm.trans hae
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · simp only [rankOneBaseClasses, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_sub, ← map_neg] at hb
    have := congrArg norm (P.ιq.injective hb)
    rw [norm_neg] at this
    linarith [key a ha]
  · simp only [rankOneBaseClasses, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero] at hb
    have := congrArg norm (P.ιq.injective hb)
    linarith [key a ha]
  · exact hij rfl

end

end AbsoluteGrothendieck.LeafBundles.LeafBundleExample
