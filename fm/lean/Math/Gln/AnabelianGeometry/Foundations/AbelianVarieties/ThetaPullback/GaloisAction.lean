import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.RationalityOfProducts
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaQuotientsDefs PadicSections.G.IntegerCombinationIdentity PadicSections.G.IntegerCombinationProductMembership

def ThetaRatioVectorOne (m : ℕ) : Fin 4 → ℤ := ![(m : ℤ), 1, 0, 0]
def ThetaRatioVectorTwo (m : ℕ) : Fin 4 → ℤ := ![1, 0, (m : ℤ), 1]
def ThetaRatioVectorThree (m : ℕ) : Fin 4 → ℤ := ![(m : ℤ), 0, 1, 0]
def ThetaRatioVectorFour (m : ℕ) : Fin 4 → ℤ := ![1, (m : ℤ), 0, 1]

def ThetaRatioExponent (m : ℕ) : (Fin (3 + 1) → ℤ) →₀ ℤ :=
  Finsupp.single (ThetaRatioVectorOne m) 1 + Finsupp.single (ThetaRatioVectorTwo m) 1 +
    Finsupp.single (ThetaRatioVectorThree m) (-1) + Finsupp.single (ThetaRatioVectorFour m) (-1)

theorem thetaRatioExponent_sum (m : ℕ) (f : (Fin (3 + 1) → ℤ) → ℤ) :
    ((ThetaRatioExponent m).sum fun v n => n * f v) =
      f (ThetaRatioVectorOne m) + f (ThetaRatioVectorTwo m) - f (ThetaRatioVectorThree m) - f (ThetaRatioVectorFour m) := by
  unfold ThetaRatioExponent
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  ring

theorem thetaRatio_k2 (m : ℕ) : K2 (lift (ThetaRatioExponent m)) := by
  refine PadicSections.G.ThetaQuotientsPart01.hk2 3 (ThetaRatioExponent m) ?_ ?_ ?_
  · rw [thetaRatioExponent_sum]; simp [ThetaRatioVectorOne, ThetaRatioVectorTwo, ThetaRatioVectorThree, ThetaRatioVectorFour]
  · rw [thetaRatioExponent_sum]; simp [ThetaRatioVectorOne, ThetaRatioVectorTwo, ThetaRatioVectorThree, ThetaRatioVectorFour]
  · intro j
    rw [thetaRatioExponent_sum]
    fin_cases j <;> simp [ThetaRatioVectorOne, ThetaRatioVectorTwo, ThetaRatioVectorThree, ThetaRatioVectorFour]

theorem thetaRatioExponent_prod {Ω : Type} [Field Ω] (m : ℕ) (hm : 2 ≤ m) (F : (Fin (3 + 1) → ℤ) → Ω) :
    ((ThetaRatioExponent m).prod fun v n => F v ^ n) =
      F (ThetaRatioVectorOne m) * F (ThetaRatioVectorTwo m) * (F (ThetaRatioVectorThree m))⁻¹ *
        (F (ThetaRatioVectorFour m))⁻¹ := by
  have hne : ∀ (u w : Fin (3 + 1) → ℤ) (i : Fin (3 + 1)), u i ≠ w i → u ≠ w :=
    fun u w i h e => h (congrFun e i)
  have h21 : ThetaRatioVectorTwo m ≠ ThetaRatioVectorOne m :=
    hne _ _ 0 (by simp [ThetaRatioVectorOne, ThetaRatioVectorTwo]; omega)
  have h31 : ThetaRatioVectorThree m ≠ ThetaRatioVectorOne m := hne _ _ 1 (by simp [ThetaRatioVectorOne, ThetaRatioVectorThree])
  have h32 : ThetaRatioVectorThree m ≠ ThetaRatioVectorTwo m :=
    hne _ _ 0 (by simp [ThetaRatioVectorThree, ThetaRatioVectorTwo]; omega)
  have h41 : ThetaRatioVectorFour m ≠ ThetaRatioVectorOne m :=
    hne _ _ 0 (by simp [ThetaRatioVectorOne, ThetaRatioVectorFour]; omega)
  have h42 : ThetaRatioVectorFour m ≠ ThetaRatioVectorTwo m :=
    hne _ _ 1 (by simp [ThetaRatioVectorTwo, ThetaRatioVectorFour]; omega)
  have h43 : ThetaRatioVectorFour m ≠ ThetaRatioVectorThree m :=
    hne _ _ 0 (by simp [ThetaRatioVectorThree, ThetaRatioVectorFour]; omega)
  unfold ThetaRatioExponent
  have d1 : Disjoint (Finsupp.single (ThetaRatioVectorOne m) (1 : ℤ)).support
      (Finsupp.single (ThetaRatioVectorTwo m) (1 : ℤ)).support := by
    rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finsupp.support_single_ne_zero _ one_ne_zero]
    exact Finset.disjoint_singleton.2 h21.symm
  have d2 : Disjoint (Finsupp.single (ThetaRatioVectorOne m) (1 : ℤ) + Finsupp.single (ThetaRatioVectorTwo m) 1).support
      (Finsupp.single (ThetaRatioVectorThree m) (-1 : ℤ)).support := by
    rw [Finsupp.support_single_ne_zero _ (by norm_num)]
    refine Finset.disjoint_singleton_right.2 ?_
    rw [Finsupp.mem_support_iff, not_not]
    simp [Finsupp.single_apply, h31.symm, h32.symm]
  have d3 : Disjoint (Finsupp.single (ThetaRatioVectorOne m) (1 : ℤ) + Finsupp.single (ThetaRatioVectorTwo m) 1 +
      Finsupp.single (ThetaRatioVectorThree m) (-1)).support
      (Finsupp.single (ThetaRatioVectorFour m) (-1 : ℤ)).support := by
    rw [Finsupp.support_single_ne_zero _ (by norm_num)]
    refine Finset.disjoint_singleton_right.2 ?_
    rw [Finsupp.mem_support_iff, not_not]
    simp [Finsupp.single_apply, h41.symm, h42.symm, h43.symm]
  rw [Finsupp.prod_add_index_of_disjoint d3, Finsupp.prod_add_index_of_disjoint d2,
    Finsupp.prod_add_index_of_disjoint d1, Finsupp.prod_single_index (by simp),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
    Finsupp.prod_single_index (by simp)]
  simp [zpow_neg_one]

section TL

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem fin_cons_galois_smul {T : ThetaVarietyData K Ω} (σ : Ω ≃ₐ[K] Ω) {r : ℕ} (Y : T.M) (B : Fin r → T.M) :
    (Fin.cons (σ • Y) (fun j => σ • B j) : Fin (r + 1) → T.M) =
      fun j => σ • (Fin.cons Y B : Fin (r + 1) → T.M) j := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

theorem gf_galois_equivariant_up_to_factor (hQz : QuadraticProductRelation) {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω)
    {r : ℕ} (ν : (Fin (r + 1) → ℤ) →₀ ℤ) (hK : K2 (lift ν)) (B : Fin r → T.M) (X X₀ : T.M) :
    gf T ν (fun j => σ • B j) (σ • X) * σ (gf T ν B X₀) =
      gf T ν (fun j => σ • B j) (σ • X₀) * σ (gf T ν B X) := by
  obtain ⟨_, _, Qσ, hQσ, hϑσ⟩ := hT.o4 σ
  have e1 : ∀ Y, gf T ν (fun j => σ • B j) (σ • Y) =
      (ν.prod fun v n => (Qσ (T.intLinearCombination v (Fin.cons Y B)) : Ω) ^ n) * σ (gf T ν B Y) := by
    intro Y
    unfold gf
    rw [map_finsuppProd, ← Finsupp.prod_mul]
    refine Finsupp.prod_congr fun v _ => ?_
    rw [fin_cons_galois_smul, ← smul_intLinearCombination, hϑσ, mul_zpow, map_zpow₀]
  have hq := quadratic_prod_eq_of_lift hQz (fun w => Qσ (T.intLinearCombination w (Fin.cons X (Fin.cons X₀ B))))
    (isQuadraticUnitsFunction_comp_intLinearCombination T _ Qσ hQσ) ν hK
  simp only [intLinearCombination_i1, intLinearCombination_i2] at hq
  rw [e1 X, e1 X₀, hq]
  ring

end TL

end PadicSections.G.Mv
