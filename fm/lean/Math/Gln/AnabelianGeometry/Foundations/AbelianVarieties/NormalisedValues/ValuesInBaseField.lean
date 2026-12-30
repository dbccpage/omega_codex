import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.LevelData
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.ValuesInBaseField

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.SingleLevelData

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem galoisFixed_nsmul₃ (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) (n : ℕ) (X : T.M) (hX : T.IsFixedOverSubfield L X) :
    T.IsFixedOverSubfield L (n • X) := by
  intro σ hσ
  rw [smul_comm σ n X, hX σ hσ]

theorem galoisFixed_add₃ (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) (X Y : T.M) (hX : T.IsFixedOverSubfield L X)
    (hY : T.IsFixedOverSubfield L Y) : T.IsFixedOverSubfield L (X + Y) := by
  intro σ hσ
  rw [smul_add, hX σ hσ, hY σ hσ]

theorem fl_le_k0_of_Fx {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (X : T.M) (hX : T.IsFixedOverSubfield (k0 K k Ω) X) : T.fl X ≤ k0 K k Ω := by
  obtain ⟨hcl, h2, -, -⟩ := c0_of p K k Ω hp hU
  intro a ha
  exact (h2 _ hcl).2 a (fun σ hσ => hT.o5f X σ (by rw [hX σ hσ, sub_self]; exact T.Λ.zero_mem) a ha)

theorem theta_mem {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (X : T.M) (hX : T.IsFixedOverSubfield (k0 K k Ω) X) : T.ϑ X ∈ k0 K k Ω :=
  (hT.o6a _ (c0_of p K k Ω hp hU).1 X hX).1

theorem chi_mem {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (y c : T.M) (hyf : T.IsFixedOverSubfield (k0 K k Ω) y) (hc : T.IsFixedOverSubfield (k0 K k Ω) c) : T.χx y c ∈ k0 K k Ω := by
  by_cases hy : y ∈ T.Λ
  swap
  · simp only [ThetaVarietyData.χx, hy, dite_false]
    exact one_mem _
  have hp1 : ∀ n ∈ ({1} : Finset ℤ), ¬ (p : ℤ) ∣ n := by
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    exact_mod_cast hp.not_dvd_one
  obtain ⟨A, hA, hne⟩ := hT.o11 {0, c} {1} hp1
  have hA0 : T.ϑ A ≠ 0 := by simpa using hne 0 (by simp) 1 (by simp)
  have hcA : T.ϑ (c + A) ≠ 0 := by simpa using hne c (by simp) 1 (by simp)
  set y' : T.Λ := ⟨y, hy⟩
  have e1 := hT.o1 A y'
  have e2 := hT.o1 (c + A) y'
  have hadd : T.χv y' (c + A) = T.χv y' c * T.χv y' A := by
    simp [ThetaVarietyData.χv, map_add, toMul_add, Units.val_mul]
  have hu : T.χv y' A ≠ 0 := by simp [ThetaVarietyData.χv]
  have huc : T.χv y' c ≠ 0 := by simp [ThetaVarietyData.χv]
  have hcy : ((T.c y' : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
  have hAy : T.ϑ (A + y) ≠ 0 := by
    have : T.ϑ (A + ↑y') = ((T.c y' : Ωˣ) : Ω) * T.χv y' A * T.ϑ A := e1
    simp only [y'] at this
    rw [this]
    exact mul_ne_zero (mul_ne_zero hcy hu) hA0
  have key : T.χx y c = T.ϑ (c + A + y) * T.ϑ A / (T.ϑ (c + A) * T.ϑ (A + y)) := by
    have h1 : T.ϑ (A + y) = ((T.c y' : Ωˣ) : Ω) * T.χv y' A * T.ϑ A := e1
    have h2 : T.ϑ (c + A + y) = ((T.c y' : Ωˣ) : Ω) * T.χv y' (c + A) * T.ϑ (c + A) := e2
    have hx : T.χx y c = T.χv y' c := by simp [ThetaVarietyData.χx, hy, y']
    rw [hx, h1, h2, hadd]
    field_simp
  rw [key]
  have hk := galoisFixed_add₃ T _ c A hc hA
  exact div_mem (mul_mem (theta_mem hp hU T hT _ (galoisFixed_add₃ T _ _ y hk hyf)) (theta_mem hp hU T hT _ hA))
    (mul_mem (theta_mem hp hU T hT _ hk) (theta_mem hp hU T hT _ (galoisFixed_add₃ T _ A y hA hyf)))

theorem sec_mem {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (hS0a : S0a) (n : ℕ) (A : T.M) (f : T.M → Ω) (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield (k0 K k Ω) A)
    (hf : f ∈ T.Sec (k0 K k Ω) n A) (X : T.M) (hX : T.IsFixedOverSubfield (k0 K k Ω) X) : f X ∈ k0 K k Ω := by
  have hcl := (c0_of p K k Ω hp hU).1
  obtain ⟨B, hB, hsum, hne⟩ := (hS0a p K k Ω hp hU h T hT _ hcl).2.2.2 n A {X} hn hA
  have hD := hne X (by simp)
  have hR := ((hf B hB hsum).1 X hD).1
  rw [sup_of_le_left (fl_le_k0_of_Fx hp hU T hT X hX)] at hR
  have hDm : T.ThetaTranslateProduct B X ∈ k0 K k Ω :=
    prod_mem (fun i _ => theta_mem hp hU T hT _ (galoisFixed_add₃ T _ X (B i) hX (hB i)))
  have : f X = f X / T.ThetaTranslateProduct B X * T.ThetaTranslateProduct B X := by field_simp
  rw [this]
  exact mul_mem hR hDm

theorem valuesInBaseField_of_premise (hS0a : S0a) : VIn := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hKf l e hl hlp he hep hel C hC N b hb
  intro m W β f hL κ hκ c hc j
  obtain ⟨hm, -, -, hSy, -⟩ := hL
  obtain ⟨_, -, hcC⟩ := hC
  have hcf := (hcC c hc).2
  have hbf := (hb.1 j).2
  have hν : 2 ≤ l ^ (2 * m) :=
    le_trans hl.two_le (Nat.le_self_pow (by omega) l)
  have hfv : f (c + b j) ∈ k0 K k Ω :=
    sec_mem hp hU T hT hS0a _ _ f hν (galoisFixed_nsmul₃ T _ _ β hSy.1) hSy.2.2.1 _ (galoisFixed_add₃ T _ c (b j) hcf hbf)
  unfold psi
  simp only [ThetaVarietyData.Tr]
  exact mul_mem (hκ j).1 (div_mem (pow_mem hfv _) (chi_mem hp hU T hT _ c (galoisFixed_nsmul₃ T _ _ _ hbf) hcf))

end PadicSections.G.ValuesInBaseField
