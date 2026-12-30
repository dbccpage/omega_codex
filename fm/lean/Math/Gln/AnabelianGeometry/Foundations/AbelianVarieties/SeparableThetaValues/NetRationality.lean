import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SeparableThetaValues.Weights
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Specialization

noncomputable section
open Classical

namespace PadicSections.G.ZarhinThetaJacobians
open PadicSections.G.ThetaVarieties

namespace NetMembership

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem sub_single {V : Type} {S : Finset V} {a : V} (b : ℤ) (ha : a ∈ S) :
    (Finsupp.single a b).support ⊆ S :=
  Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 ha)

theorem sub_add {V : Type} {S : Finset V} {f g : V →₀ ℤ} (hf : f.support ⊆ S)
    (hg : g.support ⊆ S) : (f + g).support ⊆ S :=
  Finsupp.support_add.trans (Finset.union_subset hf hg)

theorem finsupp_prod_add_zpow {V : Type} (θ : V → Ω) (S : Finset V) (hS : ∀ v ∈ S, θ v ≠ 0) {f g : V →₀ ℤ}
    (hf : f.support ⊆ S) (hg : g.support ⊆ S) :
    (f + g).prod (fun v n => θ v ^ n) = f.prod (fun v n => θ v ^ n) * g.prod (fun v n => θ v ^ n) :=
  Finsupp.prod_add_index (fun _ _ => zpow_zero _)
    (fun a ha b1 b2 => zpow_add₀ (hS a (Finset.union_subset hf hg ha)) b1 b2)

theorem net_mem {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (hQz : QuadraticProductRelation) (X Y : T.M) (n a b : ℕ)
    (hab : a + b = (n + 1) ^ 2) (hab' : a = b + (n + 1)) (h1 : T.ϑ X ≠ 0)
    (h2 : T.ϑ ((n + 1) • X) ≠ 0) (h3 : T.ϑ Y ≠ 0) (h4 : T.ϑ ((n + 1) • Y) ≠ 0) :
    (T.ϑ X ^ ((n + 1) ^ 2) / T.ϑ ((n + 1) • X)) / (T.ϑ Y ^ ((n + 1) ^ 2) / T.ϑ ((n + 1) • Y)) ∈
      ⨆ j, T.fl (![X, Y] j) := by
  obtain ⟨⟨Q, hQd, hmem⟩, -⟩ := hT.o7 2 ![X, Y]
  obtain ⟨ε, hε⟩ := hT.o3
  have hε0 : ((ε : ℤ) : Ω) ≠ 0 := by rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  set θ : (Fin 2 → ℤ) → Ω := fun v => T.ϑ (T.intLinearCombination v ![X, Y]) with hθ
  have t1 : θ ![1, 0] = T.ϑ X := by simp [hθ, ThetaVarietyData.intLinearCombination, Fin.sum_univ_two]
  have t2 : θ ![-1, 0] = ((ε : ℤ) : Ω) * T.ϑ X := by
    rw [← hε]; simp [hθ, ThetaVarietyData.intLinearCombination, Fin.sum_univ_two]
  have t3 : θ ![((n + 1 : ℕ) : ℤ), 0] = T.ϑ ((n + 1) • X) := by
    simp only [hθ, ThetaVarietyData.intLinearCombination, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_smul, add_zero, natCast_zsmul]
  have t4 : θ ![0, 1] = T.ϑ Y := by simp [hθ, ThetaVarietyData.intLinearCombination, Fin.sum_univ_two]
  have t5 : θ ![0, -1] = ((ε : ℤ) : Ω) * T.ϑ Y := by
    rw [← hε]; simp [hθ, ThetaVarietyData.intLinearCombination, Fin.sum_univ_two]
  have t6 : θ ![0, ((n + 1 : ℕ) : ℤ)] = T.ϑ ((n + 1) • Y) := by
    simp only [hθ, ThetaVarietyData.intLinearCombination, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_smul, zero_add, natCast_zsmul]
  set S : Finset (Fin 2 → ℤ) := {![1, 0], ![-1, 0], ![((n + 1 : ℕ) : ℤ), 0], ![0, 1], ![0, -1],
    ![0, ((n + 1 : ℕ) : ℤ)]} with hSdef
  have hS : ∀ v ∈ S, θ v ≠ 0 := by
    intro v hv
    simp only [hSdef, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [t1]; exact h1
    · rw [t2]; exact mul_ne_zero hε0 h1
    · rw [t3]; exact h2
    · rw [t4]; exact h3
    · rw [t5]; exact mul_ne_zero hε0 h3
    · rw [t6]; exact h4
  have hP : (NetExponentSums.nu a b n).prod (fun v m => θ v ^ m) =
      (T.ϑ X ^ ((n + 1) ^ 2) / T.ϑ ((n + 1) • X)) / (T.ϑ Y ^ ((n + 1) ^ 2) / T.ϑ ((n + 1) • Y)) := by
    unfold NetExponentSums.nu
    repeat rw [finsupp_prod_add_zpow θ S hS (by repeat (first | apply sub_add | apply sub_single _ (by simp [hSdef])))
      (sub_single _ (by simp [hSdef]))]
    simp only [Finsupp.prod_single_index, zpow_zero, t1, t2, t3, t4, t5, t6]
    rw [← hab, pow_add, pow_add]
    simp only [zpow_neg, zpow_natCast, zpow_one, mul_pow]
    field_simp
  rw [← hP]
  have hprod : (NetExponentSums.nu a b n).prod (fun v m => (θ v / (Q v : Ω)) ^ m) =
      (NetExponentSums.nu a b n).prod (fun v m => θ v ^ m) /
        (((NetExponentSums.nu a b n).prod fun v m => Q v ^ m : Ωˣ) : Ω) := by
    unfold Finsupp.prod
    rw [Units.coe_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [div_zpow, Units.val_zpow_eq_zpow_val]
  have hz := hQz Ω 2 Q hQd (NetExponentSums.nu a b n) (NetExponentSums.nu_K2 a b n (by push_cast; linarith [congrArg (fun t : ℕ => (t : ℤ)) hab]) (by push_cast; linarith [congrArg (fun t : ℕ => (t : ℤ)) hab']))
  rw [hz, Units.val_one, div_one] at hprod
  rw [← hprod]
  unfold Finsupp.prod
  exact prod_mem fun v _ => zpow_mem (hmem v) _

end NetMembership

end PadicSections.G.ZarhinThetaJacobians
