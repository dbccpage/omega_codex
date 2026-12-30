import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.PowerAutomorphism.Automorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.PowerAutomorphism.Exponential
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.PowerAutomorphism.PadicHomomorphisms

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules Topology Multiplicative
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem dual_phi (x : Fin 2 → (⊤ : Subgroup F)) (hx : FreeSys p ⊤ 2 x) (φ : MulAut F)
    (hφ : Continuous φ) (l : F →* Multiplicative ℤ_[p]) (hl : Continuous l) (C : ℕ)
    (hc0 : l (φ (x 0)) = l (x 0) ^ C) (hc1 : l (φ (x 1)) = l (x 1) ^ C) :
    ∀ g, l (φ g) = l g ^ C := by
  have := continuous_padic_hom_ext_of_freeSystem p x hx (l.comp φ.toMonoidHom) ((powMonoidHom C).comp l) (hl.comp hφ)
    ((continuous_pow C).comp hl) (fun k => by
      fin_cases k
      · exact hc0
      · exact hc1)
  intro g
  exact DFunLike.congr_fun this g

theorem dual_iter (φ : MulAut F) (l : F →* Multiplicative ℤ_[p]) (C : ℕ)
    (hC : ∀ g, l (φ g) = l g ^ C) (n : ℕ) (g : F) :
    toAdd (l ((φ ^ n) g)) = ((C ^ n : ℕ) : ℤ_[p]) * toAdd (l g) := by
  have : l ((φ ^ n) g) = l g ^ (C ^ n) := by
    induction n generalizing g with
    | zero => simp
    | succ n ih => rw [pow_succ, MulAut.mul_apply, ih, hC, ← pow_mul, pow_succ']
  rw [this, toAdd_pow, nsmul_eq_mul]

theorem toAdd_map_mul_ne_zero_of_mem_padicPowSubgroup (l : F →* Multiplicative ℤ_[p]) (g n : F) (hg : toAdd (l g) = 1)
    (hn : l n ∈ padicPowSubgroup p 1) : toAdd (l (g * n)) ≠ 0 := by
  rw [map_mul, toAdd_mul, hg]
  intro h
  have h' : toAdd (l n) = -1 := by linear_combination h
  rw [mem_padicPowSubgroup, h', norm_neg, norm_one] at hn
  simp only [Nat.cast_one, zpow_neg, zpow_one] at hn
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have := inv_lt_one_of_one_lt₀ hp
  linarith

theorem coset_property (x : Fin 2 → (⊤ : Subgroup F)) (hx : FreeSys p ⊤ 2 x) (a b : ℕ) (hab : a < b)
    (φ : MulAut F) (hφ : Continuous φ) (hP : IsGeneratorPowerAut p φ x a b) :
    ∃ N : Subgroup F, N.Normal ∧ IsOpen (N : Set F) ∧
      ∀ n ∈ N, (x 0 : F) * x 1 * n ∉ EigenclassElements p φ := by
  obtain ⟨l1, hl1c, hl1⟩ := exists_continuous_padic_hom_of_freeSystem p x hx ![1, 0]
  obtain ⟨l2, hl2c, hl2⟩ := exists_continuous_padic_hom_of_freeSystem p x hx ![0, 1]
  have e10 : l1 (x 0) = ofAdd 1 := by simpa using hl1 0
  have e11 : l1 (x 1) = 1 := by simpa using hl1 1
  have e20 : l2 (x 0) = 1 := by simpa using hl2 0
  have e21 : l2 (x 1) = ofAdd 1 := by simpa using hl2 1
  have r1 := dual_phi p x hx φ hφ l1 hl1c ((1 + p ^ 2) ^ a)
    (by rw [hP.1, map_pow]) (by rw [hP.2, map_pow, e11, one_pow, one_pow])
  have r2 := dual_phi p x hx φ hφ l2 hl2c ((1 + p ^ 2) ^ b)
    (by rw [hP.1, map_pow, e20, one_pow, one_pow]) (by rw [hP.2, map_pow])
  refine ⟨(padicPowSubgroup p 1).comap l1 ⊓ (padicPowSubgroup p 1).comap l2, Subgroup.normal_inf_normal _ _, ?_, ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_comap, Subgroup.coe_comap]
    exact ((isOpen_padicPowSubgroup p 1).preimage hl1c).inter ((isOpen_padicPowSubgroup p 1).preimage hl2c)
  intro n hn hd
  obtain ⟨hn1, hn2⟩ := Subgroup.mem_inf.1 hn
  obtain ⟨j, u, -, hu⟩ := hd ⊤ (by simp) (Subgroup.mem_top _)
  have hom : ∀ l : F →* Multiplicative ℤ_[p], Continuous l →
      IsHom p (⊤ : Subgroup F) (fun g => toAdd (l g)) := fun l hl =>
    ⟨(continuous_toAdd.comp hl).continuousOn, fun g _ h _ => by simp [map_mul, toAdd_mul]⟩
  have u1 := hu _ (hom l1 hl1c)
  have u2 := hu _ (hom l2 hl2c)
  rw [dual_iter p φ l1 _ r1] at u1
  rw [dual_iter p φ l2 _ r2] at u2
  have n1 : toAdd (l1 ((x 0 : F) * x 1 * n)) ≠ 0 :=
    toAdd_map_mul_ne_zero_of_mem_padicPowSubgroup p l1 _ n (by simp [map_mul, e10, e11]) hn1
  have n2 : toAdd (l2 ((x 0 : F) * x 1 * n)) ≠ 0 :=
    toAdd_map_mul_ne_zero_of_mem_padicPowSubgroup p l2 _ n (by simp [map_mul, e20, e21]) hn2
  have c1 := mul_right_cancel₀ n1 u1
  have c2 := mul_right_cancel₀ n2 u2
  have c3 : (((1 + p ^ 2) ^ a) ^ p ^ j : ℕ) = ((1 + p ^ 2) ^ b) ^ p ^ j := by
    exact_mod_cast c1.trans c2.symm
  have hpj : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have c4 : (1 + p ^ 2) ^ a = (1 + p ^ 2) ^ b := Nat.pow_left_injective hpj c3
  have hq : 2 ≤ 1 + p ^ 2 := by
    have := (Fact.out : p.Prime).one_lt
    nlinarith
  exact hab.ne (Nat.pow_right_injective hq c4)

theorem generatorPowerAutExists_holds : AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.GeneratorPowerAutExists p := by
  intro F _ _ _ _ _ _ x a b hF hx _ hab
  obtain ⟨φ, hP, hφ, hpro⟩ := exists_continuous_isGeneratorPowerAut p hF x hx a b
  obtain ⟨hE, hE1⟩ := isExp_onePlusPSqExp p
  exact ⟨φ, onePlusPSqExp p, hP, hφ, hpro, hE, hE1, coset_property p x hx a b hab φ hφ hP⟩

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism
