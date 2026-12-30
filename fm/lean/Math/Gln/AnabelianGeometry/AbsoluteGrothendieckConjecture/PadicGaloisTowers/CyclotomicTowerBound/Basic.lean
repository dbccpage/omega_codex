import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.Statement

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem inertia_smul_add_padicComplex (γ : padicInertiaSubgroup p) (x y : ℂ_[p]) : γ • (x + y) = γ • x + γ • y :=
  smul_add (γ : padicAbsGaloisGroup p) x y

theorem inertia_smul_sub (γ : padicInertiaSubgroup p) (x y : ℂ_[p]) : γ • (x - y) = γ • x - γ • y :=
  smul_sub (γ : padicAbsGaloisGroup p) x y

theorem padicInertiaSubgroup_smul_mul₂ (γ : padicInertiaSubgroup p) (x y : ℂ_[p]) : γ • (x * y) = γ • x * γ • y :=
  smul_mul' (γ : padicAbsGaloisGroup p) x y

theorem inertia_smul_inv (γ : padicInertiaSubgroup p) (x : ℂ_[p]) : γ • x⁻¹ = (γ • x)⁻¹ :=
  smul_inv'' (γ : padicAbsGaloisGroup p) x

theorem inertia_smul_pow (γ : padicInertiaSubgroup p) (x : ℂ_[p]) (n : ℕ) : γ • x ^ n = (γ • x) ^ n :=
  smul_pow' (γ : padicAbsGaloisGroup p) x n

theorem padicInertiaSubgroup_smul_zero₄ (γ : padicInertiaSubgroup p) : γ • (0 : ℂ_[p]) = 0 :=
  smul_zero (γ : padicAbsGaloisGroup p)

theorem padicInertiaSubgroup_mul_smul (γ δ : padicInertiaSubgroup p) (x : ℂ_[p]) : (γ * δ) • x = γ • δ • x :=
  mul_smul (γ : padicAbsGaloisGroup p) (δ : padicAbsGaloisGroup p) x

theorem padicInertiaSubgroup_one_smul (x : ℂ_[p]) : (1 : padicInertiaSubgroup p) • x = x :=
  one_smul (padicAbsGaloisGroup p) x

theorem compatible_roots_pow_add {ζ : ℕ → ℂ_[p]} (hc : ∀ j, ζ (j + 1) ^ p = ζ j) (i k : ℕ) :
    ζ (i + k) ^ (p ^ k) = ζ i := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, pow_succ', pow_mul, hc, ih]

theorem self_mem_adjoinUnramifiedClosure (z : ℂ_[p]) : z ∈ completedMaxUnramifiedAdjoin p z :=
  IntermediateField.mem_adjoin_simple_self _ z

theorem mem_adjoinUnramifiedClosure_of_mem {z x : ℂ_[p]} (hx : x ∈ completedMaxUnramified p) : x ∈ completedMaxUnramifiedAdjoin p z :=
  IntermediateField.algebraMap_mem (completedMaxUnramifiedAdjoin p z) (⟨x, hx⟩ : completedMaxUnramified p)

theorem algebraMap_mem_adjoinUnramifiedClosure (z : ℂ_[p]) (q : ℚ_[p]) : algebraMap ℚ_[p] ℂ_[p] q ∈ completedMaxUnramifiedAdjoin p z :=
  mem_adjoinUnramifiedClosure_of_mem (algebraMap_mem_completedMaxUnramified q)

theorem completedMaxUnramifiedAdjoin_mono {ζ : ℕ → ℂ_[p]} (hc : ∀ j, ζ (j + 1) ^ p = ζ j) {i j : ℕ} (h : i ≤ j) :
    completedMaxUnramifiedAdjoin p (ζ i) ≤ completedMaxUnramifiedAdjoin p (ζ j) := by
  rw [completedMaxUnramifiedAdjoin, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← compatible_roots_pow_add hc i k]
  exact pow_mem (self_mem_adjoinUnramifiedClosure _) _

theorem smul_mem_adjoinUnramifiedClosure {ζ : ℕ → ℂ_[p]} (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (γ : padicInertiaSubgroup p)
    (j : ℕ) {x : ℂ_[p]} (hx : x ∈ completedMaxUnramifiedAdjoin p (ζ j)) : γ • x ∈ completedMaxUnramifiedAdjoin p (ζ j) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [inertiaCyclotomicChar_cyc j (ζ j) (hζ j).pow_eq_one γ]
    exact pow_mem (self_mem_adjoinUnramifiedClosure _) _
  | algebraMap x =>
    have e : algebraMap (completedMaxUnramified p) ℂ_[p] x = (x : ℂ_[p]) := rfl
    rw [e, completedMaxUnramified_fix γ _ x.2]
    exact mem_adjoinUnramifiedClosure_of_mem x.2
  | add x y _ _ hx hy => rw [inertia_smul_add_padicComplex]; exact add_mem hx hy
  | inv x _ hx => rw [inertia_smul_inv]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [padicInertiaSubgroup_smul_mul₂]; exact mul_mem hx hy

theorem smul_eq_self_of_mem_adjoinUnramifiedClosure {z : ℂ_[p]} (γ : padicInertiaSubgroup p) (hz : γ • z = z) {x : ℂ_[p]}
    (hx : x ∈ completedMaxUnramifiedAdjoin p z) : γ • x = x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hz
  | algebraMap x => exact completedMaxUnramified_fix γ _ x.2
  | add x y _ _ hx hy => rw [inertia_smul_add_padicComplex, hx, hy]
  | inv x _ hx => rw [inertia_smul_inv, hx]
  | mul x y _ _ hx hy => rw [padicInertiaSubgroup_smul_mul₂, hx, hy]

def cyclotomicCharacterValue (γ : padicInertiaSubgroup p) : ℂ_[p] := algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p γ : ℤ_[p]) : ℚ_[p])

def twistedPowerOperator (γ : padicInertiaSubgroup p) (N : ℕ) (x : ℂ_[p]) : ℂ_[p] := cyclotomicCharacterValue γ ^ N * ((γ ^ N) • x)

theorem cyclotomicCharacterValue_norm (γ : padicInertiaSubgroup p) : ‖cyclotomicCharacterValue γ‖ = 1 := by
  rw [cyclotomicCharacterValue, padicComplex_norm_algebraMap, PadicInt.padic_norm_e_of_padicInt]
  exact PadicInt.norm_units _

theorem smul_cyclotomicCharacterValue (γ δ : padicInertiaSubgroup p) : δ • cyclotomicCharacterValue γ = cyclotomicCharacterValue γ :=
  padicAbsGalois_subgroup_smul_algebraMap (padicInertiaSubgroup p) δ _

theorem twistedPowerOperator_one (γ : padicInertiaSubgroup p) (x : ℂ_[p]) : twistedPowerOperator γ 1 x = cyclotomicCharacterValue γ * (γ • x) := by
  rw [twistedPowerOperator, pow_one, pow_one]

theorem twistedPowerOperator_succ (γ : padicInertiaSubgroup p) (N : ℕ) (x : ℂ_[p]) :
    twistedPowerOperator γ (N + 1) x = twistedPowerOperator γ N (twistedPowerOperator γ 1 x) := by
  rw [twistedPowerOperator_one, twistedPowerOperator, twistedPowerOperator, padicInertiaSubgroup_smul_mul₂, smul_cyclotomicCharacterValue, pow_succ, pow_succ, padicInertiaSubgroup_mul_smul]
  ring

theorem twistedPowerOperator_sub (γ : padicInertiaSubgroup p) (N : ℕ) (x y : ℂ_[p]) :
    twistedPowerOperator γ N (x - y) = twistedPowerOperator γ N x - twistedPowerOperator γ N y := by
  rw [twistedPowerOperator, twistedPowerOperator, twistedPowerOperator, inertia_smul_sub, mul_sub]

theorem twistedPowerOperator_norm (γ : padicInertiaSubgroup p) (N : ℕ) (x : ℂ_[p]) : ‖twistedPowerOperator γ N x‖ = ‖x‖ := by
  rw [twistedPowerOperator, norm_mul, norm_pow, cyclotomicCharacterValue_norm, one_pow, one_mul]
  exact sub_isom (padicInertiaSubgroup p) (γ ^ N) x

theorem norm_twistedPowerOperator_sub_le (γ : padicInertiaSubgroup p) (N : ℕ) (x : ℂ_[p]) :
    ‖twistedPowerOperator γ N x - x‖ ≤ ‖twistedPowerOperator γ 1 x - x‖ := by
  induction N with
  | zero => rw [twistedPowerOperator, pow_zero, pow_zero, one_mul, padicInertiaSubgroup_one_smul, sub_self, norm_zero]; exact norm_nonneg _
  | succ N ih =>
    have e : twistedPowerOperator γ (N + 1) x - x = twistedPowerOperator γ N (twistedPowerOperator γ 1 x - x) + (twistedPowerOperator γ N x - x) := by
      rw [twistedPowerOperator_succ, twistedPowerOperator_sub]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
    rw [twistedPowerOperator_norm]

theorem inertiaCyclotomicChar_pow (γ : padicInertiaSubgroup p) (N : ℕ) :
    (inertiaCyclotomicChar p (γ ^ N) : ℤ_[p]) = (inertiaCyclotomicChar p γ : ℤ_[p]) ^ N := by
  rw [map_pow, Units.val_pow_eq_pow_val]

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower
