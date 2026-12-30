import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Blocks

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family
open Matrix Complex

variable {g : ℕ}

def zeta32 : ℂ := exp (2 * Real.pi * I / 32)

theorem isPrimitiveRoot_zeta32 : IsPrimitiveRoot zeta32 32 := by
  simpa [zeta32] using isPrimitiveRoot_exp 32 (by simp)

namespace Series

def kernel (α γ : Fin 4) (a : ZMod 16) : ℂ :=
  if a.val % 4 = α then zeta32 ^ ((2 * a.val - α) * γ : ℤ) else 0

theorem zeta32_ne_zero : zeta32 ≠ 0 := exp_ne_zero _

theorem zpow_congr {m n : ℤ} (h : 32 ∣ m - n) : zeta32 ^ m = zeta32 ^ n := by
  apply eq_of_div_eq_one
  rwa [← zpow_sub₀ zeta32_ne_zero, isPrimitiveRoot_zeta32.zpow_eq_one_iff_dvd]

theorem kernel_intCast (α γ : Fin 4) (k : ℤ) :
    kernel α γ k = if k % 4 = α then zeta32 ^ ((2 * k - α) * γ) else 0 := by
  have := ZMod.val_intCast (n := 16) k
  refine if_congr (by omega) (zpow_congr ?_) rfl
  rw [← sub_mul]
  exact Dvd.dvd.mul_right (by omega) _

theorem kernel_add (α γ : Fin 4) (a : ZMod 16) (m : ℕ) :
    kernel α γ (a + (8 * m : ℕ)) = (-1) ^ (γ * m : ℕ) * kernel α γ a := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [← Int.cast_natCast, ← Int.cast_add, kernel_intCast, kernel_intCast, mul_ite, mul_zero]
  refine if_congr (by omega) ?_ rfl
  rw [← (isPrimitiveRoot_zeta32.pow (a := 16) (b := 2) (by simp) rfl).eq_neg_one_of_two_right,
    ← pow_mul, ← zpow_natCast, ← zpow_add₀ zeta32_ne_zero]
  congr 1
  push_cast
  ring

theorem sum_kernel (a b : ZMod 16) :
    ∑ α, ∑ γ, (kernel α γ a)⁻¹ * kernel α γ b = if a = b then 4 else 0 := by
  rw [Fintype.sum_eq_single ⟨a.val % 4, Nat.mod_lt _ (by simp)⟩ fun α h => by
    simp [kernel, show a.val % 4 ≠ α from fun e => h (Fin.ext e.symm)]]
  split_ifs with h
  · simp [h, kernel, zpow_ne_zero _ zeta32_ne_zero]
  by_cases h4 : b.val % 4 = a.val % 4
  swap
  · simp [kernel, h4]
  trans ∑ γ : Fin 4, (zeta32 ^ (2 * (b.val - a.val) : ℤ)) ^ (γ : ℕ)
  · refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [kernel, h4, ite_true]
    rw [inv_mul_eq_div, ← zpow_sub₀ zeta32_ne_zero, ← zpow_natCast, ← _root_.zpow_mul]
    congr 1
    ring
  have := a.val_lt
  have := b.val_lt
  have := (ZMod.val_injective 16).ne h
  rw [Fin.sum_univ_eq_sum_range, geom_sum_eq, ← zpow_natCast, ← _root_.zpow_mul,
    zpow_congr (n := 0) (by omega)]
  · simp
  · rw [Ne, isPrimitiveRoot_zeta32.zpow_eq_one_iff_dvd]
    omega

theorem zpow_mem {R : Subring ℂ} (h : zeta32 ∈ R) (k : ℤ) : zeta32 ^ k ∈ R := by
  rw [zpow_congr (n := (k % 32).toNat) (by omega), zpow_natCast]
  exact pow_mem h _

end Series

open Series

variable (g) in
def quarterMatrix : Matrix (Quarter g) (Level g 16) ℂ :=
  of fun β a => ∏ i, kernel (β (Fin.castAdd g i)) (β (Fin.natAdd g i)) (a i)

variable (g) in
def levelMatrix : Matrix (Level g 16) (Quarter g) ℂ := of fun a β => 4⁻¹ ^ g * (quarterMatrix g β a)⁻¹

theorem Series.kernel_ne_zero {β a} (h : quarterMatrix g β a ≠ 0) (i : Fin g) :
    kernel (β (Fin.castAdd g i)) (β (Fin.natAdd g i)) (a i) ≠ 0 := by
  rw [quarterMatrix, of_apply, Finset.prod_ne_zero_iff] at h
  exact h i (Finset.mem_univ i)

theorem levelMatrix_mul_quarterMatrix : levelMatrix g * quarterMatrix g = 1 := by
  ext a b
  trans 4⁻¹ ^ g * ∏ i, ∑ α, ∑ γ, (kernel α γ (a i))⁻¹ * kernel α γ (b i)
  · rw [Matrix.mul_apply, ← (Fin.appendEquiv g g).sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.prod_sum, Finset.mul_sum, levelMatrix, quarterMatrix, of_apply,
      Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, mul_assoc]
  · simp [sum_kernel, Finset.prod_ite_zero, Matrix.one_apply, funext_iff]

theorem quarterMatrix_mul_levelMatrix : quarterMatrix g * levelMatrix g = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp [← two_mul, pow_mul]))).1
    levelMatrix_mul_quarterMatrix

@[simp] theorem levelMatrix_quarterMatrix (θ : Level g 16 → ℂ) :
    levelMatrix g *ᵥ quarterMatrix g *ᵥ θ = θ := by
  rw [mulVec_mulVec, levelMatrix_mul_quarterMatrix, one_mulVec]

@[simp] theorem quarterMatrix_levelMatrix (x : Quarter g → ℂ) :
    quarterMatrix g *ᵥ levelMatrix g *ᵥ x = x := by
  rw [mulVec_mulVec, quarterMatrix_mul_levelMatrix, one_mulVec]

theorem quarterMatrix_injective : Function.Injective (quarterMatrix g).mulVec :=
  Function.LeftInverse.injective levelMatrix_quarterMatrix

theorem quarterMatrix_mem {R : Subring ℂ} (h : zeta32 ∈ R) (β a) : quarterMatrix g β a ∈ R := by
  rw [quarterMatrix, of_apply]
  exact R.prod_mem fun _ _ => ite_mem.2 ⟨fun _ => Series.zpow_mem h _, fun _ => R.zero_mem⟩

theorem levelMatrix_mem {R : Subring ℂ} (h : zeta32 ∈ R) (h2 : 2⁻¹ ∈ R) (a β) :
    levelMatrix g a β ∈ R := by
  refine R.mul_mem (R.pow_mem (by convert R.mul_mem h2 h2 using 1; norm_num) _) ?_
  rw [quarterMatrix, of_apply, ← Finset.prod_inv_distrib]
  refine R.prod_mem fun i _ => ?_
  unfold kernel
  split_ifs
  · rw [← _root_.zpow_neg]
    exact Series.zpow_mem h _
  · simp

variable {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem Series.periods_mulVec (x : Fin (g + g) → ℂ) :
    periods Ω *ᵥ x = Ω *ᵥ (fun i => x (Fin.castAdd g i)) + fun i => x (Fin.natAdd g i) := by
  ext i
  simp only [periods, mulVec, dotProduct, Fin.sum_univ_add, of_apply, Fin.append_left,
    Fin.append_right, Pi.add_apply]
  simp [Pi.single_apply]

theorem Series.riemannForm_apply (x y : Fin (g + g) → ℝ) : x ⬝ᵥ riemannForm ℝ g *ᵥ y =
    ∑ i, x (Fin.castAdd g i) * y (Fin.natAdd g i) - ∑ i, x (Fin.natAdd g i) * y (Fin.castAdd g i) := by
  simp only [riemannForm, mulVec, dotProduct, Fin.sum_univ_add, reindex_apply, submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  simp [Matrix.one_apply, sub_eq_add_neg]

theorem quarterMatrix_thetaSeries (hΩ : IsPeriodMatrix Ω) (z : Fin g → ℂ) (β : Quarter g) :
    (quarterMatrix g *ᵥ thetaSeries 16 Ω ((4⁻¹ : ℂ) • z)) β = ∑' m : Fin g → ℤ,
      letI k : Fin g → ℂ := fun i => m i
      letI a : Fin g → ℂ := fun i => ((β (Fin.castAdd g i) : ℕ) / 4 : ℝ)
      letI b : Fin g → ℂ := fun i => ((β (Fin.natAdd g i) : ℕ) / 4 : ℝ)
      exp (Real.pi * I * ((k + a) ⬝ᵥ Ω *ᵥ (k + a) + ((2 : ℂ) • k + a) ⬝ᵥ b + 2 * ((k + a) ⬝ᵥ z))) := by
  have hs (z) : (quarterMatrix g *ᵥ thetaSeries 16 Ω z) β =
      ∑' k, quarterMatrix g β (toLevel 16 k) * thetaTerm 16 Ω z k := by
    simpa [mulVec, dotProduct] using (hasSum_sum (s := Finset.univ) fun a _ =>
      (hasSum_thetaSeries (n := 16) (by simp) hΩ z a).mul_left (quarterMatrix g β a)).tsum_eq.symm
  have hinj : Function.Injective fun (m : Fin g → ℤ) i => 4 * m i + (β (Fin.castAdd g i) : ℕ) :=
    fun m m' h => funext fun i => by simpa using congrFun h i
  rw [hs, ← hinj.tsum_eq]
  · refine tsum_congr fun m => ?_
    have h4 (k : ℤ) (α : Fin 4) : (4 * k + (α : ℕ)) % 4 = (α : ℕ) := by omega
    simp only [quarterMatrix, of_apply, toLevel, kernel_intCast, h4, ite_true, zeta32, ← exp_int_mul,
      ← exp_sum, thetaTerm, ← exp_add]
    congr 1
    set k : Fin g → ℂ := fun i => (4 * m i + (β (Fin.castAdd g i) : ℕ) : ℤ)
    have hk : ((fun i => (m i : ℂ)) + fun i => (((β (Fin.castAdd g i) : ℕ) / 4 : ℝ) : ℂ)) =
        (4⁻¹ : ℂ) • k := by
      ext i
      simp [k]
      ring
    rw [hk, mulVec_smul]
    generalize Ω *ᵥ k = k'
    simp only [dotProduct, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [k]
    ring
  · refine fun k hk => ⟨fun i => k i / 4, funext fun i => ?_⟩
    have := kernel_ne_zero (left_ne_zero_of_mul (Function.mem_support.1 hk)) i
    rw [toLevel, kernel_intCast, ite_ne_right_iff] at this
    dsimp only
    omega

theorem coord_eq_quarterMatrix (hΩ : IsPeriodMatrix Ω) (x : Fin (g + g) → ℝ) :
    letI z := periods Ω *ᵥ fun i => (x i : ℂ)
    coord Ω x = exp (Real.pi * I * ((fun i => (x (Fin.castAdd g i) : ℂ)) ⬝ᵥ z)) •
      quarterMatrix g *ᵥ thetaSeries 16 Ω ((4⁻¹ : ℂ) • z) := by
  ext β
  rw [Pi.smul_apply, quarterMatrix_thetaSeries hΩ, coord, theta, smul_eq_mul, ← tsum_mul_left,
    ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [← exp_add, Series.periods_mulVec, Series.riemannForm_apply]
  congr 1
  set k := (fun i => (m i : ℂ)) + fun i => (((β (Fin.castAdd g i) : ℕ) / 4 : ℝ) : ℂ)
  set u : Fin g → ℂ := fun i => x (Fin.castAdd g i)
  have hk : ((fun i => (m i : ℂ)) + fun i =>
      (((x + fun i => ((β i : ℕ) : ℝ) / 4) (Fin.castAdd g i) : ℝ) : ℂ)) = k + u := by
    ext i
    simp [k, u]
    ring
  rw [hk, mulVec_add Ω k, add_dotProduct k, dotProduct_add u, dotProduct_mulVec u Ω k,
    ← mulVec_transpose, hΩ.1.eq]
  generalize Ω *ᵥ k = k'
  generalize Ω *ᵥ u = u'
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [k, u]
  ring

theorem null_eq_quarterMatrix (hΩ : IsPeriodMatrix Ω) :
    null Ω = quarterMatrix g *ᵥ thetaSeries 16 Ω 0 := by
  simpa [null, ← Pi.zero_def] using coord_eq_quarterMatrix hΩ 0

def quarterClass (β : Quarter g) : (Fin g → ZMod 2) × (Fin g → ZMod 2) :=
  (fun i => (β (Fin.castAdd g i) : ℕ), fun i => (β (Fin.natAdd g i) : ℕ))

theorem quarterClass_surjective : Function.Surjective (quarterClass (g := g)) := by
  choose f hf using (by decide : ∀ c : ZMod 2, ∃ α : Fin 4, (α : ℕ) = c)
  exact fun κ => ⟨Fin.append (f ∘ κ.1) (f ∘ κ.2), by
    simp only [quarterClass, Fin.append_left, Fin.append_right, Function.comp, hf]⟩

theorem quarterClass_eq_iff {β β' : Quarter g} :
    quarterClass β' = quarterClass β ↔ ∃ δ, β' = β + δ + δ := by
  have : ∀ α α' : Fin 4, ((α' : ℕ) : ZMod 2) = (α : ℕ) ↔ ∃ δ, α' = α + δ + δ := by decide
  simp only [quarterClass, Prod.ext_iff, funext_iff, this]
  exact (Fin.forall_fin_add fun i => ∃ δ, β' i = β i + δ + δ).symm.trans Classical.skolem

theorem quarterMatrix_add_shift (β : Quarter g) (a η) :
    quarterMatrix g β (a + shift 16 8 η) = charSign (quarterClass β).2 η * quarterMatrix g β a := by
  simp only [quarterMatrix, of_apply, Pi.add_apply, shift, kernel_add, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [neg_one_pow_eq_pow_mod_two, ← ZMod.val_natCast, charSign]
  congr 3
  simp [quarterClass, dotProduct]

theorem parity_of_quarterMatrix_ne_zero {β : Quarter g} {a} (h : quarterMatrix g β a ≠ 0) :
    parity a = (quarterClass β).1 := by
  ext i
  have := (ite_ne_right_iff.1 (kernel_ne_zero h i)).1
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by omega)

theorem quarterMatrix_classPart (θ : Level g 16 → ℂ) (c χ β) :
    (quarterMatrix g *ᵥ classPart θ c χ) β =
      if quarterClass β = (c, χ) then 2 ^ g * (quarterMatrix g *ᵥ θ) β else 0 := by
  have h (a) : quarterMatrix g β a * classPart θ c χ a = if (quarterClass β).1 = c then
      ∑ η, charSign η ((quarterClass β).2 + χ) *
        (quarterMatrix g β (a + shift 16 8 η) * θ (a + shift 16 8 η)) else 0 := by
    simp only [quarterMatrix_add_shift]
    by_cases h : quarterMatrix g β a = 0
    · simp [h]
    rw [classPart_apply, parity_of_quarterMatrix_ne_zero h, mul_ite, mul_zero, Finset.mul_sum]
    refine if_congr .rfl (Finset.sum_congr rfl fun η _ => ?_) rfl
    rw [charSign_comm η, charSign_add_left]
    linear_combination -(quarterMatrix g β a * charSign χ η * θ (a + shift 16 8 η)) *
      charSign_mul_self (R := ℂ) (quarterClass β).2 η
  have hsum (b) : ∑ a, quarterMatrix g β (a + b) * θ (a + b) = ∑ a, quarterMatrix g β a * θ a :=
    Fintype.sum_equiv (.addRight b) _ _ fun _ => rfl
  simp only [mulVec, dotProduct, h, Finset.sum_ite_irrel, Prod.ext_iff, ite_and]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hsum, ← Finset.sum_mul, sum_charSign, add_eq_zero_iff_eq_neg,
    ZModModule.neg_eq_self]

theorem classPart_eq_sum_quarter {R : Subring ℂ} (h : zeta32 ∈ R) (h2 : 2⁻¹ ∈ R) (β : Quarter g) (a) :
    ∃ r : Quarter g → R, ∀ θ, classPart θ (quarterClass β).1 (quarterClass β).2 a =
      ∑ δ, r δ * (quarterMatrix g *ᵥ θ) (β + δ + δ) := by
  suffices (fun θ => classPart θ (quarterClass β).1 (quarterClass β).2 a) ∈
      Submodule.span R (Set.range fun δ θ => (quarterMatrix g *ᵥ θ) (β + δ + δ)) from
    ((Submodule.mem_span_range_iff_exists_fun R).1 this).imp fun r hr θ => by
      simpa [Subring.smul_def] using (congrFun hr θ).symm
  convert Submodule.sum_smul_mem (R := R) _ (t := {β' | quarterClass β' = quarterClass β})
    (f := fun β' θ => (quarterMatrix g *ᵥ θ) β') (fun β' => ⟨_, levelMatrix_mem h h2 a β'⟩ * 2 ^ g)
    fun β' hβ => ?_ using 1
  · ext θ
    rw [← levelMatrix_quarterMatrix (classPart θ _ _), mulVec, dotProduct, Finset.sum_apply]
    simp [-mulVec_mulVec, quarterMatrix_classPart, Finset.sum_filter, Subring.smul_def, mul_assoc,
      show ((2 : R) : ℂ) = 2 from rfl]
  · obtain ⟨δ, rfl⟩ := quarterClass_eq_iff.1 (Finset.mem_filter.1 hβ).2
    exact Submodule.subset_span ⟨δ, rfl⟩

theorem isNondegenerate_iff_quarter {θ : Level g 16 → ℂ} :
    IsNondegenerate θ ↔ ∀ β, ∃ δ, (quarterMatrix g *ᵥ θ) (β + δ + δ) ≠ 0 := by
  rw [isNondegenerate_iff, ← Prod.forall', quarterClass_surjective.forall]
  refine forall_congr' fun β => (Function.ne_iff (f₂ := (0 : Level g 16 → ℂ))).symm.trans ?_
  rw [← quarterMatrix_injective.ne_iff, Function.ne_iff]
  simp [quarterMatrix_classPart, quarterClass_eq_iff]

variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])

def Series.integers : Subring ℂ := (NormedField.valuation (K := ℂ_[p])).integer.comap ι

theorem Series.mem_integers {x : ℂ} : x ∈ integers ι ↔ ‖ι x‖ ≤ 1 := .rfl

theorem Series.norm_natCast {b : ℕ} (h : ¬p ∣ b) : ‖ι b‖ = 1 := by
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
    Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 h

theorem Series.norm_two (hp : p ≠ 2) : ‖ι 2‖ = 1 :=
  Series.norm_natCast ι (b := 2) (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 hp)

theorem Series.norm_mulVec_le {m n : Type} [Fintype m] [Fintype n] {M : Matrix m n ℂ}
    (h : ∀ i j, M i j ∈ integers ι) (v : n → ℂ) : ‖ι ∘ (M *ᵥ v)‖ ≤ ‖ι ∘ v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  simp only [Function.comp_apply, mulVec, dotProduct, map_sum, map_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ =>
    (norm_mul_le_of_le ((mem_integers ι).1 (h i j)) (norm_le_pi_norm (ι ∘ v) j)).trans_eq (one_mul _)

theorem norm_quarterMatrix_mulVec (hp : p ≠ 2) (θ : Level g 16 → ℂ) :
    ‖ι ∘ (quarterMatrix g *ᵥ θ)‖ = ‖ι ∘ θ‖ := by
  have h : zeta32 ∈ integers ι := (mem_integers ι).2
    ((isPrimitiveRoot_zeta32.map_of_injective ι.injective).isOfFinOrder (by simp)).norm_eq_one.le
  refine (Series.norm_mulVec_le ι (quarterMatrix_mem h) θ).antisymm ?_
  simpa only [levelMatrix_quarterMatrix] using Series.norm_mulVec_le ι
    (levelMatrix_mem h (by simp [mem_integers, Series.norm_two ι hp])) (quarterMatrix g *ᵥ θ)

theorem sameReduction_quarterMatrix (hp : p ≠ 2) (θ θ' : Level g 16 → ℂ) :
    SameReduction ι (quarterMatrix g *ᵥ θ) (quarterMatrix g *ᵥ θ') ↔ SameReduction ι θ θ' := by
  simp only [SameReduction, ← mulVec_smul, ← mulVec_sub, norm_quarterMatrix_mulVec ι hp]

theorem sameReduction_null (hp : p ≠ 2) {Ω'} (hΩ : IsPeriodMatrix Ω) (hΩ' : IsPeriodMatrix Ω') :
    SameReduction ι (null Ω) (null Ω') ↔
      SameReduction ι (thetaSeries 16 Ω 0) (thetaSeries 16 Ω' 0) := by
  rw [null_eq_quarterMatrix hΩ, null_eq_quarterMatrix hΩ', sameReduction_quarterMatrix ι hp]

theorem Series.exists_norm_eq {κ : Type} [Fintype κ] [Nonempty κ] (v : κ → ℂ) :
    ∃ i, ‖ι (v i)‖ = ‖ι ∘ v‖ :=
  (Finite.exists_max fun i => ‖ι (v i)‖).imp fun i hi =>
    (norm_le_pi_norm (ι ∘ v) i).antisymm ((pi_norm_le_iff_of_nonempty _).2 hi)

theorem norm_classPart_quarterClass (hp : p ≠ 2) (θ : Level g 16 → ℂ) (β : Quarter g) :
    ‖ι ∘ classPart θ (quarterClass β).1 (quarterClass β).2‖ =
      ‖ι ∘ fun δ => (quarterMatrix g *ᵥ θ) (β + δ + δ)‖ := by
  rw [← norm_quarterMatrix_mulVec ι hp]
  refine eq_of_forall_ge_iff fun r => ?_
  simp only [pi_norm_le_iff_of_nonempty, Function.comp, quarterMatrix_classPart, Prod.mk.eta,
    quarterClass_eq_iff]
  refine ⟨fun h δ => ?_, fun h β' => ?_⟩
  · have : ∃ δ', β + δ + δ = β + δ' + δ' := ⟨δ, rfl⟩
    simpa [Series.norm_two ι hp, this] using h (β + δ + δ)
  split_ifs with hδ
  · obtain ⟨δ, rfl⟩ := hδ
    simpa [Series.norm_two ι hp] using h δ
  · simpa using (norm_nonneg _).trans (h 0)

theorem hasGoodReduction_iff_classPart (hp : p ≠ 2) (hΩ : IsPeriodMatrix Ω) :
    HasGoodReduction ι Ω ↔
      ∀ c χ, ‖ι ∘ classPart (thetaSeries 16 Ω 0) c χ‖ = ‖ι ∘ thetaSeries 16 Ω 0‖ := by
  rw [← Prod.forall', quarterClass_surjective.forall]
  refine forall_congr' fun β => ?_
  rw [norm_classPart_quarterClass ι hp, ← norm_quarterMatrix_mulVec ι hp, ← null_eq_quarterMatrix hΩ]
  refine ⟨fun h => le_antisymm ?_ ?_, fun h β' => ?_⟩
  · exact (pi_norm_le_iff_of_nonempty _).2 fun δ => norm_le_pi_norm (ι ∘ null Ω) _
  · exact (pi_norm_le_iff_of_nonempty _).2 fun β' => (h β').elim fun δ hδ =>
      hδ.trans (norm_le_pi_norm (ι ∘ fun δ => null Ω (β + δ + δ)) δ)
  · exact (Series.exists_norm_eq ι fun δ => null Ω (β + δ + δ)).imp fun δ hδ =>
      (norm_le_pi_norm (ι ∘ null Ω) β').trans (hδ.trans h).ge

end MainClauses.AnabelianReciprocity.ProP.Family
