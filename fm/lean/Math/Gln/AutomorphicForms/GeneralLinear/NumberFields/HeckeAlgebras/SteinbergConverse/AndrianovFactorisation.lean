import Gln.AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.BlockTriangularCosets

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.GodementJacquet (hh HasModerateGrowthOfOrder)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
namespace Fac
open GeneralLinearForms.Proofs₂.SymmetricHeckeCosets (tI)
variable {v : Pl k} {ϖ : (v.adicCompletion k)ˣ}

def ga (a : (v.adicCompletion k)ˣ) (b : Fin n → v.adicCompletion k) (x : X v n) : X v (n + 1) := ↑(pm a (b ᵥ* x.out.val) x.out)
theorem ga_eq_pm_iff {a} {b b' : Fin n → _} {x : X v n} {t : AdicGeneralLinear v n} : ga a b x = ↑(pm a b' t) ↔ ‖(a⁻¹).val • (b' - b ᵥ* t.val)‖ ≤ 1 ∧ x = t := by
  rw [ga, blockTriangular_coset_eq_iff, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel_left, QuotientGroup.out_eq']
theorem blockTriangularCoset_mk (a) (b : Fin n → _) (t : AdicGeneralLinear v n) : ga a b ↑t = ↑(pm a (b ᵥ* t.val) t) := ga_eq_pm_iff.2 ⟨by simp, rfl⟩

theorem or_succ (h : Unif v ϖ) {j : ℕ} (hj : j ≤ n) (y : X v (n + 1)) : y ∈ BlockTriangularCosetSet (n + 1) ϖ (j + 1) ↔
    (∃ x ∈ BlockTriangularCosetSet n ϖ (j + 1), ga 1 0 x = y) ∨ ∃ c, ∃ x ∈ BlockTriangularCosetSet n ϖ j, ga ϖ (rp c) x = y := by
  constructor
  · intro hy
    obtain ⟨u, hu, hU, I, hI, rfl⟩ := or_uni h (by omega) hy
    obtain ⟨b, t, rfl⟩ := exists_eq_blockTriangular_of_unipotent hU
    obtain ⟨hb, ht⟩ := blockTriangular_mem_maximalCompact_iff.1 hu
    rw [card_tail] at hI
    rw [uniformizerDiagonal_eq_blockTriangular, blockTriangular_mul₄, one_mul, smul_zero, zero_add]
    split_ifs at hI ⊢
    · obtain ⟨c, hc⟩ := exists_residueLift_congr h (vm1 hb (mem_integral_iff_norm_le_one₂.1 ht).2)
      refine Or.inr ⟨c, _, ⟨t, ht, tail I, by omega, rfl⟩, ga_eq_pm_iff.2 ⟨?_, rfl⟩⟩
      have := vm1 (vm1 hc (mem_integral_iff_norm_le_one₂.1 ht).1) (norm_tI_le_one h (tail I))
      rwa [smul_vecMul, smul_vecMul, sub_vecMul, vecMul_vecMul, Units.inv_mul, vecMul_one, sub_vecMul, vecMul_vecMul] at this
    · exact Or.inl ⟨_, ⟨t, ht, tail I, hI, rfl⟩, ga_eq_pm_iff.2 ⟨by simpa using vm1 hb (norm_tI_le_one h (tail I)), rfl⟩⟩
  · rintro (⟨_, ⟨κ, hκ, I, hI, rfl⟩, rfl⟩ | ⟨c, _, ⟨κ, hκ, I, hI, rfl⟩, rfl⟩)
    · obtain ⟨J, rfl, h0⟩ := ex_tail I False
      refine ⟨pm 1 0 κ, blockTriangular_mem_maximalCompact_iff.2 ⟨by simp, hκ⟩, J, by simpa [card_tail, h0] using hI, ?_⟩
      rw [blockTriangularCoset_mk, uniformizerDiagonal_eq_blockTriangular, blockTriangular_mul₄]; simp [h0]
    · obtain ⟨J, rfl, h0⟩ := ex_tail I True
      refine ⟨pm 1 (rp c ᵥ* κ.val) κ, blockTriangular_mem_maximalCompact_iff.2 ⟨vm1 (norm_auxiliary_le_one c) (mem_integral_iff_norm_le_one₂.1 hκ).1, hκ⟩, J, by simpa [card_tail, h0] using hI, ?_⟩
      rw [blockTriangularCoset_mk, uniformizerDiagonal_eq_blockTriangular, blockTriangular_mul₄]; simp [h0]

variable (n ϖ) in
def AndrianovCosetFinset (j : ℕ) : Finset (X v n) := (or_fin (ϖ := ϖ) j).toFinset
theorem mem_of {j : ℕ} {x : X v n} : x ∈ AndrianovCosetFinset n ϖ j ↔ x ∈ BlockTriangularCosetSet n ϖ j := Set.Finite.mem_toFinset _

theorem sum_succ (h : Unif v ϖ) {j : ℕ} (hj : j ≤ n) (θ : X v (n + 1) → ℂ) : (q v : ℂ) ^ j * ∑ y ∈ AndrianovCosetFinset (n + 1) ϖ (j + 1), θ y =
    q v ^ j * ∑ x ∈ AndrianovCosetFinset n ϖ (j + 1), θ (ga 1 0 x) + ∑ c, ∑ x ∈ AndrianovCosetFinset n ϖ j, θ (ga ϖ (rp c) x) := by
  let β : (Fin n → F v) × X v n → X v (n + 1) := fun p => ga ϖ (rp p.1) p.2
  have e : AndrianovCosetFinset (n + 1) ϖ (j + 1) = (AndrianovCosetFinset n ϖ (j + 1)).image (ga 1 0) ∪ (Finset.univ ×ˢ AndrianovCosetFinset n ϖ j).image β := by
    ext y; simp [mem_of, or_succ h hj, β]
  rw [e, Finset.sum_union, mul_add, Finset.sum_image, ← Finset.sum_product' (f := fun c x => θ (β (c, x))), Finset.sum_comp θ β, Finset.mul_sum (Finset.image β _)]
  · congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨⟨c₀, _⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    have hx := (Finset.mem_product.1 hp).2
    obtain ⟨κ, hκ, I, rfl, rfl⟩ := mem_of.1 hx
    rw [nsmul_eq_mul, ← ofReal_pow, ← count h hκ I c₀, ofReal_natCast]
    congr 2
    refine ((Finset.card_product _ {((κ * tI ϖ I : AdicGeneralLinear v n) : X v n)}).trans (mul_one _)).symm.trans (congrArg _ ?_)
    ext ⟨c, x⟩
    simp only [β, blockTriangularCoset_mk, ga_eq_pm_iff, sub_vecMul, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => ⟨h.2 ▸ hx, h⟩, fun h => h.2⟩
  · intro x _ x' _ e
    exact (ga_eq_pm_iff.1 e).2.trans (QuotientGroup.out_eq' _)
  · refine Finset.disjoint_left.2 fun y h1 h2 => ?_
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨p, -, e⟩ := Finset.mem_image.1 h2
    have := norm_le_one_of_blockTriangular_coset_eq e
    rw [mul_one, Units.val_inv_eq_inv_val, norm_inv, nrm h, inv_inv] at this
    exact this.not_gt (q1 v)

theorem hk_eq {H : Type} [Group H] (ι : AdicGeneralLinear v n →* H) {j : ℕ} (φ : H → ℂ) (g : H) :
    (if j ≤ n then hk v ι (blockScalarDiagonal j ϖ) φ else 0) g = ∑ x ∈ AndrianovCosetFinset n ϖ j, φ (g * ι x.out) := by
  split_ifs with h
  · rw [hk, or_eq h, finsum_mem_eq_finite_toFinset_sum _ (or_fin j)]; rfl
  · simp [AndrianovCosetFinset, or_empty (not_le.1 h)]
theorem fix_out {φ : AdicGeneralLinear v n → ℂ} (h : Fix v (.id _) (KO v n) φ) (g t : AdicGeneralLinear v n) : φ (g * (t : X v n).out) = φ (g * t) := by
  obtain ⟨κ, e⟩ := QuotientGroup.mk_out_eq_mul (KO v n) t
  rw [e, ← mul_assoc]; exact h _ κ.2 _
theorem blockTriangular_residueLift_injective : Function.Injective fun c : Fin n → F v => pm ϖ (rp c) 1 := fun _ _ e => funext fun i =>
  Proofs₂.CompletedIntegersResidueField.rep_inj v (Subtype.ext (congrArg (fun x : AdicGeneralLinear v (n + 1) => x.val 0 i.succ) e))
variable (n ϖ) in
def B : Finset (AdicGeneralLinear v (n + 1)) := Finset.univ.image fun c => pm ϖ (rp c) 1
variable (n ϖ) in
def A : Module.End ℂ (AdicGeneralLinear v (n + 1) → ℂ) where
  toFun F y := ∑ x ∈ B n ϖ, F (y * x)
  map_add' _ _ := funext fun _ => Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ => (Finset.mul_sum ..).symm
variable (ϖ) in
def T (j : ℕ) (φ : AdicGeneralLinear v (n + 1) → ℂ) : AdicGeneralLinear v (n + 1) → ℂ := if j ≤ n then hk v (low v) (blockScalarDiagonal j ϖ) φ else 0
theorem T_succ (h : Unif v ϖ) {j : ℕ} (hj : j ≤ n) {φ : AdicGeneralLinear v (n + 1) → ℂ} (hφ : Fix v (.id _) (KO v (n + 1)) φ) (g) :
    (q v : ℂ) ^ j * hk v (.id _) (blockScalarDiagonal (j + 1) ϖ) φ g = q v ^ j * T ϖ (j + 1) φ g + A n ϖ (T ϖ j φ) g := by
  have e := hk_eq (ϖ := ϖ) (.id _) (j := j + 1) φ g
  rw [if_pos (by omega)] at e
  refine (congrArg _ e).trans ((sum_succ h hj fun y => φ (g * y.out)).trans ?_)
  change _ = _ + ∑ x ∈ B n ϖ, _
  rw [B, Finset.sum_image blockTriangular_residueLift_injective.injOn]
  simp only [T, hk_eq, ga, fix_out hφ, low_eq, mul_assoc, blockTriangular_mul₄, zero_vecMul, mul_one, one_mul, smul_zero, zero_add]
theorem T_zero {φ : AdicGeneralLinear v (n + 1) → ℂ} (hφ : Fix v (.id _) (KO v (n + 1)) φ) : T ϖ 0 φ = φ := funext fun g => by
  have t1 : tI ϖ (∅ : Finset (Fin n)) = 1 := Units.ext (by simp [tI, dg])
  have e : AndrianovCosetFinset n ϖ 0 = {((1 : AdicGeneralLinear v n) : X v n)} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_of.2 ⟨1, one_mem _, ∅, rfl, by rw [t1, mul_one]⟩, fun x hx => ?_⟩
    obtain ⟨κ, hκ, I, hI, rfl⟩ := mem_of.1 hx
    rw [Finset.card_eq_zero.1 hI, t1, QuotientGroup.eq]; simpa using hκ
  obtain ⟨κ, e'⟩ := QuotientGroup.mk_out_eq_mul (KO v n) 1
  rw [T, hk_eq, e, Finset.sum_singleton, e', one_mul, low_eq]
  exact hφ _ (blockTriangular_mem_maximalCompact_iff.2 ⟨by simp, κ.2⟩) g
theorem B_le (h : Unif v ϖ) {x} (hx : x ∈ B n ϖ) : ∀ a b, ‖x.val a b‖ ≤ 1 := by
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
  exact norm_blockTriangularMatrix_le_one_iff.2 ⟨norm_uniformizer_le_one h, norm_auxiliary_le_one c, Arcs.AdelicMatrixHeights.norm_one_le⟩
theorem A_congr (h : Unif v ϖ) {F F' : AdicGeneralLinear v (n + 1) → ℂ} (e : ∀ g, ‖lastRow₄ g‖ ≤ 1 → F g = F' g) (i : ℕ) :
    ∀ g, ‖lastRow₄ g‖ ≤ 1 → (A n ϖ ^ i) F g = (A n ϖ ^ i) F' g := by
  induction i with
  | zero => exact e
  | succ i ih =>
    intro g hg
    rw [pow_succ']
    refine Finset.sum_congr rfl fun x hx => ih _ ?_
    rw [(reductionTheory_matrix_holds _ _).lrow]; exact vm1 hg (B_le h hx)
theorem main (h : Unif v ϖ) {a : Multiset ℂ} {φ : AdicGeneralLinear v (n + 1) → ℂ} (hφ : Fix v (.id _) (KO v (n + 1)) φ)
    (h1 : ∀ g : AdicGeneralLinear v (n + 1), ‖lastRow₄ g‖ ≤ 1 → Eq1At v (.id _) a φ g) {g} (hg : ‖lastRow₄ g‖ ≤ 1) (j : ℕ) : j ≤ n + 1 → ∀ i,
    q v ^ j.choose 2 * (A n ϖ ^ i) (T ϖ j φ) g = ∑ l ∈ Finset.range (j + 1), (-1) ^ l * √(q v) ^ ((j - l) * n) * a.esymm (j - l) * (A n ϖ ^ (i + l)) φ g := by
  induction j with
  | zero => intro _ i; simp [T_zero hφ, Multiset.esymm]
  | succ j ih =>
    intro hj i
    have s : (q v : ℂ) = √(q v) ^ 2 := by rw [← ofReal_pow, Real.sq_sqrt (zero_le_one.trans (q1 v).le)]
    have e := A_congr h (F := (q v ^ j * (√(q v) ^ ((j + 1) * (n - j)) * a.esymm (j + 1)) : ℂ) • φ) (F' := (q v ^ j : ℂ) • T ϖ (j + 1) φ + A n ϖ (T ϖ j φ))
      (fun g hg => by
        have := T_succ h (show j ≤ n by omega) hφ g
        rwa [h1 g hg ϖ h _ hj, Nat.add_sub_add_right, ← mul_assoc] at this) i g hg
    rw [map_add, map_smul, map_smul, ← Module.End.mul_apply, ← pow_succ] at e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    have ih := ih (by omega) (i + 1)
    have c : (j + 1).choose 2 = j.choose 2 + j := by rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    have p : (q v : ℂ) ^ j.choose 2 * q v ^ j * √(q v) ^ ((j + 1) * (n - j)) = √(q v) ^ ((j + 1) * n) := by
      rw [← pow_add, ← c, s, ← pow_mul, ← pow_add, Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd, ← mul_add]
      congr 2; omega
    rw [Finset.sum_range_succ', c, pow_add]
    simp only [Nat.add_sub_add_right, pow_succ (-1 : ℂ), mul_neg, neg_mul, mul_one, Finset.sum_neg_distrib, ← add_assoc, add_right_comm i _ 1, ← ih,
      pow_zero, one_mul, Nat.sub_zero, add_zero, ← p]
    linear_combination -(q v : ℂ) ^ j.choose 2 * e
end Fac

open Fac in
theorem s_fac (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] : St_fac k := by
  intro v n ϖ h
  refine ⟨B n ϖ, ?_, fun x hx => ⟨?_, (pi_norm_le_iff_of_nonneg zero_le_one).2 (B_le h hx 0), ?_⟩, fun a φ hφ h1 g hg i j hj => ?_⟩
  · rw [B, Finset.card_image_of_injective _ blockTriangular_residueLift_injective, ← card_F]; simp
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx; rfl
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    intro i hi
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [pm, one_apply, Pi.single_apply, eq_comm]
  · have := main h hφ h1 hg j hj i
    simp only [Module.End.pow_apply] at this
    refine Eq.trans ?_ this
    rw [T]
    split_ifs
    · rfl
    · rw [← Module.End.pow_apply, map_zero, Pi.zero_apply, mul_zero]

end GeneralLinearForms.Steinberg
