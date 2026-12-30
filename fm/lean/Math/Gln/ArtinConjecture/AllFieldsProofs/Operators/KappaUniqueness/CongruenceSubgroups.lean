import Gln.ArtinConjecture.AllFieldsProofs.Operators.KappaUniqueness.TestFunctions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Function Topology Filter
namespace KappaUniqueness
open ArtinAllFields.EF.Op ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_unit (z : (Z2 p)ˣ) : ‖(z : Z2 p)‖ = 1 := by
  have h1 : ‖(z : Z2 p)‖ ≤ 1 := (z : Z2 p).2.2
  have h2 : ‖((z⁻¹ : (Z2 p)ˣ) : Z2 p)‖ ≤ 1 := ((z⁻¹ : (Z2 p)ˣ) : Z2 p).2.2
  have e : ‖(z : Z2 p)‖ * ‖((z⁻¹ : (Z2 p)ˣ) : Z2 p)‖ = 1 := by
    rw [← norm_mul, Units.mul_inv, norm_one]
  nlinarith [norm_nonneg (z : Z2 p), norm_nonneg ((z⁻¹ : (Z2 p)ˣ) : Z2 p)]

variable (p) in
def PrincipalUnitSubgroup₂ (n : ℕ) : OpenSubgroup (Z2 p)ˣ where
  carrier := {z | ‖(z : Z2 p) - 1‖ ≤ eps p n}
  mul_mem' := fun {z w} hz hw => by
    change ‖((z * w : (Z2 p)ˣ) : Z2 p) - 1‖ ≤ eps p n
    rw [Units.val_mul, show (z : Z2 p) * w - 1 = ((z : Z2 p) - 1) * w + ((w : Z2 p) - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hw)
    rw [norm_mul, norm_unit, mul_one]; exact hz
  one_mem' := by
    change ‖((1 : (Z2 p)ˣ) : Z2 p) - 1‖ ≤ eps p n
    simp [eps_nonneg]
  inv_mem' := fun {z} hz => by
    change ‖((z⁻¹ : (Z2 p)ˣ) : Z2 p) - 1‖ ≤ eps p n
    rw [show ((z⁻¹ : (Z2 p)ˣ) : Z2 p) - 1 = ((z⁻¹ : (Z2 p)ˣ) : Z2 p) * (1 - (z : Z2 p)) by
      rw [mul_sub, mul_one, Units.inv_mul]]
    rw [norm_mul, norm_unit, one_mul, norm_sub_rev]; exact hz
  isOpen' := by
    have := IsUltrametricDist.isOpen_closedBall (1 : Z2 p) (zpow_pos (by exact_mod_cast hp.1.pos : (0 : ℝ) < p) (-(n : ℤ))).ne'
    convert this.preimage Units.continuous_val using 1
    ext z; simp [Metric.mem_closedBall, dist_eq_norm, eps]

theorem mem_congruenceSubgroup_iff_norm {n : ℕ} {z : (Z2 p)ˣ} : z ∈ PrincipalUnitSubgroup₂ p n ↔ ‖(z : Z2 p) - 1‖ ≤ eps p n := Iff.rfl

theorem eps_lt {r : ℝ} (hr : 0 < r) : ∃ n₀ : ℕ, ∀ n ≥ n₀, eps p n < r := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.1.one_lt : (1 : ℝ) < p))
  have hk' : eps p k < r := by simpa [eps, _root_.zpow_neg, zpow_natCast, inv_pow] using hk
  refine ⟨k, fun n hn => lt_of_le_of_lt ?_ hk'⟩
  show (p : ℝ) ^ (-(n : ℤ)) ≤ (p : ℝ) ^ (-(k : ℤ))
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.1.one_lt.le : (1 : ℝ) ≤ p) (by omega : -(n : ℤ) ≤ -(k : ℤ))

theorem exists_congruenceSubgroup_subset {V : Set (Z2 p)ˣ} (hV : V ∈ 𝓝 1) : ∃ n₀ : ℕ, ∀ n ≥ n₀, (PrincipalUnitSubgroup₂ p n : Set (Z2 p)ˣ) ⊆ V := by
  rw [Units.isOpenEmbedding_val.isInducing.nhds_eq_comap, Units.val_one] at hV
  obtain ⟨t, ht, hts⟩ := hV
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
  obtain ⟨n₀, hn₀⟩ := eps_lt (p := p) hr
  refine ⟨n₀, fun n hn z hz => hts (hrt ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact (mem_congruenceSubgroup_iff_norm.1 hz).trans_lt (hn₀ n hn)

theorem exists_congruenceSubgroup_prod_le (U : OpenSubgroup ((Z2 p)ˣ × (Z2 p)ˣ)) : ∃ n₀ : ℕ, ∀ n ≥ n₀, (PrincipalUnitSubgroup₂ p n).prod (PrincipalUnitSubgroup₂ p n) ≤ U := by
  obtain ⟨V₁, h₁, V₂, h₂, hV⟩ := mem_nhds_prod_iff.1 (U.isOpen.mem_nhds U.one_mem)
  obtain ⟨n₁, k₁⟩ := exists_congruenceSubgroup_subset h₁
  obtain ⟨n₂, k₂⟩ := exists_congruenceSubgroup_subset h₂
  refine ⟨max n₁ n₂, fun n hn z hz => hV ⟨k₁ n (le_of_max_le_left hn) hz.1, k₂ n (le_of_max_le_right hn) hz.2⟩⟩

theorem norm_ofQuadraticIntegers_sub_one {𝔈 : Curve p} {K : PField p} (F : Model 𝔈 K) (u : Z2 p) :
    ‖ofUnramifiedQuadraticIntegers F u - 1‖ = ‖u - 1‖ := by
  rw [← map_one (ofUnramifiedQuadraticIntegers F), ← map_sub]; rfl

end KappaUniqueness
