import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.LinearAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction
open scoped Classical Matrix
open AutomorphyLiftingStatement (Ql)

variable {p : ℕ} [Fact p.Prime]

theorem mem_padicIntegers_iff_norm_le_one₄ (x : Ql p) : x ∈ AutomorphyLiftingStatement.Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def]; rfl

abbrev Res (p : ℕ) [Fact p.Prime] : Type := IsLocalRing.ResidueField (AutomorphyLiftingStatement.Ol p)

def rd (x : Ql p) : Res p := if h : x ∈ AutomorphyLiftingStatement.Ol p then IsLocalRing.residue (AutomorphyLiftingStatement.Ol p) ⟨x, h⟩ else 0

theorem reduction_eq_residue₂ {x : Ql p} (h : ‖x‖ ≤ 1) : rd x = IsLocalRing.residue (AutomorphyLiftingStatement.Ol p) ⟨x, (mem_padicIntegers_iff_norm_le_one₄ x).2 h⟩ :=
  dif_pos ((mem_padicIntegers_iff_norm_le_one₄ x).2 h)

theorem reduction_add₃ {x y : Ql p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : rd (x + y) = rd x + rd y := by
  rw [reduction_eq_residue₂ hx, reduction_eq_residue₂ hy, reduction_eq_residue₂ ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)), ← map_add]
  rfl

theorem reduction_mul₅ {x y : Ql p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : rd (x * y) = rd x * rd y := by
  rw [reduction_eq_residue₂ hx, reduction_eq_residue₂ hy, reduction_eq_residue₂ (by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy), ← map_mul]
  rfl

theorem reduction_neg₃ {x : Ql p} (hx : ‖x‖ ≤ 1) : rd (-x) = -rd x := by
  rw [reduction_eq_residue₂ hx, reduction_eq_residue₂ (by rwa [norm_neg]), ← map_neg]
  rfl

theorem reduction_sub₂ {x y : Ql p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : rd (x - y) = rd x - rd y := by
  rw [sub_eq_add_neg, reduction_add₃ hx (by rwa [norm_neg]), reduction_neg₃ hy, ← sub_eq_add_neg]

theorem reduction_zero₅ : rd (0 : Ql p) = 0 := by
  rw [reduction_eq_residue₂ (by simp)]; exact map_zero _

theorem reduction_one₄ : rd (1 : Ql p) = 1 := by
  rw [reduction_eq_residue₂ (by simp)]; exact map_one _

theorem norm_natCast_le (m : ℕ) : ‖(m : Ql p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ m

theorem reduction_natCast₂ (m : ℕ) : rd (m : Ql p) = m := by
  induction m with
  | zero => simpa using reduction_zero₅
  | succ m ih => rw [Nat.cast_succ, Nat.cast_succ, reduction_add₃ (norm_natCast_le m) norm_one.le, ih, reduction_one₄]

theorem reduction_sum₂ {α : Type*} (s : Finset α) (f : α → Ql p) (h : ∀ a ∈ s, ‖f a‖ ≤ 1) :
    rd (∑ a ∈ s, f a) = ∑ a ∈ s, rd (f a) := by
  induction s using Finset.induction_on with
  | empty => simpa using reduction_zero₅
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, reduction_add₃ (h a (Finset.mem_insert_self a s))
      (sum_le_one _ _ fun b hb => h b (Finset.mem_insert_of_mem hb)), ih fun b hb => h b (Finset.mem_insert_of_mem hb)]

theorem norm_lt_one_iff {x : Ql p} (hx : ‖x‖ ≤ 1) : rd x = 0 ↔ ‖x‖ < 1 := by
  rw [reduction_eq_residue₂ hx, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hu
    refine lt_of_le_of_ne hx fun h1 => hu ?_
    have hne : x ≠ 0 := norm_pos_iff.1 (h1 ▸ one_pos)
    exact isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, (mem_padicIntegers_iff_norm_le_one₄ _).2 (by rw [norm_inv, h1, inv_one])⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
  · intro hlt hu
    obtain ⟨⟨y, hy⟩, hxy⟩ := isUnit_iff_exists_inv.1 hu
    have e := congrArg (fun z : AutomorphyLiftingStatement.Ol p => ‖(z : Ql p)‖) hxy
    simp only [MulMemClass.coe_mul, norm_mul, OneMemClass.coe_one, norm_one] at e
    have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg x) hlt ((mem_padicIntegers_iff_norm_le_one₄ y).1 hy)
    exact absurd e this.ne

theorem reduction_eq_iff_norm_sub_lt_one {x y : Ql p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : rd x = rd y ↔ ‖x - y‖ < 1 := by
  rw [← norm_lt_one_iff ((sub_le_max' x y).trans (max_le hx hy)), reduction_sub₂ hx hy, sub_eq_zero]

theorem exists_norm_le_one_reduction_eq (z : Res p) : ∃ x : Ql p, ‖x‖ ≤ 1 ∧ rd x = z := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective z
  exact ⟨x, (mem_padicIntegers_iff_norm_le_one₄ x).1 hx, reduction_eq_residue₂ ((mem_padicIntegers_iff_norm_le_one₄ x).1 hx)⟩

instance charP_Res : CharP (Res p) p := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
  rw [← reduction_natCast₂, norm_lt_one_iff (norm_natCast_le p)]
  have : ‖(p : Ql p)‖ = (p : ℝ)⁻¹ := by
    rw [show (p : Ql p) = ((p : ℚ_[p]) : Ql p) from (map_natCast _ _).symm]
    exact (PadicAlgCl.norm_extends p (p : ℚ_[p])).trans Padic.norm_p
  rw [this]
  exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

def rdM {m n : Type*} (A : Matrix m n (Ql p)) : Matrix m n (Res p) := A.map rd

def rdV {m : Type*} (v : m → Ql p) : m → Res p := fun i => rd (v i)

theorem norm_mulVec_le {m n : Type*} [Fintype n] (A : Matrix m n (Ql p)) (v : n → Ql p) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hv : ∀ j, ‖v j‖ ≤ 1) (i : m) : ‖(A *ᵥ v) i‖ ≤ 1 :=
  sum_le_one _ _ fun j _ => by rw [norm_mul]; exact mul_le_one₀ (hA i j) (norm_nonneg _) (hv j)

theorem norm_mulVec_lt {m n : Type*} [Fintype n] (A : Matrix m n (Ql p)) (v : n → Ql p) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hv : ∀ j, ‖v j‖ < 1) (i : m) : ‖(A *ᵥ v) i‖ < 1 :=
  sum_lt_one _ _ fun j _ => by rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hA i j)) (hv j)

theorem norm_mul_le' {l m n : Type*} [Fintype m] (A : Matrix l m (Ql p)) (B : Matrix m n (Ql p)) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hB : ∀ i j, ‖B i j‖ ≤ 1) (i : l) (j : n) : ‖(A * B) i j‖ ≤ 1 :=
  norm_mulVec_le A (fun r => B r j) hA (fun r => hB r j) i

theorem reduction_mulVec₂ {m n : Type*} [Fintype n] (A : Matrix m n (Ql p)) (v : n → Ql p) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hv : ∀ j, ‖v j‖ ≤ 1) : rdV (A *ᵥ v) = rdM A *ᵥ rdV v := by
  funext i
  refine (reduction_sum₂ _ _ fun j _ => ?_).trans (Finset.sum_congr rfl fun j _ => reduction_mul₅ (hA i j) (hv j))
  rw [norm_mul]; exact mul_le_one₀ (hA i j) (norm_nonneg _) (hv j)

theorem reduction_matrix_mul {l m n : Type*} [Fintype m] (A : Matrix l m (Ql p)) (B : Matrix m n (Ql p)) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hB : ∀ i j, ‖B i j‖ ≤ 1) : rdM (A * B) = rdM A * rdM B := by
  ext i j
  exact congrFun (reduction_mulVec₂ A (fun r => B r j) hA fun r => hB r j) i

theorem reduction_matrix_one {m : Type*} [DecidableEq m] : rdM (1 : Matrix m m (Ql p)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [rdM, Matrix.one_apply, h, reduction_zero₅, reduction_one₄]

def resE (E : LocalLiftingRing.Cf p) : Subfield (Res p) where
  carrier := {z | ∃ x ∈ LocalLiftingRing.OE E, rd x = z}
  one_mem' := ⟨1, one_mem _, reduction_one₄⟩
  zero_mem' := ⟨0, zero_mem _, reduction_zero₅⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, add_mem hx hy, reduction_add₃ ((mem_padicIntegers_iff_norm_le_one₄ x).1 hx.2) ((mem_padicIntegers_iff_norm_le_one₄ y).1 hy.2)⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, mul_mem hx hy, reduction_mul₅ ((mem_padicIntegers_iff_norm_le_one₄ x).1 hx.2) ((mem_padicIntegers_iff_norm_le_one₄ y).1 hy.2)⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, neg_mem hx, reduction_neg₃ ((mem_padicIntegers_iff_norm_le_one₄ x).1 hx.2)⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    have hxn := (mem_padicIntegers_iff_norm_le_one₄ x).1 hx.2
    by_cases h0 : rd x = 0
    · exact ⟨0, zero_mem _, by rw [h0, inv_zero, reduction_zero₅]⟩
    · have h1 : ‖x‖ = 1 := le_antisymm hxn (not_lt.1 fun h => h0 ((norm_lt_one_iff hxn).2 h))
      have hi : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, h1, inv_one]
      refine ⟨x⁻¹, ⟨E.inv_mem hx.1, (mem_padicIntegers_iff_norm_le_one₄ _).2 hi⟩, eq_inv_of_mul_eq_one_left ?_⟩
      rw [← reduction_mul₅ hi hxn, inv_mul_cancel₀ (norm_pos_iff.1 (h1 ▸ one_pos)), reduction_one₄]

theorem norm_le_one_of_mem_coefficientIntegers {E : LocalLiftingRing.Cf p} {x : Ql p} (hx : x ∈ LocalLiftingRing.OE E) : ‖x‖ ≤ 1 := (mem_padicIntegers_iff_norm_le_one₄ x).1 hx.2

theorem sum_moved {K W : Type*} [Field K] [CharP K p] [AddCommGroup W] [Module K W] {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) {A : Type*} [Fintype A] [MulAction P A] (f : A → W) (hf : ∀ (g : P) a, f (g • a) = f a)
    (hm : ∀ a : A, ∃ g : P, g • a ≠ a) : ∑ a, f a = 0 := by
  rw [← Equiv.sum_comp (MulAction.selfEquivSigmaOrbits P A).symm, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun o _ => ?_
  have hconst : ∀ x : MulAction.orbit P o.out, f ((MulAction.selfEquivSigmaOrbits P A).symm ⟨o, x⟩) = f o.out := by
    rintro ⟨x, g, rfl⟩
    exact hf g o.out
  rw [Finset.sum_congr rfl fun x _ => hconst x, Finset.sum_const, Finset.card_univ]
  obtain ⟨m, hm'⟩ := hP.card_orbit o.out
  rw [Nat.card_eq_fintype_card] at hm'
  rw [hm']
  rcases m with _ | m
  · exfalso
    obtain ⟨g, hg⟩ := hm o.out
    rw [pow_zero, Fintype.card_eq_one_iff] at hm'
    obtain ⟨c, hc⟩ := hm'
    exact hg (congrArg Subtype.val ((hc ⟨_, MulAction.mem_orbit _ g⟩).trans (hc ⟨_, MulAction.mem_orbit_self _⟩).symm))
  · rw [← Nat.cast_smul_eq_nsmul K, Nat.cast_pow, CharP.cast_eq_zero, zero_pow (Nat.succ_ne_zero m), zero_smul]

end ArtinAllFieldsProofs.ResidualEigenfunction
