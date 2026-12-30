import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.Statement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section V
variable {L : Type} [Field L] (V : ValuationSubring L)

theorem valuation_eq_one_of_sub_one_lt_one₃ {a : L} (h : V.valuation (a - 1) < 1) : V.valuation a = 1 := by
  have := Valuation.map_eq_of_sub_lt V.valuation (x := 1) (y := a) (by simpa using h)
  simpa using this

theorem valuation_div_sub_one_lt_one₂ {a c : L} (ha : V.valuation (a - 1) < 1) (hc : V.valuation (c - 1) < 1) :
    V.valuation (a / c - 1) < 1 := by
  have hc1 := valuation_eq_one_of_sub_one_lt_one₃ V hc
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc1
  have : a / c - 1 = ((a - 1) - (c - 1)) / c := by field_simp; ring
  rw [this, map_div₀, hc1, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hc)

theorem mem_of_valuation_sub_one_lt_one {a : L} (h : V.valuation (a - 1) < 1) : a ∈ V := by
  exact (ValuationSubring.valuation_le_one_iff _ _).1 (valuation_eq_one_of_sub_one_lt_one₃ V h).le
end V

section P
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L] (W : HPlace κ L)

theorem place_valuation_algebraMap_le_one₄ (c : κ) : W.1.valuation (algebraMap κ L c) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff _ _).2 (W.2.1 c)

theorem place_valuation_algebraMap_eq_one₁₆ {c : κ} (hc : c ≠ 0) : W.1.valuation (algebraMap κ L c) = 1 := by
  have hu : IsUnit (⟨algebraMap κ L c, W.2.1 c⟩ : W.1) :=
    IsUnit.of_mul_eq_one (b := ⟨algebraMap κ L c⁻¹, W.2.1 _⟩) (by
      apply Subtype.ext; simp only [MulMemClass.coe_mul, OneMemClass.coe_one]; rw [← map_mul, mul_inv_cancel₀ hc, map_one])
  exact (ValuationSubring.valuation_eq_one_iff W.1 _).1 hu

theorem valuation_eq_one_of_Val_ne_zero {x : L} {c : κ} (h : Val W x c) (hc : c ≠ 0) : W.1.valuation x = 1 := by
  have := Valuation.map_eq_of_sub_lt W.1.valuation (x := algebraMap κ L c) (y := x)
    (by rw [place_valuation_algebraMap_eq_one₁₆ W hc]; exact h)
  rw [this, place_valuation_algebraMap_eq_one₁₆ W hc]
end P

section Q
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L] (W : HPlace κ L)

theorem Val_div₂ {x x' : L} {c c' : κ} (h : Val W x c) (h' : Val W x' c') (hc' : c' ≠ 0) :
    Val W (x / x') (c / c') := by
  have hx' := valuation_eq_one_of_Val_ne_zero W h' hc'
  have hx0 : x' ≠ 0 := by intro e; simp [e] at hx'
  have hC' := place_valuation_algebraMap_eq_one₁₆ W hc'
  have hC0 : algebraMap κ L c' ≠ 0 := by intro e; simp [e] at hC'
  show W.1.valuation (x / x' - algebraMap κ L (c / c')) < 1
  have e : x / x' - algebraMap κ L (c / c') =
      ((x - algebraMap κ L c) * algebraMap κ L c' - algebraMap κ L c * (x' - algebraMap κ L c')) / (x' * algebraMap κ L c') := by
    rw [map_div₀]; field_simp; ring
  rw [e, map_div₀, map_mul W.1.valuation x', hx', hC', one_mul, div_one]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, hC', mul_one]; exact h
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (place_valuation_algebraMap_le_one₄ W c)) h'

theorem Val_mul_algebraMap {x : L} {c : κ} (h : Val W x c) (β : κ) :
    Val W (x * algebraMap κ L β) (c * β) := by
  show W.1.valuation (x * algebraMap κ L β - algebraMap κ L (c * β)) < 1
  rw [map_mul, ← sub_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (place_valuation_algebraMap_le_one₄ W β)) h

theorem Val_unique₂ {x : L} {c d : κ} (h : Val W x c) (h' : Val W x d) : c = d := by
  by_contra hne
  have h1 := place_valuation_algebraMap_eq_one₁₆ W (sub_ne_zero.2 hne)
  have : W.1.valuation (algebraMap κ L (c - d)) < 1 := by
    have e : algebraMap κ L (c - d) = (x - algebraMap κ L d) - (x - algebraMap κ L c) := by rw [map_sub]; ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h' h)
  rw [h1] at this; exact lt_irrefl _ this

theorem exists_val_eq_primitiveRoot_pow {R : Type} [CommRing R] [IsDomain R] (φ : R →+* κ) {ζ : R} {p : ℕ} (hp : 0 < p)
    (hζ : IsPrimitiveRoot ζ p) {x : L} (hx : W.1.valuation x ≤ 1) (h1 : W.1.valuation (x ^ p - 1) < 1) :
    ∃ k < p, Val W x (φ ζ ^ k) := by
  have hP := X_pow_sub_C_eq_prod hζ hp (one_pow p)
  have hP' := congrArg (fun q => Polynomial.aeval x (Polynomial.map φ q)) hP
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_prod,
    Polynomial.map_one, map_one, mul_one, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_prod] at hP'
  by_contra hno
  push Not at hno
  have hall : ∀ k ∈ Finset.range p, W.1.valuation (x - algebraMap κ L (φ ζ ^ k)) = 1 := by
    intro k hk
    apply le_antisymm
    · exact le_trans (Valuation.map_sub _ _ _) (max_le hx (place_valuation_algebraMap_le_one₄ W _))
    · exact not_lt.1 (fun hlt => hno k (Finset.mem_range.1 hk) hlt)
  have : W.1.valuation (x ^ p - 1) = 1 := by
    rw [hP', map_prod]
    exact Finset.prod_eq_one (fun k hk => by rw [← map_pow]; exact hall k hk)
  rw [this] at h1; exact lt_irrefl _ h1
end Q

section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem red_eq_R_of_mem {i : Fin M.n} {a : F} (ha : a ∈ M.V i) : M.red i a = M.R i ⟨a, ha⟩ := by
  simp only [GaussModel.red, dif_pos ha]

theorem algebraMap_integer_mem_V (i : Fin M.n) (c : b.O) : algebraMap Ω F c.1 ∈ M.V i :=
  (((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).1 c.1).2 c.2

theorem LtL_valuationRingModelStatement_bH_cred (i : Fin M.n) (c : b.O) : M.red i (algebraMap Ω F c.1) = algebraMap κ (M.Fb i) (b.r c) := by
  rw [red_eq_R_of_mem M (algebraMap_integer_mem_V M i c)]; exact (M.rd i).2.2.2 c _

theorem mul_mem_and_red_mul {i : Fin M.n} {a a' : F} (ha : a ∈ M.V i) (ha' : a' ∈ M.V i) :
    a * a' ∈ M.V i ∧ M.red i (a * a') = M.red i a * M.red i a' := by
  refine ⟨mul_mem ha ha', ?_⟩
  rw [red_eq_R_of_mem M ha, red_eq_R_of_mem M ha', red_eq_R_of_mem M (mul_mem ha ha'), ← map_mul]; rfl

theorem pow_mem_and_red_pow {i : Fin M.n} {a : F} (ha : a ∈ M.V i) (n : ℕ) :
    a ^ n ∈ M.V i ∧ M.red i (a ^ n) = M.red i a ^ n := by
  refine ⟨pow_mem ha n, ?_⟩
  rw [red_eq_R_of_mem M ha, red_eq_R_of_mem M (pow_mem ha n), ← map_pow]; rfl

theorem mem_and_red_eq_one_of_valuation_sub_one_lt {i : Fin M.n} {a : F} (h : (M.V i).valuation (a - 1) < 1) : a ∈ M.V i ∧ M.red i a = 1 := by
  have ha := mem_of_valuation_sub_one_lt_one (M.V i) h
  have hm : a - 1 ∈ M.V i := sub_mem ha (one_mem _)
  refine ⟨ha, ?_⟩
  have hmax : (⟨a - 1, hm⟩ : M.V i) ∈ IsLocalRing.maximalIdeal (M.V i) := ((M.V i).valuation_lt_one_iff _).2 h
  have h0 : M.R i ⟨a - 1, hm⟩ = 0 := by
    have := (M.rd i).2.1
    by_contra hne
    exact hmax (isUnit_of_map_unit (M.R i) _ (isUnit_iff_ne_zero.2 hne))
  have e : (⟨a, ha⟩ : M.V i) = ⟨a - 1, hm⟩ + 1 := by apply Subtype.ext; simp
  rw [red_eq_R_of_mem M ha, e, map_add, h0, map_one, zero_add]

theorem inv_mem_and_red_inv₂ {i : Fin M.n} {a : F} (ha : a ∈ M.V i) (h0 : M.red i a ≠ 0) :
    a⁻¹ ∈ M.V i ∧ M.red i a⁻¹ = (M.red i a)⁻¹ := by
  have := (M.rd i).2.1
  rw [red_eq_R_of_mem M ha] at h0 ⊢
  obtain ⟨u, hu⟩ := isUnit_of_map_unit (M.R i) _ (isUnit_iff_ne_zero.2 h0)
  have ha0 : a ≠ 0 := by intro e; apply h0; have : (⟨a, ha⟩ : M.V i) = 0 := Subtype.ext e; rw [this, map_zero]
  have hinv : a⁻¹ = ((u⁻¹ : (M.V i)ˣ) : M.V i) := by
    have h1 : (u : M.V i) * ((u⁻¹ : (M.V i)ˣ) : M.V i) = 1 := Units.mul_inv u
    rw [hu] at h1
    have h2 := congrArg Subtype.val h1
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h2
    exact (eq_inv_of_mul_eq_one_right h2).symm
  have hm : a⁻¹ ∈ M.V i := by rw [hinv]; exact Subtype.prop _
  refine ⟨hm, ?_⟩
  rw [red_eq_R_of_mem M hm]
  have : (⟨a⁻¹, hm⟩ : M.V i) = ((u⁻¹ : (M.V i)ˣ) : M.V i) := Subtype.ext hinv
  rw [this, ← hu, map_units_inv]

theorem mem_V_of_pow_mem {i : Fin M.n} {a : F} {p : ℕ} (hp : p ≠ 0) (h : a ^ p ∈ M.V i) : a ∈ M.V i := by
  rw [← ValuationSubring.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff hp).1 h
end M
end PadicSections.G.LocalCurveModels
