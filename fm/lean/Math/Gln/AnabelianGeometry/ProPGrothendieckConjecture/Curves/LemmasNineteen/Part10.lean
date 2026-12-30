import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open Finset Polynomial
variable {k E : Type} [Field k] [Field E] [Algebra k E]
structure p2L (W : ValuationSubring E) (s : E) (r : E →ₗ[k] k) : Prop where
  c : ∀ c : k, algebraMap k E c ∈ W
  s0 : s⁻¹ ∉ W
  u : ∀ a ∉ W, (a * s)⁻¹ ∈ W
  ev : ∀ a ∈ W, ∃ c : k, (a - algebraMap k E c) * s⁻¹ ∈ W
  r0 : ∀ a ∈ W, r a = 0
  r1 : r s⁻¹ = 1
  r2 : ∀ j, r (s⁻¹ ^ (j + 2)) = 0

theorem p2_poly {W : ValuationSubring E} (c : ∀ c : k, algebraMap k E c ∈ W) {t : E} (ht : t ∉ W) (P : k[X]) (h : aeval t P ∈ W) : ∃ a, P = C a := by
  have t0 : t ≠ 0 := fun e => ht (e ▸ zero_mem _)
  induction P using Polynomial.recOnHorner with
  | M0 => exact ⟨0, by simp⟩
  | MC P a _ _ ih =>
    obtain ⟨b, rfl⟩ := ih (by simpa using sub_mem h (c a))
    exact ⟨b + a, by simp⟩
  | MX P _ ih =>
    obtain ⟨b, rfl⟩ := ih (by simpa [t0] using mul_mem h ((W.mem_or_inv_mem t).resolve_left ht))
    by_cases b0 : b = 0
    · exact ⟨0, by simp [b0]⟩
    · exact absurd (by simpa [b0] using mul_mem (c b⁻¹) h) ht

theorem p2_ex {W : ValuationSubring E} (c : ∀ c : k, algebraMap k E c ∈ W) {t : E} (ht : t ∉ W) :
    ∃ r : E →ₗ[k] k, (∀ a ∈ W, r a = 0) ∧ r t = 1 ∧ ∀ j, r (t ^ (j + 2)) = 0 := by
  let Z : Submodule k E :=
    { carrier := {a | ∃ P : k[X], a - aeval t (X ^ 2 * P) ∈ W}
      add_mem' := by
        rintro a b ⟨P, h⟩ ⟨Q, g⟩
        exact ⟨P + Q, by convert add_mem h g using 1; simp [mul_add]; ring⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro a b ⟨P, h⟩
        exact ⟨C a * P, by convert mul_mem (c a) h using 1; simp [Algebra.smul_def]; ring⟩ }
  have : t ∉ Z := by
    rintro ⟨P, h⟩
    obtain ⟨a, e⟩ := p2_poly c ht (X - X ^ 2 * P) (by simpa using h)
    have := congrArg (coeff · 1) e
    simp [coeff_X_pow_mul', coeff_C] at this
  obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem this
  refine ⟨(f t)⁻¹ • f, fun a h => ?_, by simp [f1], fun j => ?_⟩
  · have : f a = 0 := f2 ⟨0, by simpa using h⟩
    simp [this]
  · have : f (t ^ (j + 2)) = 0 := f2 ⟨X ^ j, by simpa [pow_add, mul_comm] using zero_mem W⟩
    simp [this]

namespace p2L
variable {W : ValuationSubring E} {s : E} {r : E →ₗ[k] k} (h : p2L W s r)
include h
theorem ne : s ≠ 0 := fun e => h.s0 (by simpa [e] using zero_mem W)
theorem s1 : s ∈ W := (W.mem_or_inv_mem s).resolve_right h.s0
theorem sm (c : k) {a : E} (m : a ∈ W) : c • a ∈ W := by
  rw [Algebra.smul_def]; exact mul_mem (h.c c) m
theorem up {a : E} {n m : ℕ} (g : a * s ^ n ∈ W) (le : n ≤ m) : a * s ^ m ∈ W := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add, ← mul_assoc]; exact mul_mem g (pow_mem h.s1 j)
theorem step {b : E} (g : b * s ∈ W) : b - r b • s⁻¹ ∈ W := by
  obtain ⟨c, e⟩ := h.ev _ g
  have e' : b - c • s⁻¹ ∈ W := by
    convert e using 1
    rw [Algebra.smul_def, sub_mul, mul_inv_cancel_right₀ h.ne]
  have := h.r0 _ e'
  rw [map_sub, map_smul, h.r1, smul_eq_mul, mul_one, sub_eq_zero] at this
  rwa [this]
theorem pol (n : ℕ) {a : E} (g : a * s ^ n ∈ W) : a - ∑ i ∈ range n, r (a * s ^ i) • s⁻¹ ^ (i + 1) ∈ W := by
  induction n generalizing a with
  | zero => simpa using g
  | succ n ih =>
    have e := ih (a := a * s) (by rwa [mul_assoc, ← pow_succ'])
    have := h.step (b := a - ∑ i ∈ range n, r (a * s ^ (i + 1)) • s⁻¹ ^ (i + 2)) (by
      convert e using 1
      rw [sub_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, pow_succ _ (i + 1), inv_mul_cancel_right₀ h.ne, mul_assoc, ← pow_succ'])
    simp only [map_sub, map_sum, map_smul, h.r2, smul_zero, sum_const_zero, sub_zero] at this
    rw [sum_range_succ', ← sub_sub]
    simpa using this
theorem tay (n : ℕ) {b : E} (g : b ∈ W) : (b - ∑ i ∈ range n, r (s⁻¹ ^ (i + 1) * b) • s ^ i) / s ^ n ∈ W := by
  have := h.ne
  have e := h.pol n (a := b / s ^ n) (by simpa [this])
  rw [← sum_range_reflect] at e
  convert e using 1
  rw [sub_div, sum_div]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hi)
  rw [show i + j + 1 - 1 - i = j by omega, smul_div_assoc]
  congr 1
  · congr 1
    simp only [inv_pow]; field_simp; ring
  · simp only [inv_pow]; field_simp; ring
theorem inj {φ b : E} {n : ℕ} (g : φ - s⁻¹ ∈ W) (m : b ∈ W) (bd : b⁻¹ * s ^ n ∈ W) (z : ∀ j, r (φ ^ (j + 1) * b) = 0) : b = 0 := by
  have := h.ne
  by_contra b0
  have n1 : φ ∉ W := fun m => h.s0 (by simpa using sub_mem m g)
  have p0 : φ ≠ 0 := fun e => n1 (e ▸ zero_mem _)
  have u1 : φ * s ∈ W := by convert add_mem (mul_mem g h.s1) (one_mem W) using 1; field_simp; ring
  have a : ∀ j, φ ^ j * b ∈ W := fun j => by
    induction j with
    | zero => simpa using m
    | succ j ih => simpa [z] using h.step (b := φ ^ (j + 1) * b) (by convert mul_mem ih u1 using 1; ring)
  apply n1
  convert mul_mem (mul_mem (a (n + 1)) bd) (pow_mem (h.u _ n1) n) using 1
  simp only [inv_pow, mul_pow]; field_simp; ring
theorem lin (α : k) (j : ℕ) : r (s⁻¹ ^ (j + 1) * (s - algebraMap k E α)⁻¹) = -α⁻¹ ^ (j + 1) := by
  have := h.ne
  by_cases a0 : α = 0
  · rw [a0, map_zero, sub_zero, ← pow_succ, h.r2]; simp
  have a1 : algebraMap k E α ≠ 0 := by simpa
  have m : (s - algebraMap k E α)⁻¹ ∈ W := by
    by_contra n
    apply h.s0
    convert mul_mem (h.c α⁻¹) (sub_mem (one_mem W) (h.u _ n)) using 1
    simp only [map_inv₀]; field_simp; ring
  have n0 : s - algebraMap k E α ≠ 0 := fun e => h.s0 (by rw [sub_eq_zero.1 e, ← map_inv₀]; exact h.c _)
  have e : ∀ j, s⁻¹ ^ (j + 1) * (s - algebraMap k E α)⁻¹ = α⁻¹ • (s⁻¹ ^ j * (s - algebraMap k E α)⁻¹ - s⁻¹ ^ (j + 1)) := fun j => by
    simp only [Algebra.smul_def, map_inv₀, pow_succ]; field_simp; ring
  induction j with
  | zero => rw [e]; simp [h.r0 _ m, h.r1]
  | succ j ih => rw [e, map_smul, map_sub, ih, h.r2, smul_eq_mul]; ring
variable {p : ℕ} [Fact p.Prime] [CharP k p]
theorem bas {a : Fin p → E} (g : ∑ i, a i ^ p * s ^ i.1 ∈ W) (i : Fin p) : a i ∈ W := by
  have := h.ne
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  obtain ⟨j, -, mx⟩ := univ.exists_max_image (fun i => W.valuation (a i)) ⟨i, mem_univ i⟩
  suffices a j ∈ W from (W.valuation_le_one_iff _).1 ((mx i (mem_univ i)).trans ((W.valuation_le_one_iff _).2 this))
  by_contra n
  have a0 : a j ≠ 0 := fun e => n (e ▸ zero_mem _)
  have m : ∀ i, a i / a j ∈ W := fun i => (W.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact div_le_one_of_le₀ (mx i (mem_univ i)) zero_le)
  choose c hc using fun i => h.ev _ (m i)
  have e : aeval s⁻¹ (∑ i : Fin p, monomial (p - i.1) (c i ^ p)) ∈ W := by
    convert sub_mem (mul_mem g (pow_mem (h.u _ n) p)) (sum_mem fun i (_ : i ∈ univ) => mul_mem (pow_mem (hc i) p) (pow_mem h.s1 i.1)) using 1
    rw [map_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [aeval_monomial, mul_pow, sub_pow_char, pow_sub₀ _ (inv_ne_zero h.ne) i.2.le, map_pow]
    simp only [mul_inv, mul_pow, div_pow, inv_pow]; field_simp; ring
  obtain ⟨b, e⟩ := p2_poly h.c h.s0 _ e
  have := congrArg (coeff · (p - j.1)) e
  simp only [finsetSum_coeff, coeff_monomial] at this
  rw [sum_eq_single j (fun i _ ne => if_neg (fun e => ne (Fin.ext (by omega)))) (by simp), if_pos rfl, coeff_C, if_neg (by omega)] at this
  apply h.s0
  simpa [a0, pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 this] using hc j
variable (d : Derivation k E E)
omit h in
theorem der (a : Fin p → E) : d (∑ i, a i ^ p * s ^ i.1) = (∑ i, a i ^ p * (i.1 * s ^ (i.1 - 1))) * d s := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  rw [map_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp [Derivation.leibniz_pow, mul_assoc]
theorem reg {b : E} (g : b ∈ W) (e : ∃ a : Fin p → E, b = ∑ i, a i ^ p * s ^ i.1) : d b / d s ∈ W := by
  obtain ⟨a, rfl⟩ := e
  by_cases d0 : d s = 0
  · simpa [d0] using zero_mem W
  rw [der, mul_div_cancel_right₀ _ d0]
  exact sum_mem fun i _ => mul_mem (pow_mem (h.bas g i) _) (mul_mem (natCast_mem W _) (pow_mem h.s1 _))
variable {d} {K : IntermediateField k E} (sK : s ∈ K) (d0 : d s ≠ 0) (hD : ∀ a ∈ K, a ∈ W → d a / d s ∈ W)
include sK d0 hD
omit h d0 hD in
theorem tk (n : ℕ) {b : E} (g : b ∈ K) : (b - ∑ i ∈ range n, r (s⁻¹ ^ (i + 1) * b) • s ^ i) / s ^ n ∈ K :=
  div_mem (sub_mem g (sum_mem fun _ _ => K.smul_mem (pow_mem sK _))) (pow_mem sK _)
theorem residue_logDeriv_eq_pow [IsAlgClosed k] (hb : ∀ a ∈ K, ∃ n, a * s ^ n ∈ W) {f : E} (fK : f ∈ K) (j J : ℕ) (hJ : J + 1 = (j + 1) * p) :
    r (s⁻¹ ^ (J + 1) * (d f / f / d s)) = r (s⁻¹ ^ (j + 1) * (d f / f / d s)) ^ p := by
  have s0 := h.ne
  have p0 := (Fact.out : p.Prime).ne_zero
  by_cases f0 : f = 0
  · simp [f0, p0]
  let δ : E → k := fun f => r (s⁻¹ ^ (J + 1) * (d f / f / d s)) - r (s⁻¹ ^ (j + 1) * (d f / f / d s)) ^ p
  have mu : ∀ a b, a * b ≠ 0 → δ (a * b) = δ a + δ b := fun a b n => by
    have := left_ne_zero_of_mul n
    have := right_ne_zero_of_mul n
    have e : d (a * b) / (a * b) / d s = d a / a / d s + d b / b / d s := by
      rw [d.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
    simp only [δ, e, mul_add, map_add, add_pow_char]; ring
  have po : ∀ P : k[X], aeval s P ≠ 0 → δ (aeval s P) = 0 := fun P => by
    induction IsAlgClosed.splits P using Submonoid.closure_induction with
    | mem P m =>
      rcases m with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · simp [δ, p0]
      · intro n
        have e : d (aeval s (X + C a)) / aeval s (X + C a) / d s = (s - algebraMap k E (-a))⁻¹ := by
          simp only [map_add, aeval_X, aeval_C, d.map_algebraMap, map_neg, sub_neg_eq_add, add_zero]; field_simp
        simp only [δ, e, h.lin]
        rw [neg_pow _ p, neg_one_pow_char, hJ, pow_mul]; ring
    | one => simp [δ, p0]
    | mul P Q _ _ a b =>
      intro n
      rw [map_mul] at n ⊢
      rw [mu _ _ n, a (left_ne_zero_of_mul n), b (right_ne_zero_of_mul n), add_zero]
  obtain ⟨e, he⟩ := hb f fK
  have bK : f * s ^ e ∈ K := mul_mem fK (pow_mem sK e)
  have b0 : f * s ^ e ≠ 0 := mul_ne_zero f0 (pow_ne_zero _ s0)
  obtain ⟨e', he'⟩ := hb _ (inv_mem bK)
  have m1 := mul_mem (h.tay (J + 2 + e') he) he'
  have m2 := mul_mem (tk (r := r) sK (J + 2 + e') bK) (mul_mem (inv_mem bK) (pow_mem sK e'))
  have m3 := po (∑ i ∈ range (J + 2 + e'), monomial i (r (s⁻¹ ^ (i + 1) * (f * s ^ e))))
  simp only [map_sum, aeval_monomial, ← Algebra.smul_def] at m3
  generalize (∑ i ∈ range (J + 2 + e'), r (s⁻¹ ^ (i + 1) * (f * s ^ e)) • s ^ i) = y at m1 m2 m3
  set w := (f * s ^ e - y) / s ^ (J + 2 + e') * ((f * s ^ e)⁻¹ * s ^ e') with hw
  have ey : y = f * s ^ e * (1 - s ^ (J + 2) * w) := by rw [hw]; field_simp; ring
  clear_value w
  have n1 : (1 - s ^ (J + 2) * w) * s⁻¹ ∉ W := fun m => h.s0 (by
    convert add_mem m (mul_mem (pow_mem h.s1 (J + 1)) m1) using 1; field_simp; ring)
  have u0 : 1 - s ^ (J + 2) * w ≠ 0 := fun e => n1 (by simp [e])
  have u1 := h.u _ n1
  rw [inv_mul_cancel_right₀ s0] at u1
  have z : ∀ i ≤ J + 1, r (s⁻¹ ^ i * (d (1 - s ^ (J + 2) * w) / (1 - s ^ (J + 2) * w) / d s)) = 0 := fun i le => h.r0 _ (by
    have := neg_mem (mul_mem u1 (add_mem (mul_mem h.s1 (hD w m2 m1)) (mul_mem (natCast_mem W (J + 2)) m1)))
    convert h.up (a := s⁻¹ ^ i * _) (n := i) (by rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ s0, one_pow, one_mul]; exact this) le using 1
    simp only [map_sub, d.map_one_eq_zero, d.leibniz, d.leibniz_pow, smul_eq_mul, nsmul_eq_mul, show J + 2 - 1 = J + 1 from rfl]
    field_simp; ring)
  have := m3 (ey ▸ mul_ne_zero b0 u0)
  have z2 := po (X ^ e) (by simp [s0])
  rw [map_pow, aeval_X] at z2
  rw [ey, mu _ _ (mul_ne_zero b0 u0), mu _ _ b0, z2] at this
  simpa [δ, -inv_pow, -map_sub, z _ le_rfl, z (j + 1) (hJ ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero p0)), p0, sub_eq_zero] using this
omit [Fact p.Prime] [CharP k p] in
theorem res {f g : E} (gK : g ∈ K) {e : ℕ} (hf : f * s ^ e ∈ W) (hg : g * s ^ e ∈ W) : r (f * d g / d s) =
    ∑ i ∈ range (2 * e + 1), ((i - e : ℤ) : k) * (r (g * s ^ (-(i - e : ℤ) - 1)) * r (f * s ^ ((i - e : ℤ) - 1))) := by
  have s0 := h.ne
  have m1 := h.tay (2 * e + 1) hg
  have m2 := tk (r := r) sK (2 * e + 1) (mul_mem gK (pow_mem sK e))
  set w := (g * s ^ e - _) / s ^ (2 * e + 1) with hw
  have eg : g = ∑ i ∈ range (2 * e + 1), r (g * s ^ (-(i - e : ℤ) - 1)) • s ^ (i - e : ℤ) + s ^ (e + 1) * w := by
    have : ∑ i ∈ range (2 * e + 1), r (g * s ^ (-(i - e : ℤ) - 1)) • s ^ (i - e : ℤ) =
        (∑ i ∈ range (2 * e + 1), r (s⁻¹ ^ (i + 1) * (g * s ^ e)) • s ^ i) / s ^ e := by
      rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_div_assoc, neg_sub]
      simp only [zpow_sub₀ s0, zpow_natCast, zpow_one, inv_pow]
      congr 2
      field_simp; ring
    rw [this, hw]; field_simp; ring
  clear_value w
  have z : r (f * d (s ^ (e + 1) * w) / d s) = 0 := h.r0 _ (by
    convert mul_mem hf (add_mem (mul_mem h.s1 (hD w m2 m1)) (mul_mem (natCast_mem W (e + 1)) m1)) using 1
    simp only [d.leibniz, d.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    field_simp; ring)
  conv_lhs => rw [eg, map_add, mul_add, add_div, map_add, z, add_zero, map_sum, mul_sum, sum_div, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [d.map_smul, d.leibniz_zpow, mul_smul_comm, mul_smul_comm, smul_div_assoc, smul_div_assoc, map_smul, map_zsmul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    mul_div_cancel_right₀ _ d0, zsmul_eq_mul]
  ring
end p2L
theorem p2_tr {J : Type} (Y : Submodule k E) [Module.Finite k Y] {T U : Finset J} (TU : T ⊆ U) (ρ : J → E) (c : J → E →ₗ[k] k) (f g : E)
    (H : ∀ h, h = f ∨ h = g → (∀ y ∈ Y, h * y - ∑ i ∈ U, c i (h * y) • ρ i ∈ Y) ∧ (∀ y ∈ Y, ∀ j ∈ U, j ∉ T → c j (h * y) = 0) ∧ ∀ j ∈ T, h * ρ j - ∑ i ∈ U, c i (h * ρ j) • ρ i ∈ Y) :
    ∑ j ∈ T, ∑ i ∈ U, c i (g * ρ j) * c j (f * ρ i) = ∑ j ∈ T, ∑ i ∈ U, c i (f * ρ j) * c j (g * ρ i) := by
  obtain ⟨q, hq⟩ := Y.subtype.exists_leftInverse_of_injective Y.ker_subtype
  let π : E →ₗ[k] Y := q ∘ₗ (LinearMap.id - ∑ i ∈ U, (c i).smulRight (ρ i))
  have hπ : ∀ a, a - ∑ i ∈ U, c i a • ρ i ∈ Y → (π a : E) = a - ∑ i ∈ U, c i a • ρ i := fun a m => by
    have := congrArg Subtype.val (LinearMap.congr_fun hq ⟨_, m⟩)
    simpa [π, -map_sub] using this
  let A : E → Y →ₗ[k] Y := fun h => π ∘ₗ LinearMap.mulLeft k h ∘ₗ Y.subtype
  have key : ∀ a b, a = f ∨ a = g → b = f ∨ b = g → LinearMap.trace k Y (A a * A b) =
      LinearMap.trace k Y (A (a * b)) - ∑ j ∈ T, c j (a * b * ρ j) + ∑ j ∈ T, ∑ i ∈ U, c i (a * ρ j) * c j (b * ρ i) := fun a b ha hb => by
    have e : A a * A b = A (a * b) - ∑ j ∈ U, (c j ∘ₗ LinearMap.mulLeft k b ∘ₗ Y.subtype).smulRight (π (a * ρ j)) := by
      refine LinearMap.ext fun y => ?_
      change π (a * (π (b * y) : E)) = _
      rw [hπ _ ((H b hb).1 _ y.2), mul_sub, map_sub, mul_sum, map_sum]
      simp [A]
    rw [e, map_sub, map_sum, sub_add, ← sum_sub_distrib]
    congr 1
    simp only [LinearMap.trace_smulRight]
    refine (sum_subset TU fun j m n => (H b hb).2.1 _ (π _).2 j m n).symm.trans (sum_congr rfl fun j m => ?_)
    change c j (b * (π (a * ρ j) : E)) = _
    rw [hπ _ ((H a ha).2.2 j m), mul_sub, map_sub, mul_sum, map_sum, mul_left_comm, mul_assoc]
    simp
  have := LinearMap.trace_mul_comm k (A g) (A f)
  rw [key _ _ (.inr rfl) (.inl rfl), key _ _ (.inl rfl) (.inr rfl), mul_comm g f] at this
  exact add_left_cancel this
theorem p2_cnt (e : ℕ) (B : ℤ → k) (h : ∀ t : ℤ, t < -e ∨ e < t → B t = 0) :
    ∑ j ∈ range e, ∑ i ∈ range (2 * e), B (j - i) - ∑ j ∈ range e, ∑ i ∈ range (2 * e), B (i - j) = -∑ i ∈ range (2 * e + 1), ((i - e : ℤ) : k) * B (i - e) := by
  have a : ∀ t, B t = ∑ i ∈ range (2 * e + 1), ((if t = i - e then 1 else 0 : ℤ) : k) * B (i - e) := fun t => by
    by_cases m : t < -e ∨ e < t
    · rw [h t m, sum_eq_zero]
      intro i hi
      rw [if_neg (by have := mem_range.1 hi; omega)]; simp
    · rw [sum_eq_single (t + e).toNat (fun i _ n => by rw [if_neg (by omega)]; simp) fun n => absurd (mem_range.2 (by omega)) n, if_pos (by omega),
        show (((t + e).toNat : ℕ) : ℤ) - e = t by omega]
      simp
  have b : ∀ (n : ℕ) (t : ℤ), ∑ i ∈ range n, (if (i : ℤ) = t then 1 else 0 : ℤ) = if 0 ≤ t ∧ t < n then 1 else 0 := fun n t => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; split_ifs <;> omega
  have c : ∀ (t : ℤ), -e ≤ t → t ≤ e → ∀ n ≤ e, ∑ j ∈ range n, ∑ i ∈ range (2 * e), ((if (j - i : ℤ) = t then 1 else 0 : ℤ) - if (i - j : ℤ) = t then 1 else 0) =
      -max (-n : ℤ) (min t n) := fun t l1 l2 n le => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih (by omega), sum_sub_distrib]
      simp only [show ∀ i : ℕ, (n - i : ℤ) = t ↔ (i : ℤ) = n - t from fun i => by omega, sub_eq_iff_eq_add (a := ((_ : ℕ) : ℤ)) (b := (n : ℤ)), b]
      split_ifs <;> omega
  rw [← sum_sub_distrib, ← sum_neg_distrib]
  conv_lhs => enter [2, j]; rw [← sum_sub_distrib]; enter [2, i]; rw [a (j - i), a (i - j), ← sum_sub_distrib]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp only [← sub_mul, ← sum_mul, ← Int.cast_sub (R := k) (ite _ _ _), ← Int.cast_sum]
  rw [c _ (by omega) (by omega) e le_rfl, show max (-e : ℤ) (min (i - e) e) = i - e by omega, Int.cast_neg, neg_mul]
end ProPGrothendieck.CurveTowers.S
