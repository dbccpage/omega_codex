import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.DifferenceParameter
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.InverseRelation
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
section U0F
variable {S S' : Type} [NormedField S] [NormedField S'] [IsUltrametricDist S']
  {s : S → S'} {ρ δ : ℝ}

theorem approximateHom_near_add (hs : IsApproximateHom s ρ) (hδ : ρ ≤ δ) {x y : S} {X Y : S'} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h1 : ‖X - s x‖ ≤ δ) (h2 : ‖Y - s y‖ ≤ δ) : ‖(X + Y) - s (x + y)‖ ≤ δ := by
  have e := (hs.2 x y hx hy).2.1
  have : (X + Y) - s (x + y) = (X - s x) + (Y - s y) - (s (x + y) - s x - s y) := by ring
  rw [this]
  exact (ultrametric_norm_sub_le_max₄ _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) (e.trans hδ))

theorem approximateHom_near_neg (hs : IsApproximateHom s ρ) (hρ0 : 0 ≤ ρ) (hδ : ρ ≤ δ) {x : S} {X : S'} (hx : ‖x‖ ≤ 1)
    (h1 : ‖X - s x‖ ≤ δ) : ‖(-X) - s (-x)‖ ≤ δ := by
  have e := (hs.2 x (-x) hx (by rwa [norm_neg])).2.1
  rw [add_neg_cancel] at e
  have h0 : ‖s 0‖ ≤ ρ := approximateHom_norm_zero_le hs hρ0
  have e2 : ‖s x + s (-x)‖ ≤ ρ := by
    have : s x + s (-x) = s 0 - (s 0 - s x - s (-x)) := by ring
    rw [this]; exact (ultrametric_norm_sub_le_max₄ _ _).trans (max_le h0 e)
  have : (-X) - s (-x) = -(X - s x) - (s x + s (-x)) := by ring
  rw [this]
  exact (ultrametric_norm_sub_le_max₄ _ _).trans (max_le (by rw [norm_neg]; exact h1) (e2.trans hδ))

theorem approximateHom_near_sub (hs : IsApproximateHom s ρ) (hρ0 : 0 ≤ ρ) (hδ : ρ ≤ δ) {x y : S} {X Y : S'} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h1 : ‖X - s x‖ ≤ δ) (h2 : ‖Y - s y‖ ≤ δ) : ‖(X - Y) - s (x - y)‖ ≤ δ := by
  rw [sub_eq_add_neg X, sub_eq_add_neg x]
  exact approximateHom_near_add hs hδ hx (by rwa [norm_neg]) h1 (approximateHom_near_neg hs hρ0 hδ hy h2)

theorem approximateHom_near_mul (hs : IsApproximateHom s ρ) (hδ : ρ ≤ δ) (hρ1 : ρ ≤ 1) {x y : S} {X Y : S'} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hX : ‖X‖ ≤ 1) (h1 : ‖X - s x‖ ≤ δ) (h2 : ‖Y - s y‖ ≤ δ) : ‖(X * Y) - s (x * y)‖ ≤ δ := by
  have e := (hs.2 x y hx hy).2.2
  have hsy : ‖s y‖ ≤ 1 := (hs.2 y y hy hy).1.trans (max_le hy hρ1)
  have : X * Y - s (x * y) = X * (Y - s y) + (X - s x) * s y - (s (x * y) - s x * s y) := by ring
  rw [this]
  refine (ultrametric_norm_sub_le_max₄ _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) (e.trans hδ))
  · rw [norm_mul]; calc ‖X‖ * ‖Y - s y‖ ≤ 1 * δ := by gcongr
      _ = δ := one_mul δ
  · rw [norm_mul]; calc ‖X - s x‖ * ‖s y‖ ≤ δ * 1 := by gcongr; exact le_trans (norm_nonneg _) h1
      _ = δ := mul_one δ

theorem approximateHom_near_one (hs : IsApproximateHom s ρ) (hδ : ρ ≤ δ) : ‖(1 : S') - s 1‖ ≤ δ := by
  rw [norm_sub_rev]; exact hs.1.trans hδ

theorem approximateHom_near_pow (hs : IsApproximateHom s ρ) (hδ : ρ ≤ δ) (hρ1 : ρ ≤ 1) {x : S} {X : S'} (hx : ‖x‖ ≤ 1) (hX : ‖X‖ ≤ 1)
    (h1 : ‖X - s x‖ ≤ δ) : ∀ n : ℕ, ‖X ^ n - s (x ^ n)‖ ≤ δ := by
  intro n
  induction n with
  | zero => simp only [pow_zero]; exact approximateHom_near_one hs hδ
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact approximateHom_near_mul hs hδ hρ1 (pow_le_one₀ (norm_nonneg _) hx |>.trans' (norm_pow_le _ _)) hx
      (pow_le_one₀ (norm_nonneg _) hX |>.trans' (norm_pow_le _ _)) ih h1

theorem approximateHom_near_inv (hs : IsApproximateHom s ρ) (hρ0 : 0 ≤ ρ) (hδ : ρ ≤ δ) (hρ1 : ρ ≤ 1) {x : S} {X : S'} (hx : ‖x‖ = 1) (hX : ‖X‖ = 1)
    (h1 : ‖X - s x‖ ≤ δ) : ‖X⁻¹ - s x⁻¹‖ ≤ δ := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hX0 : X ≠ 0 := by rintro rfl; simp at hX
  have hxi : ‖x⁻¹‖ = 1 := by rw [norm_inv, hx, inv_one]
  have hm := approximateHom_near_mul hs hδ hρ1 hx.le hxi.le hX.le h1 (by rw [sub_self, norm_zero]; exact hρ0.trans hδ : ‖s x⁻¹ - s x⁻¹‖ ≤ δ)
  rw [mul_inv_cancel₀ hx0] at hm
  have h1' := approximateHom_near_one hs hδ
  have : X⁻¹ - s x⁻¹ = X⁻¹ * ((1 - s 1) - (X * s x⁻¹ - s 1)) := by field_simp; ring
  rw [this, norm_mul, norm_inv, hX, inv_one, one_mul]
  exact (ultrametric_norm_sub_le_max₄ _ _).trans (max_le h1' hm)
end U0F

section U0F2
variable {L : Type} [NormedField L] [IsUltrametricDist L]

theorem ultrametric_norm_natCast_le_one₇ (n : ℕ) : ‖(n : L)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one L n

theorem norm_add_eq_left_of_norm_lt₄ {A B : L} (h : ‖B‖ < ‖A‖) : ‖A + B‖ = ‖A‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem legendre_reduction_smooth {la x y : L} (h2 : ‖(2 : L)‖ = 1) (hl : ‖la‖ = 1) (hl1 : ‖la - 1‖ = 1) (hx : ‖x‖ ≤ 1)
    (hxy : y ^ 2 = x * (x - 1) * (x - la)) :
    ‖2 * y‖ = 1 ∨ ‖3 * x ^ 2 - 2 * (1 + la) * x + la‖ = 1 := by
  have h1 : ‖(1 : L)‖ = 1 := norm_one
  have hx1 : ‖x - 1‖ ≤ 1 := (ultrametric_norm_sub_le_max₄ _ _).trans (max_le hx h1.le)
  have hxl : ‖x - la‖ ≤ 1 := (ultrametric_norm_sub_le_max₄ _ _).trans (max_le hx hl.le)
  have hy : ‖y‖ ≤ 1 := by
    have : ‖y‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, hxy, norm_mul, norm_mul]
      calc ‖x‖ * ‖x - 1‖ * ‖x - la‖ ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by ring
    nlinarith [norm_nonneg y]
  by_contra hc
  push Not at hc
  obtain ⟨hA, hB⟩ := hc
  have hA' : ‖2 * y‖ < 1 := lt_of_le_of_ne (by rw [norm_mul, h2, one_mul]; exact hy) hA
  have hyl : ‖y‖ < 1 := by rwa [norm_mul, h2, one_mul] at hA'
  have hf : ‖x‖ * ‖x - 1‖ * ‖x - la‖ < 1 := by
    rw [← norm_mul, ← norm_mul, ← hxy, norm_pow]
    nlinarith [norm_nonneg y]
  have h3 : ‖(3 : L)‖ ≤ 1 := by exact_mod_cast ultrametric_norm_natCast_le_one₇ (L := L) 3
  have h2' : ‖(2 : L)‖ ≤ 1 := h2.le
  have hBle : ‖3 * x ^ 2 - 2 * (1 + la) * x + la‖ ≤ 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((ultrametric_norm_sub_le_max₄ _ _).trans (max_le ?_ ?_)) hl.le)
    · rw [norm_mul, norm_pow]; calc ‖(3 : L)‖ * ‖x‖ ^ 2 ≤ 1 * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hx
        _ = 1 := one_mul 1
    · rw [norm_mul, norm_mul]
      have : ‖1 + la‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le hl.le)
      calc ‖(2 : L)‖ * ‖1 + la‖ * ‖x‖ ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by ring
  have hB' : ‖3 * x ^ 2 - 2 * (1 + la) * x + la‖ < 1 := lt_of_le_of_ne hBle hB
  have hcase : ‖x‖ < 1 ∨ ‖x - 1‖ < 1 ∨ ‖x - la‖ < 1 := by
    by_contra hc; push Not at hc
    obtain ⟨c1, c2, c3⟩ := hc
    have : ‖x‖ * ‖x - 1‖ * ‖x - la‖ = 1 := by
      rw [le_antisymm hx c1, le_antisymm hx1 c2, le_antisymm hxl c3]; ring
    linarith
  rcases hcase with hc | hc | hc
  · have e : 3 * x ^ 2 - 2 * (1 + la) * x + la = la + x * (3 * x - 2 * (1 + la)) := by ring
    have hs : ‖x * (3 * x - 2 * (1 + la))‖ < ‖la‖ := by
      rw [hl, norm_mul]
      have : ‖3 * x - 2 * (1 + la)‖ ≤ 1 := (ultrametric_norm_sub_le_max₄ _ _).trans (max_le (by rw [norm_mul]; nlinarith [norm_nonneg x])
        (by rw [norm_mul]; nlinarith [(IsUltrametricDist.norm_add_le_max (1 : L) la).trans (max_le h1.le hl.le), norm_nonneg (1 + la)]))
      nlinarith [norm_nonneg x, norm_nonneg (3 * x - 2 * (1 + la))]
    rw [e, norm_add_eq_left_of_norm_lt₄ hs, hl] at hB'; exact lt_irrefl _ hB'
  · have e : 3 * x ^ 2 - 2 * (1 + la) * x + la = (1 - la) + (x - 1) * (4 + 3 * (x - 1) - 2 * la) := by ring
    have hW : ‖4 + 3 * (x - 1) - 2 * la‖ ≤ 1 := by
      have h4 : ‖(4 : L)‖ ≤ 1 := by exact_mod_cast ultrametric_norm_natCast_le_one₇ (L := L) 4
      refine (ultrametric_norm_sub_le_max₄ _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h4 ?_)) ?_)
      · rw [norm_mul]; nlinarith [norm_nonneg (x - 1)]
      · rw [norm_mul]; nlinarith [norm_nonneg la]
    have hs : ‖(x - 1) * (4 + 3 * (x - 1) - 2 * la)‖ < ‖1 - la‖ := by
      rw [norm_sub_rev, hl1, norm_mul]; nlinarith [norm_nonneg (x - 1), norm_nonneg (4 + 3 * (x - 1) - 2 * la)]
    rw [e, norm_add_eq_left_of_norm_lt₄ hs, norm_sub_rev, hl1] at hB'; exact lt_irrefl _ hB'
  · have e : 3 * x ^ 2 - 2 * (1 + la) * x + la = la * (la - 1) + (x - la) * (4 * la + 3 * (x - la) - 2) := by ring
    have hW : ‖4 * la + 3 * (x - la) - 2‖ ≤ 1 := by
      have h4 : ‖(4 : L)‖ ≤ 1 := by exact_mod_cast ultrametric_norm_natCast_le_one₇ (L := L) 4
      refine (ultrametric_norm_sub_le_max₄ _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) h2')
      · rw [norm_mul]; nlinarith [norm_nonneg la]
      · rw [norm_mul]; nlinarith [norm_nonneg (x - la)]
    have hs : ‖(x - la) * (4 * la + 3 * (x - la) - 2)‖ < ‖la * (la - 1)‖ := by
      rw [norm_mul la, hl, hl1, one_mul, norm_mul]; nlinarith [norm_nonneg (x - la), norm_nonneg (4 * la + 3 * (x - la) - 2)]
    rw [e, norm_add_eq_left_of_norm_lt₄ hs, norm_mul, hl, hl1, one_mul] at hB'; exact lt_irrefl _ hB'

theorem norm_parameter_denominator_eq_one {c x y t : L} (hc : ‖c‖ ≤ 1) (hcx : ‖c - x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (ht : ‖t‖ < 1) :
    ‖1 + (c - x) * t ^ 2 + y * t ^ 3‖ = 1 ∧ ‖t * (1 + c * t ^ 2) / (1 + (c - x) * t ^ 2 + y * t ^ 3)‖ ≤ ‖t‖ := by
  have ht0 : 0 ≤ ‖t‖ := norm_nonneg t
  have e1 : ‖(c - x) * t ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow]; nlinarith [norm_nonneg (c - x)]
  have e2 : ‖y * t ^ 3‖ < 1 := by
    rw [norm_mul, norm_pow]
    have : ‖t‖ ^ 3 < 1 := pow_lt_one₀ ht0 ht (by norm_num)
    nlinarith [norm_nonneg y, pow_nonneg ht0 3]
  have e3 : ‖(c - x) * t ^ 2 + y * t ^ 3‖ < ‖(1 : L)‖ := by
    rw [norm_one]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt e1 e2)
  have hD : ‖1 + (c - x) * t ^ 2 + y * t ^ 3‖ = 1 := by
    rw [add_assoc, norm_add_eq_left_of_norm_lt₄ e3, norm_one]
  refine ⟨hD, ?_⟩
  rw [norm_div, hD, div_one, norm_mul]
  have : ‖1 + c * t ^ 2‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_one]) (by
    rw [norm_mul, norm_pow]
    have : ‖t‖ ^ 2 ≤ 1 := pow_le_one₀ ht0 ht.le
    nlinarith [norm_nonneg c, pow_nonneg ht0 2]))
  nlinarith
end U0F2

section U0F3
variable {S S' : Type} [NormedField S] [NormedField S'] [IsUltrametricDist S] [IsUltrametricDist S']
  {s : S → S'} {ρ η : ℝ}

theorem approximateHom_near_parameter_formula (hs : IsApproximateHom s ρ) (hρ0 : 0 ≤ ρ) (hη : ρ ≤ η) (hη1 : η < 1) {t c x y : S} {T Cc Xc Yc : S'}
    (ht : ‖t‖ < 1) (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hT : ‖T‖ < 1) (hC : ‖Cc‖ ≤ 1) (hX : ‖Xc‖ ≤ 1)
    (hY : ‖Yc‖ ≤ 1) (e1 : ‖T - s t‖ ≤ η) (e2 : ‖Cc - s c‖ ≤ η) (e3 : ‖Xc - s x‖ ≤ η) (e4 : ‖Yc - s y‖ ≤ η) :
    ‖T * (1 + Cc * T ^ 2) / (1 + (Cc - Xc) * T ^ 2 + Yc * T ^ 3) -
      s (t * (1 + c * t ^ 2) / (1 + (c - x) * t ^ 2 + y * t ^ 3))‖ ≤ η := by
  have hρ1 : ρ ≤ 1 := hη.trans hη1.le
  have hcx : ‖c - x‖ ≤ 1 := (ultrametric_norm_sub_le_max₄ _ _).trans (max_le hc hx)
  have hCX : ‖Cc - Xc‖ ≤ 1 := (ultrametric_norm_sub_le_max₄ _ _).trans (max_le hC hX)
  have ht1 := ht.le
  have hT1 := hT.le
  have p2 : ‖t ^ 2‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) ht1)
  have p3 : ‖t ^ 3‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) ht1)
  have P2 : ‖T ^ 2‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hT1)
  have f2 := approximateHom_near_pow hs hη hρ1 ht1 hT1 e1 2
  have f3 := approximateHom_near_pow hs hη hρ1 ht1 hT1 e1 3
  have hct : ‖c * t ^ 2‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hc (norm_nonneg _) p2
  have n1 := approximateHom_near_add hs hη (by rw [norm_one]) hct (approximateHom_near_one hs hη) (approximateHom_near_mul hs hη hρ1 hc p2 hC e2 f2)
  have hnum1 : ‖1 + c * t ^ 2‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_one]) hct)
  have num := approximateHom_near_mul hs hη hρ1 ht1 hnum1 hT1 e1 n1
  have ecx := approximateHom_near_sub hs hρ0 hη hc hx e2 e3
  have d1 := approximateHom_near_mul hs hη hρ1 hcx p2 hCX ecx f2
  have hcxt : ‖(c - x) * t ^ 2‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hcx (norm_nonneg _) p2
  have d2 := approximateHom_near_add hs hη (by rw [norm_one]) hcxt (approximateHom_near_one hs hη) d1
  have hd2 : ‖1 + (c - x) * t ^ 2‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_one]) hcxt)
  have d3 := approximateHom_near_mul hs hη hρ1 hy p3 hY e4 f3
  have hyt : ‖y * t ^ 3‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hy (norm_nonneg _) p3
  have den := approximateHom_near_add hs hη hd2 hyt d2 d3
  obtain ⟨hD, hQ⟩ := norm_parameter_denominator_eq_one hc hcx hy ht
  obtain ⟨hDB, -⟩ := norm_parameter_denominator_eq_one hC hCX hY hT
  have dinv := approximateHom_near_inv hs hρ0 hη hρ1 hD hDB den
  have hnum : ‖t * (1 + c * t ^ 2)‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ ht1 (norm_nonneg _) hnum1
  have hnumB : ‖T * (1 + Cc * T ^ 2)‖ ≤ 1 := by
    rw [norm_mul]
    have : ‖1 + Cc * T ^ 2‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_one])
      (by rw [norm_mul]; exact mul_le_one₀ hC (norm_nonneg _) P2))
    exact mul_le_one₀ hT1 (norm_nonneg _) this
  have hDi : ‖(1 + (c - x) * t ^ 2 + y * t ^ 3)⁻¹‖ ≤ 1 := by rw [norm_inv, hD, inv_one]
  have fin := approximateHom_near_mul hs hη hρ1 hnum hDi hnumB num dinv
  simpa only [div_eq_mul_inv] using fin
end U0F3
end PadicSections.G.LocalCurveModels
