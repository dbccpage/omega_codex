import Gln.AbelianVarieties.EllipticCurves.TateMultiplicativeIndex
import Gln.AbelianVarieties.EllipticCurves.TateKodairaType

namespace Map
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}

lemma isElliptic_of_ne (h : V.Δ ≠ 0) : (V.baseChange K).IsElliptic :=
  ⟨by simpa [baseChange, map_Δ]⟩

variable (hπ : Irreducible π)
include hπ

lemma card_roots_quadratic {b c d : R} (hb : ¬π ∣ b) (hs : (redPoly 0 b c d).Separable) :
    (redPoly 0 b c d).roots.toFinset.card = if (redPoly 0 b c d).Splits then 2 else 0 := by
  have h : (redPoly 0 b c d).natDegree = 2 := by
    simpa [redPoly] using natDegree_quadratic (b := residue R c) (c := residue R d)
      ((dvd_iff_residue hπ).not.1 hb)
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hs)]
  split_ifs with e
  · exact (splits_iff_card_roots.1 e).trans h
  · exact Multiset.card_eq_zero.2 (Multiset.eq_zero_of_forall_notMem fun x hx =>
      e (.of_natDegree_eq_two h (isRoot_of_mem_roots hx)))

lemma exists_deep (h₃ : π ∣ V.a₃) (h₄ : π ∣ V.a₄) (h₆ : π ∣ V.a₆) {i j : ℕ} (h : ∀ x y,
    (π * y) ^ 2 + V.a₁ * (π * x) * (π * y) + V.a₃ * (π * y) =
      (π * x) ^ 3 + V.a₂ * (π * x) ^ 2 + V.a₄ * (π * x) + V.a₆ → π ^ i ∣ x ∧ π ^ j ∣ y)
    {P} (hP : P ∉ good K V) : ∃ x y, xc P = algebraMap R K (π ^ (i + 1) * x) ∧
      yc P = algebraMap R K (π ^ (j + 1) * y) := by
  obtain ⟨h0, x, y, hx, hy⟩ := (not_mem_good hπ h₃ h₄ h₆).1 hP
  obtain ⟨⟨x, rfl⟩, y, rfl⟩ := h x y (equation_of h0 hx hy)
  exact ⟨x, y, by rw [hx, pow_succ', mul_assoc], by rw [hy, pow_succ', mul_assoc]⟩

lemma dvd_of_eq {z : R} (n m : ℕ) (w : R) (h : π ^ n * z ^ m = π ^ (n + 1) * w) : π ∣ z :=
  hπ.prime.dvd_of_dvd_pow (dvd_of_eq' hπ n w h)

lemma deep_two {a₁ a₂ a₃ a₄ a₆ x y : R} (h : (π * y) ^ 2 + π * a₁ * (π * x) * (π * y) +
    π ^ 2 * a₃ * (π * y) = (π * x) ^ 3 + π ^ 2 * a₂ * (π * x) ^ 2 + π ^ 3 * a₄ * (π * x) + π ^ 4 * a₆) :
    π ^ 1 ∣ x ∧ π ^ 1 ∣ y := by
  obtain ⟨y, rfl⟩ := dvd_of_eq hπ (z := y) 2 2
    (x ^ 3 + π * a₂ * x ^ 2 + π * a₄ * x + π * a₆ - a₁ * x * y - a₃ * y) (by linear_combination h)
  simpa using dvd_of_eq hπ (z := x) 3 3
    (y ^ 2 + a₁ * x * y + a₃ * y - a₂ * x ^ 2 - a₄ * x - a₆) (by linear_combination -h)

lemma deep_three {a₁ a₂ a₃ a₄ a₆ x y : R} (h : (π * y) ^ 2 + π * a₁ * (π * x) * (π * y) +
    π ^ 3 * a₃ * (π * y) = (π * x) ^ 3 + π ^ 2 * a₂ * (π * x) ^ 2 + π ^ 3 * a₄ * (π * x) + π ^ 5 * a₆) :
    π ^ 1 ∣ x ∧ π ^ 2 ∣ y := by
  obtain ⟨⟨x, rfl⟩, y, rfl⟩ := @deep_two _ _ _ _ _ hπ a₁ a₂ (π * a₃) a₄ (π * a₆) x y
    (by linear_combination h)
  obtain ⟨y, rfl⟩ := dvd_of_eq hπ (z := y) 4 2
    (π * x ^ 3 + π * a₂ * x ^ 2 + a₄ * x + a₆ - a₁ * x * y - a₃ * y) (by linear_combination h)
  exact ⟨⟨x, rfl⟩, y, by ring⟩

lemma deep_star {a₁ a₂ x y : R} (h₂ : ¬π ∣ a₂) (k : ℕ) : ∀ {a₃ a₄ a₆ : R},
    (π ^ 2 * y) ^ 2 + π * a₁ * (π ^ 2 * x) * (π ^ 2 * y) + π ^ (k + 2) * a₃ * (π ^ 2 * y) =
      (π ^ 2 * x) ^ 3 + π * a₂ * (π ^ 2 * x) ^ 2 + π ^ (k + 3) * a₄ * (π ^ 2 * x) +
        π ^ (2 * k + 4) * a₆ → π ^ k ∣ x ∧ π ^ k ∣ y := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro a₃ a₄ a₆ h
    obtain ⟨⟨x, rfl⟩, y, rfl⟩ := ih (a₃ := π * a₃) (a₄ := π * a₄) (a₆ := π ^ 2 * a₆)
      (by linear_combination h)
    obtain ⟨y, rfl⟩ := dvd_of_eq hπ (z := y) (2 * k + 4) 2 (π ^ (k + 1) * x ^ 3 + a₂ * x ^ 2 +
      π * a₄ * x + π * a₆ - a₁ * x * y - a₃ * y) (by linear_combination h)
    obtain ⟨x, rfl⟩ := hπ.prime.dvd_of_dvd_pow <| (hπ.prime.dvd_or_dvd <|
      dvd_of_eq' hπ (z := a₂ * x ^ 2) (2 * k + 5) (y ^ 2 + a₁ * x * y + a₃ * y - π ^ k * x ^ 3 -
        a₄ * x - a₆) (by linear_combination -h)).resolve_left h₂
    exact ⟨⟨x, by ring⟩, y, by ring⟩

lemma exists_shear' [PerfectField (ResidueField R)] (hb : π ∣ V.b₂) {a₃ a₆ : R}
    (h₃ : V.a₃ = π * a₃) (h₄ : π ∣ V.a₄) (h₆ : V.a₆ = π ^ 2 * a₆) : ∃ a₁ a₂ a₄ : R,
    ∃ V' : WeierstrassCurve R,
      V' = ⟨π * a₁, π * a₂, π * a₃, π * a₄, π ^ 2 * a₆⟩ ∧ (good K V).index = (good K V').index ∧
      V.Δ = V'.Δ ∧ (π ^ 3 ∣ V.b₈ ↔ π ∣ a₄) := by
  obtain ⟨s, ⟨a₁, h₁⟩, a₂, h₂⟩ := exists_shear hπ hb
  obtain ⟨a₄, h₄⟩ := h₄
  have e : (⟨1, 0, s, 0⟩ : VariableChange R) • V =
      ⟨π * a₁, π * a₂, π * a₃, π * (a₄ - s * a₃), π ^ 2 * a₆⟩ := by
    ext <;> simp [variableChange_def, *]
    ring
  refine ⟨a₁, a₂, _, _, e, (index_smul _).symm, by simp [variableChange_Δ], ?_⟩
  rw [← dvd_b₈_iff hπ, ← e]
  simp [variableChange_b₈]

variable [HenselianLocalRing R]

lemma index_star {k : ℕ} {a₁ a₂ a₃ a₄ a₆ : R} (h₂ : ¬π ∣ a₂) (hV : V = ⟨π * a₁, π * a₂,
    π ^ (k + 2) * a₃, π ^ (k + 3) * a₄, π ^ (2 * k + 4) * a₆⟩) [(V.baseChange K).IsElliptic]
    {r s} (h : Labels (α := ResidueField R) (good K V) r s) (hr : ∀ P ∉ good K V, (∃ z, r P z) ↔
      ∃ x y, xc P = algebraMap R K (π ^ (k + 2) * x) ∧ yc P = algebraMap R K (π ^ (k + 2) * y)) :
    (good K V).index = 2 + s.card := by
  have h₃ : π ∣ V.a₃ := ⟨π ^ (k + 1) * a₃, by rw [hV]; ring⟩
  have h₄ : π ∣ V.a₄ := ⟨π ^ (k + 2) * a₄, by rw [hV]; ring⟩
  have h₆ : π ∣ V.a₆ := ⟨π ^ (2 * k + 3) * a₆, by rw [hV]; ring⟩
  have sub := @sub_X _ _ _ _ π K _ _ _ V hπ a₁ a₂ (by rw [hV]) (by rw [hV]) 0 (π ^ k * a₃)
    (π ^ (k + 1) * a₄) (by rw [hV]; ring) (by rw [hV]; ring) h₆
  have root {P} (hP : P ∉ good K V) {x y} (hx : xc P = algebraMap R K (π ^ (0 + 1) * x))
      (hy : yc P = algebraMap R K (π ^ (0 + 2) * y)) (h : ¬π ∣ x) : π ∣ x + a₂ := by
    have := equation_of (ne_of_mem_of_not_mem (zero_mem _) hP).symm hx hy
    rw [hV] at this
    exact (hπ.prime.dvd_or_dvd (dvd_of_eq' hπ (z := x ^ 2 * (x + a₂)) 3
      (y ^ 2 + a₁ * x * y + π ^ k * a₃ * y - π ^ k * a₄ * x - π ^ (2 * k) * a₆)
      (by linear_combination -this))).resolve_left (mt hπ.prime.dvd_of_dvd_pow h)
  refine h.index_eq_succ (t := fun P => ∃ x y, xc P = algebraMap R K (π ^ (0 + 1) * x) ∧
    yc P = algebraMap R K (π ^ (0 + 2) * y) ∧ ¬π ∣ x) (fun P hP => ?_) ?_ ?_ ?_
  · obtain ⟨x, y, hx, hy⟩ := exists_deep hπ h₃ h₄ h₆ (i := 0) (j := 1) (fun x y h => by
      rw [hV] at h
      simpa using dvd_of_eq hπ (z := y) 2 2 (x ^ 3 + a₂ * x ^ 2 + π ^ (k + 1) * a₄ * x +
        π ^ (2 * k + 1) * a₆ - a₁ * x * y - π ^ k * a₃ * y) (by linear_combination h)) hP
    refine or_iff_not_imp_left.2 fun h => (hr P hP).2 ?_
    obtain ⟨x, rfl⟩ : π ∣ x := of_not_not fun h' => h ⟨x, y, hx, hy, h'⟩
    have := equation_of (ne_of_mem_of_not_mem (zero_mem _) hP).symm hx hy
    rw [hV] at this
    obtain ⟨⟨x, rfl⟩, y, rfl⟩ := deep_star hπ (a₁ := a₁) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (x := x)
      (y := y) h₂ k (by linear_combination this)
    exact ⟨x, y, by rw [hx]; ring_nf, by rw [hy]; ring_nf⟩
  · obtain ⟨z, hz, m, hm⟩ := hensel_cubic hπ (a := 1) (b := a₂) (c := π ^ (k + 1) * a₄)
      (d := π ^ (2 * k + 1) * a₆) (x := -a₂) ⟨π ^ (2 * k) * a₆ - π ^ k * a₄ * a₂, by ring⟩
      fun ⟨m, hm⟩ => h₂ (dvd_of_eq hπ 0 2 (m - π ^ k * a₄) (by linear_combination hm))
    obtain ⟨P, h0, hx, hy⟩ := exists_point (K := K) (V := V) (x := π * z) (y := π * 0)
      (by rw [hV]; linear_combination -π ^ 3 * hz)
    exact ⟨P, (not_mem_good hπ h₃ h₄ h₆).2 ⟨h0, _, _, hx, hy⟩, z, 0, by simpa using hx,
      by simpa using hy, fun ⟨n, hn⟩ => h₂ ⟨m - n, by linear_combination hm - hn⟩⟩
  · rintro P hP Q hQ ⟨x₁, y₁, hx₁, hy₁, e₁⟩ ⟨x₂, y₂, hx₂, hy₂, e₂⟩
    obtain ⟨⟨m, hm⟩, n, hn⟩ := And.intro (root hP hx₁ hy₁ e₁) (root hQ hx₂ hy₂ e₂)
    exact (sub hP hQ hx₁ hy₁ hx₂ hy₂).2 ⟨m - n, by linear_combination hm - hn⟩ fun ⟨l, hl⟩ =>
      e₁ (dvd_of_eq hπ 0 2 (l - 2 * x₁ * m - π ^ k * a₄) (by linear_combination hl - 2 * x₁ * hm))
  · rintro P hP Q hQ z ⟨x₁, y₁, hx₁, hy₁, e₁⟩ hz
    obtain ⟨x₂, y₂, hx₂, hy₂⟩ := (hr Q hQ).1 ⟨z, hz⟩
    exact (sub hP hQ hx₁ hy₁ (x₂ := π ^ (k + 1) * x₂) (y₂ := π ^ k * y₂) (by rw [hx₂]; ring_nf)
      (by rw [hy₂]; ring_nf)).1 fun ⟨l, hl⟩ => e₁ ⟨l + π ^ k * x₂, by linear_combination hl⟩

omit hπ in
theorem index_eq_of_tate
    (hk : Finite (ResidueField R) ∨ IsAlgClosed (ResidueField R)) (hπ : Irreducible π) {T c}
    (h : Tate π V T c) (hΔ : V.Δ ≠ 0) (hV : ¬Depth π V 12) : (good K V).index = c := by
  have : PerfectField (ResidueField R) := hk.elim (fun _ => inferInstance) fun _ => inferInstance
  have h0 : residue R π = 0 := (dvd_iff_residue hπ).1 dvd_rfl
  have hp {n : ℕ} {a : R} : π ∣ π ^ (n + 1) * a := (dvd_pow_self π n.succ_ne_zero).mul_right a
  have hE := isElliptic_of_ne (K := K) hΔ
  induction h with
  | good V h =>
    rw [good, E₀_eq_top, AddSubgroup.index_top]
    rw [baseChange, map_Δ]
    exact (mem_val.2 ⟨_, rfl⟩).eq_of_not_lt (mt (val_lt_one hπ).1 h)
  | mult V n h₃ h₄ h₆ hb hn hn' => exact index_mult hk hπ h₃ h₄ h₆ hb hn hn'
  | two V h₃ h₄ h₆ _ h =>
    refine AddSubgroup.index_eq_one.2 (eq_top_iff.2 fun P _ => of_not_not fun hP => h ?_)
    obtain ⟨h0, x, y, hx, hy⟩ := (not_mem_good hπ h₃ h₄ h₆).1 hP
    obtain ⟨⟨a₃, h₃⟩, a₄, h₄⟩ := And.intro h₃ h₄
    exact ⟨y ^ 2 + V.a₁ * x * y + a₃ * y - π * x ^ 3 - V.a₂ * x ^ 2 - a₄ * x, by
      linear_combination π * y * h₃ - π * x * h₄ - equation_of h0 hx hy⟩
  | three V h₃ h₄ h₆ hb h =>
    obtain ⟨⟨a₃, h₃⟩, a₆, h₆⟩ := And.intro h₃ h₆
    obtain ⟨a₁, a₂, a₄, V, rfl, e, e', e''⟩ := exists_shear' (K := K) hπ hb h₃ h₄ h₆
    have := isElliptic_of_ne (K := K) (e' ▸ hΔ)
    rw [e''] at h
    have bad := @not_mem_good _ _ _ _ _ K _ _ _ ⟨π * a₁, π * a₂, π * a₃, π * a₄, π ^ 2 * a₆⟩ hπ
      ⟨_, rfl⟩ ⟨_, rfl⟩ hp
    refine e ▸ Labels.index_eq (r := fun _ _ => True) (s := {()}) ⟨fun _ => iff_of_true (by simp) ?_,
      fun P hP Q hQ _ _ _ _ => iff_of_true (of_not_not fun hPQ => h ?_) rfl⟩ (by simp)
    · obtain ⟨w, hw⟩ := exists_inv hπ h
      obtain ⟨z, hz, -⟩ := hensel_cubic hπ (a := π) (b := π * a₂) (c := a₄) (d := a₆) (x := -a₆ * w)
        ⟨(-a₆ * w) ^ 3 + a₂ * (-a₆ * w) ^ 2, by linear_combination -a₆ * hw⟩
        (by simpa [dvd_iff_residue hπ, h0] using h)
      obtain ⟨P, h0, hx, hy⟩ := exists_point (K := K) (V := ⟨π * a₁, π * a₂, π * a₃, π * a₄,
        π ^ 2 * a₆⟩) (x := π * z) (y := π * 0) (by linear_combination -π ^ 2 * hz)
      exact ⟨P, bad.2 ⟨h0, _, _, hx, hy⟩, trivial⟩
    obtain ⟨⟨-, x₁, y₁, hx₁, hy₁⟩, -, x₂, y₂, hx₂, hy₂⟩ := And.intro (bad.1 hP) (bad.1 hQ)
    obtain ⟨l, -, hl⟩ := (sub_bad hπ rfl rfl ⟨_, rfl⟩ ⟨_, rfl⟩ hp hP hQ hx₁ hy₁ hx₂ hy₂).1 hPQ
    exact dvd_of_eq' hπ 1 (l * (y₁ - y₂) - (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) -
      a₂ * (x₁ + x₂) + a₁ * y₁) (by linear_combination -hl)
  | four V a₃ a₆ h₃ h₄ h₆ hb h₈ h =>
    obtain ⟨a₁, a₂, a₄, V, rfl, e, e', e''⟩ := exists_shear' (K := K) hπ hb h₃ h₄ h₆
    have := isElliptic_of_ne (K := K) (e' ▸ hΔ)
    obtain ⟨a₄, rfl⟩ := e''.1 h₈
    obtain ⟨w, hw⟩ := exists_inv hπ (u := a₃ ^ 2 + 4 * a₆) fun ⟨m, hm⟩ =>
      h ⟨m, by rw [b₆, h₃, h₆]; linear_combination π ^ 2 * hm⟩
    have hs : (redPoly 0 1 a₃ (-a₆)).Separable := Separable.map ⟨-4 * C w, C w * (2 * X + C a₃), by
      have := congrArg C hw
      simp [map_ofNat] at this ⊢
      linear_combination this⟩
    rw [e, (labels_Y hπ (e := 0) (a₄ := a₄) rfl rfl (by ring) (by ring) rfl hs).index_eq fun P hP => ?_,
      card_roots_quadratic hπ hπ.not_dvd_one hs]
    · split_ifs <;> rfl
    obtain ⟨x, y, h⟩ := exists_deep hπ ⟨_, rfl⟩ ⟨_, rfl⟩ hp (i := 0) (j := 0) (by simp) hP
    exact ⟨_, y, ⟨x, h⟩, rfl⟩
  | star0 a₁ a₂ a₃ a₄ a₆ hs =>
    rw [← pow_zero π] at hs
    rw [(labels_X hπ rfl rfl rfl rfl rfl hs).index_eq fun P hP => ?_,
      Multiset.toFinset_card_of_nodup (nodup_roots hs), pow_zero]
    obtain ⟨x, y, h⟩ := exists_deep hπ hp hp hp (i := 0) (j := 1) (fun x y h => by
      simpa using dvd_of_eq hπ (z := y) 2 2 (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆ - a₁ * x * y - a₃ * y)
        (by linear_combination h)) hP
    exact ⟨_, x, ⟨y, h⟩, rfl⟩
  | starOdd k a₁ a₂ a₃ a₄ a₆ h₂ hs =>
    rw [index_star hπ h₂ rfl (labels_Y hπ (e := k + 1) rfl rfl rfl rfl rfl hs) fun P _ =>
      ⟨fun ⟨_, y, ⟨x, h⟩, _⟩ => ⟨x, y, h⟩, fun ⟨x, y, h⟩ => ⟨_, y, ⟨x, h⟩, rfl⟩⟩,
      card_roots_quadratic hπ hπ.not_dvd_one hs]
    split_ifs <;> rfl
  | starEven k a₁ a₂ a₃ a₄ a₆ h₂ hs =>
    have e : redPoly 0 a₂ a₄ a₆ = redPoly (π ^ (k + 1)) a₂ a₄ a₆ := by simp [redPoly, h0]
    rw [index_star hπ (k := k) (a₃ := π * a₃) (a₆ := π * a₆) h₂ (by congr 1 <;> ring)
      (labels_X hπ (e := k + 1) rfl rfl rfl rfl rfl (e ▸ hs)) fun P hP =>
      ⟨fun ⟨_, x, ⟨y, h⟩, _⟩ => ⟨x, π * y, h.1, by rw [h.2]; ring_nf⟩, fun h => ?_⟩,
      ← e, card_roots_quadratic hπ h₂ hs]
    · split_ifs <;> rfl
    obtain ⟨x, y, hx, hy⟩ := h
    obtain ⟨y, rfl⟩ := dvd_of_eq hπ (z := y) (2 * k + 4) 2 (π ^ (k + 1) * x ^ 3 + a₂ * x ^ 2 +
      a₄ * x + a₆ - a₁ * x * y - a₃ * y) (by
        linear_combination equation_of (ne_of_mem_of_not_mem (zero_mem _) hP).symm hx hy)
    exact ⟨_, x, ⟨y, hx, by rw [hy]; ring_nf⟩, rfl⟩
  | fourStar a₁ a₂ a₃ a₄ a₆ hs =>
    rw [(labels_Y hπ (e := 1) (a₂ := π * a₂) rfl (by ring) rfl rfl rfl hs).index_eq fun P hP => ?_,
      card_roots_quadratic hπ hπ.not_dvd_one hs]
    · split_ifs <;> rfl
    obtain ⟨x, y, h⟩ := exists_deep hπ hp hp hp (fun x y => deep_two hπ) hP
    exact ⟨_, y, ⟨x, h⟩, rfl⟩
  | threeStar a₁ a₂ a₃ a₄ a₆ h =>
    have e : (redPoly (π ^ 1) (π * a₂) a₄ a₆).degree = 1 := by
      simpa [redPoly, h0] using degree_linear ((dvd_iff_residue hπ).not.1 h)
    rw [(labels_X hπ (e := 1) (a₂ := π * a₂) rfl (by ring) rfl rfl rfl
      (PerfectField.separable_of_irreducible (irreducible_of_degree_eq_one e))).index_eq
      fun P hP => ?_, roots_degree_eq_one e]
    · rfl
    obtain ⟨x, y, h⟩ := exists_deep hπ hp hp hp (fun x y => deep_three hπ) hP
    exact ⟨_, x, ⟨y, h⟩, rfl⟩
  | twoStar a₁ a₂ a₃ a₄ a₆ h =>
    have e : redPoly (π ^ 1) (π * a₂) (π * a₄) a₆ = C (residue R a₆) := by simp [redPoly, h0]
    rw [(labels_X hπ (e := 1) (a₂ := π * a₂) (a₄ := π * a₄) rfl (by ring) (by ring) rfl rfl
      (e ▸ (separable_C _).2 (Ne.isUnit ((dvd_iff_residue hπ).not.1 h)))).index_eq
      fun P hP => ?_, e, roots_C]
    · rfl
    obtain ⟨x, y, h⟩ := exists_deep hπ hp hp hp
      (fun x y h => @deep_three _ _ _ _ _ hπ a₁ a₂ a₃ (π * a₄) a₆ x y (by linear_combination h)) hP
    exact ⟨_, x, ⟨y, h⟩, rfl⟩
  | change V T c γ _ ih =>
    have h : (γ • V).Δ ≠ 0 := by simpa [variableChange_Δ]
    rw [← index_smul γ, ih h (mt (reach_smul γ).1 hV) (isElliptic_of_ne h)]
  | rescale => exact (hV ⟨1, by simp⟩).elim

end Map
