import Gln.AbelianVarieties.EllipticCurves.TateBadReductionPoints

namespace Map
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical

section
variable {A α : Type*} [AddCommGroup A] {H : AddSubgroup A} {r : A → α → Prop} {s : Finset α}

variable (H r s) in
def Labels : Prop := (∀ z, z ∈ s ↔ ∃ a ∉ H, r a z) ∧
  ∀ a ∉ H, ∀ b ∉ H, ∀ z w, r a z → r b w → (a - b ∈ H ↔ z = w)

lemma Labels.index_eq (h : Labels H r s) (hr : ∀ a ∉ H, ∃ z, r a z) : H.index = 1 + s.card := by
  choose g hg hg' using fun z : s => (h.1 z).1 z.2
  have : Function.Bijective fun z : Option s => (QuotientAddGroup.mk (z.elim 0 g) : A ⧸ H) := by
    refine ⟨?_, QuotientAddGroup.mk_surjective.forall.2 fun a => ?_⟩
    · rintro (_ | z) (_ | w) <;> simp [QuotientAddGroup.eq_iff_sub_mem, eq_comm (a := (0 : A ⧸ H)), hg]
      exact fun e => Subtype.ext ((h.2 _ (hg z) _ (hg w) _ _ (hg' z) (hg' w)).1 e)
    by_cases ha : a ∈ H
    · exact ⟨none, QuotientAddGroup.eq_iff_sub_mem.2 (by simpa)⟩
    obtain ⟨z, hz⟩ := hr a ha
    exact ⟨some ⟨z, (h.1 z).2 ⟨a, ha, hz⟩⟩,
      QuotientAddGroup.eq_iff_sub_mem.2 ((h.2 _ (hg _) _ ha _ _ (hg' _) hz).2 rfl)⟩
  simp [AddSubgroup.index, ← Nat.card_eq_of_bijective _ this, add_comm]

lemma Labels.index_eq_succ (h : Labels H r s) {t : A → Prop} (hr : ∀ a ∉ H, t a ∨ ∃ z, r a z)
    (h₀ : ∃ a ∉ H, t a) (h₁ : ∀ a ∉ H, ∀ b ∉ H, t a → t b → a - b ∈ H)
    (h₂ : ∀ a ∉ H, ∀ b ∉ H, ∀ z, t a → r b z → a - b ∉ H) : H.index = 2 + s.card := by
  rw [Labels.index_eq (r := fun a z => Option.elim z (t a) (r a)) (s := s.insertNone) ⟨?_, ?_⟩ ?_,
    Finset.card_insertNone]
  · omega
  · rintro (_ | z) <;> simp [h.1, h₀]
  · rintro a ha b hb (_ | z) (_ | w) e e'
    · simpa using h₁ a ha b hb e e'
    · simpa using h₂ a ha b hb w e e'
    · simpa [← neg_mem_iff (x := a - b)] using h₂ b hb a ha z e' e
    · simpa using h.2 a ha b hb z w e e'
  · exact fun a ha => Option.exists.2 (hr a ha)
end

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}
  (hπ : Irreducible π)
include hπ

lemma exists_inv {u : R} (h : ¬π ∣ u) : ∃ w, u * w = 1 :=
  (notMem_maximalIdeal.1 (by rwa [hπ.maximalIdeal_eq, Ideal.mem_span_singleton])).exists_right_inv

lemma dvd_of_eq' {z : R} (n : ℕ) (w : R) (h : π ^ n * z = π ^ (n + 1) * w) : π ∣ z :=
  ⟨w, mul_left_cancel₀ (pow_ne_zero n hπ.ne_zero) (by rw [h]; ring)⟩

lemma dvd_of_sq_mul {a b : R} (ha : ¬π ∣ a) (m : ℕ) : ∀ x, x ^ 2 * a = π ^ (2 * m + 1) * b → π ∣ b := by
  have key {x c} (h : x ^ 2 * a = π * c) : π ∣ x :=
    hπ.prime.dvd_of_dvd_pow ((hπ.prime.dvd_or_dvd ⟨c, h⟩).resolve_right ha)
  induction m with
  | zero =>
    intro x h
    obtain ⟨x, rfl⟩ := key (x := x) (c := b) (by simpa using h)
    exact ⟨x ^ 2 * a, mul_left_cancel₀ hπ.ne_zero (by linear_combination -h)⟩
  | succ m ih =>
    intro x h
    obtain ⟨x, rfl⟩ := key (x := x) (c := π ^ (2 * m + 2) * b) (by linear_combination h)
    exact ih x (mul_left_cancel₀ (pow_ne_zero 2 hπ.ne_zero) (by linear_combination h))

lemma hensel_cubic [HenselianLocalRing R] {a b c d x : R} (h : π ∣ a * x ^ 3 + b * x ^ 2 + c * x + d)
    (h' : ¬π ∣ 3 * a * x ^ 2 + 2 * b * x + c) :
    ∃ z, a * z ^ 3 + b * z ^ 2 + c * z + d = 0 ∧ π ∣ z - x := by
  obtain ⟨D, hD⟩ := h
  generalize hc : 3 * a * x ^ 2 + 2 * b * x + c = u at h'
  have hm {r : R} : r ∈ maximalIdeal R ↔ π ∣ r := by
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
  obtain ⟨w, hw, hw'⟩ := HenselianLocalRing.is_henselian
    (X ^ 3 + C u * X ^ 2 + C ((b + 3 * a * x) * π * D) * X + C (a * (π * D * (π * D)))) (by monicity!) (-u)
    (hm.2 ⟨a * π * D ^ 2 - (b + 3 * a * x) * D * u, by simp; ring⟩)
    (notMem_maximalIdeal.1 fun h => h' (hπ.prime.dvd_of_dvd_pow (n := 2) (by
      obtain ⟨m, hm⟩ := hm.1 h
      exact ⟨m - (b + 3 * a * x) * D, by simp at hm; linear_combination hm⟩)))
  obtain ⟨i, hi⟩ := exists_inv hπ (u := w) fun h => h' (by simpa using dvd_sub (hm.1 hw') h)
  simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hw
  exact ⟨x + π * D * i, by
    linear_combination hD + π * D * i * hc + π * D * i ^ 3 * hw - π * D * ((w * i) ^ 2 + w * i + 1 +
      u * i * (w * i + 1) + (b + 3 * a * x) * π * D * i ^ 2) * hi, D * i, by ring⟩

lemma labels_cubic [HenselianLocalRing R] {A : Type*} [AddCommGroup A] {H : AddSubgroup A}
    {r : A → R → Prop} {a b c d : R} (hs : (redPoly a b c d).Separable)
    (root : ∀ P ∉ H, ∀ x, r P x → π ∣ a * x ^ 3 + b * x ^ 2 + c * x + d)
    (pt : ∀ x, a * x ^ 3 + b * x ^ 2 + c * x + d = 0 → ∃ P ∉ H, r P x)
    (sub : ∀ P ∉ H, ∀ Q ∉ H, ∀ x y, r P x → r Q y → (¬π ∣ x - y → P - Q ∉ H) ∧
      (π ∣ x - y → ¬π ∣ 3 * a * x ^ 2 + 2 * b * x + c → P - Q ∈ H)) :
    Labels H (fun P z => ∃ x, r P x ∧ residue R x = z) (redPoly a b c d).roots.toFinset := by
  have mem {x} : residue R x ∈ (redPoly a b c d).roots.toFinset ↔
      π ∣ a * x ^ 3 + b * x ^ 2 + c * x + d := by
    rw [dvd_iff_residue hπ, Multiset.mem_toFinset, mem_roots hs.ne_zero]
    simp [redPoly]
  have simple {x} (h : π ∣ a * x ^ 3 + b * x ^ 2 + c * x + d) :
      ¬π ∣ 3 * a * x ^ 2 + 2 * b * x + c := fun h' => by
    rw [dvd_iff_residue hπ] at h h'
    apply hs.aeval_derivative_ne_zero (x := residue R x) (by simpa [redPoly] using h)
    simp [redPoly, map_ofNat] at h' ⊢
    linear_combination h'
  have eq {x y} : residue R x = residue R y ↔ π ∣ x - y := by
    rw [dvd_iff_residue hπ, map_sub, sub_eq_zero]
  refine ⟨residue_surjective.forall.2 fun x => ⟨fun h => ?_, ?_⟩, ?_⟩
  · obtain ⟨z, hz, hz'⟩ := hensel_cubic hπ (mem.1 h) (simple (mem.1 h))
    obtain ⟨P, hP, h⟩ := pt z hz
    exact ⟨P, hP, z, h, eq.2 hz'⟩
  · rintro ⟨P, hP, x, h, e⟩
    exact e ▸ mem.2 (root P hP x h)
  rintro P hP Q hQ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  obtain ⟨k, k'⟩ := sub P hP Q hQ x y hx hy
  exact ⟨fun h => eq.2 (not_imp_not.1 k h), fun h => k' (eq.1 h) (simple (root P hP x hx))⟩

variable {a₁ a₂ : R} (h₁ : V.a₁ = π * a₁) (h₂ : V.a₂ = π * a₂)
include h₁ h₂

section
variable (h₃ : π ∣ V.a₃) (h₄ : π ∣ V.a₄) (h₆ : π ∣ V.a₆)
  {P Q : (V.baseChange K).toAffine.Point} (hP : P ∉ good K V) (hQ : Q ∉ good K V)
  {x₁ y₁ x₂ y₂ : R} (hx₁ : xc P = algebraMap R K x₁) (hy₁ : yc P = algebraMap R K y₁)
  (hx₂ : xc Q = algebraMap R K x₂) (hy₂ : yc Q = algebraMap R K y₂)
include h₃ h₄ h₆ hP hQ hx₁ hy₁ hx₂ hy₂

lemma sub_bad : (P - Q ∉ good K V → ∃ l, π * l * (x₁ - x₂) = y₁ + y₂ + V.a₁ * x₂ + V.a₃ ∧
      π * l * (y₁ - y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + V.a₂ * (x₁ + x₂) + V.a₄ - V.a₁ * y₁) ∧
    ∀ l, x₁ ≠ x₂ ∧ π * l * (x₁ - x₂) = y₁ + y₂ + V.a₁ * x₂ + V.a₃ ∨ y₁ ≠ y₂ ∧
      π * l * (y₁ - y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + V.a₂ * (x₁ + x₂) + V.a₄ - V.a₁ * y₁ →
      P - Q ∉ good K V := by
  have hy : yc (-Q) = algebraMap R K (-y₂ - V.a₁ * x₂ - V.a₃) := by
    simp [yCoord_neg (P := Q) fun e => hQ (e ▸ zero_mem _), hx₂, hy₂]
  rw [← xCoord_neg₆] at hx₂
  rw [← neg_mem_iff] at hQ
  rw [sub_eq_add_neg]
  refine ⟨fun h => ?_, fun l h => add_not_mem_of_slope hπ h₃ h₄ h₆ hP hQ hx₁ hy₁ hx₂ hy (l := π * l)
    ⟨π * l ^ 2 + π * a₁ * l - a₂, by rw [h₁, h₂]; ring⟩ (by grind)⟩
  obtain ⟨l, ⟨m, hm⟩, e₁, e₂⟩ := slope_of_add_not_mem hπ h₃ h₄ h₆ hP hQ hx₁ hy₁ hx₂ hy h
  obtain ⟨l, rfl⟩ := hπ.prime.dvd_of_dvd_pow (a := l) (n := 2)
    ⟨m - a₁ * l + a₂, by rw [h₁, h₂] at hm; linear_combination hm⟩
  exact ⟨l, by linear_combination e₁, by linear_combination e₂⟩
end

variable {e : ℕ} {a a₃ a₄ a₆ : R} (h₄ : V.a₄ = π ^ (e + 2) * a₄)
include h₄

lemma sub_X (h₃ : V.a₃ = π ^ (e + 2) * a₃) (h₆ : π ∣ V.a₆)
    {P Q : (V.baseChange K).toAffine.Point} (hP : P ∉ good K V) (hQ : Q ∉ good K V) {x₁ y₁ x₂ y₂ : R}
    (hx₁ : xc P = algebraMap R K (π ^ (e + 1) * x₁)) (hy₁ : yc P = algebraMap R K (π ^ (e + 2) * y₁))
    (hx₂ : xc Q = algebraMap R K (π ^ (e + 1) * x₂)) (hy₂ : yc Q = algebraMap R K (π ^ (e + 2) * y₂)) :
    (¬π ∣ x₁ - x₂ → P - Q ∉ good K V) ∧
      (π ∣ x₁ - x₂ → ¬π ∣ 3 * π ^ e * x₁ ^ 2 + 2 * a₂ * x₁ + a₄ → P - Q ∈ good K V) := by
  obtain ⟨k, k'⟩ := sub_bad hπ h₁ h₂ ⟨π ^ (e + 1) * a₃, by rw [h₃]; ring⟩
    ⟨π ^ (e + 1) * a₄, by rw [h₄]; ring⟩ h₆ hP hQ hx₁ hy₁ hx₂ hy₂
  rw [h₁, h₂, h₃, h₄] at k k'
  refine ⟨fun h => ?_, fun ⟨m, hm⟩ h => of_not_not fun h' => h ?_⟩
  · obtain ⟨w, hw⟩ := exists_inv hπ h
    exact k' (w * (y₁ + y₂ + a₁ * x₂ + a₃)) (.inl ⟨fun e => h (by
      simp [mul_left_cancel₀ (pow_ne_zero _ hπ.ne_zero) e]),
      by linear_combination π ^ (e + 2) * (y₁ + y₂ + a₁ * x₂ + a₃) * hw⟩)
  obtain ⟨l, -, hl⟩ := k h'
  obtain rfl : x₂ = x₁ - π * m := by linear_combination -hm
  exact dvd_of_eq' hπ (e + 2) (l * (y₁ - y₂) + a₁ * y₁ + π ^ e * m * (3 * x₁ - π * m) + a₂ * m)
    (by linear_combination -hl)

variable [HenselianLocalRing R] [(V.baseChange K).IsElliptic]

lemma labels_X (h₃ : V.a₃ = π ^ (e + 2) * a₃) (h₆ : V.a₆ = π ^ (2 * e + 3) * a₆)
    (hs : (redPoly (π ^ e) a₂ a₄ a₆).Separable) :
    Labels (good K V) (fun P z => ∃ x, (∃ y, xc P = algebraMap R K (π ^ (e + 1) * x) ∧
      yc P = algebraMap R K (π ^ (e + 2) * y)) ∧ residue R x = z)
      (redPoly (π ^ e) a₂ a₄ a₆).roots.toFinset := by
  have h₆' : π ∣ V.a₆ := ⟨π ^ (2 * e + 2) * a₆, by rw [h₆]; ring⟩
  refine labels_cubic hπ hs (fun P hP x ⟨y, hx, hy⟩ => ?_) (fun z hz => ?_)
    fun P hP Q hQ _ _ ⟨_, hx₁, hy₁⟩ ⟨_, hx₂, hy₂⟩ => sub_X hπ h₁ h₂ h₄ h₃ h₆' hP hQ hx₁ hy₁ hx₂ hy₂
  · have := equation_of (ne_of_mem_of_not_mem (zero_mem _) hP).symm hx hy
    rw [h₁, h₂, h₃, h₄, h₆] at this
    exact dvd_of_eq' hπ (2 * e + 3) (y ^ 2 + a₁ * x * y + a₃ * y) (by linear_combination -this)
  · obtain ⟨P, h0, hx, hy⟩ := exists_point (K := K) (V := V) (x := π ^ (e + 1) * z)
      (y := π ^ (e + 2) * 0) (by rw [h₂, h₄, h₆]; linear_combination -π ^ (2 * e + 3) * hz)
    exact ⟨P, (not_mem_good hπ ⟨π ^ (e + 1) * a₃, by rw [h₃]; ring⟩
      ⟨π ^ (e + 1) * a₄, by rw [h₄]; ring⟩ h₆').2 ⟨h0, π ^ e * z, 0, by rw [hx]; ring_nf,
      by simp [hy]⟩, 0, hx, hy⟩

lemma labels_Y (h₃ : V.a₃ = π ^ (e + 1) * a₃) (h₆ : V.a₆ = π ^ (2 * e + 2) * a₆)
    (hs : (redPoly 0 1 a₃ (-a₆)).Separable) :
    Labels (good K V) (fun P z => ∃ y, (∃ x, xc P = algebraMap R K (π ^ (e + 1) * x) ∧
      yc P = algebraMap R K (π ^ (e + 1) * y)) ∧ residue R y = z)
      (redPoly 0 1 a₃ (-a₆)).roots.toFinset := by
  have h₃' : π ∣ V.a₃ := ⟨π ^ e * a₃, by rw [h₃]; ring⟩
  have h₄' : π ∣ V.a₄ := ⟨π ^ (e + 1) * a₄, by rw [h₄]; ring⟩
  have h₆' : π ∣ V.a₆ := ⟨π ^ (2 * e + 1) * a₆, by rw [h₆]; ring⟩
  refine labels_cubic hπ hs (fun P hP y ⟨x, hx, hy⟩ => ?_) (fun z hz => ?_)
    fun P hP Q hQ y₁ y₂ ⟨x₁, hx₁, hy₁⟩ ⟨x₂, hx₂, hy₂⟩ => ?_
  · have := equation_of (ne_of_mem_of_not_mem (zero_mem _) hP).symm hx hy
    rw [h₁, h₂, h₃, h₄, h₆] at this
    exact dvd_of_eq' hπ (2 * e + 2) (π ^ e * x ^ 3 + a₂ * x ^ 2 + a₄ * x - a₁ * x * y)
      (by linear_combination this)
  · obtain ⟨P, h0, hx, hy⟩ := exists_point (K := K) (V := V) (x := π ^ (e + 1) * 0)
      (y := π ^ (e + 1) * z) (by rw [h₃, h₆]; linear_combination π ^ (2 * e + 2) * hz)
    exact ⟨P, (not_mem_good hπ h₃' h₄' h₆').2 ⟨h0, 0, π ^ e * z, by simp [hx], by rw [hy]; ring_nf⟩,
      0, hx, hy⟩
  obtain ⟨k, k'⟩ := sub_bad hπ h₁ h₂ h₃' h₄' h₆' hP hQ hx₁ hy₁ hx₂ hy₂
  rw [h₁, h₂, h₃, h₄] at k k'
  refine ⟨fun h => ?_, fun ⟨m, hm⟩ h => of_not_not fun h' => h ?_⟩
  · obtain ⟨w, hw⟩ := exists_inv hπ h
    exact k' (w * (π ^ e * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) + a₂ * (x₁ + x₂) + a₄ - a₁ * y₁)) (.inr
      ⟨fun e => h (by simp [mul_left_cancel₀ (pow_ne_zero _ hπ.ne_zero) e]), by
        linear_combination π ^ (e + 2) *
          (π ^ e * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) + a₂ * (x₁ + x₂) + a₄ - a₁ * y₁) * hw⟩)
  obtain ⟨l, hl, -⟩ := k h'
  exact dvd_of_eq' hπ (e + 1) (l * (x₁ - x₂) - a₁ * x₂ + m)
    (by linear_combination π ^ (e + 1) * hm - hl)

end Map
