import Gln.AbelianVarieties.EllipticCurves.CoordinateScaling

namespace Map
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical nonZeroDivisors
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}

variable (π V) in
def Reach (i j k l m : ℕ) : Prop := ∃ γ : VariableChange R, π ^ i ∣ (γ • V).a₁ ∧
  π ^ j ∣ (γ • V).a₂ ∧ π ^ k ∣ (γ • V).a₃ ∧ π ^ l ∣ (γ • V).a₄ ∧ π ^ m ∣ (γ • V).a₆

variable (π V) in
def Depth (e : ℕ) : Prop :=
  Reach π V ((e + 11) / 12) ((2 * e + 11) / 12) ((3 * e + 11) / 12) ((4 * e + 11) / 12)
    ((6 * e + 11) / 12)

variable (π V) in
def Star (n : ℕ) : Prop := Reach π V 1 1 ((n + 4) / 2) ((n + 5) / 2) (n + 3)

def Kodaira.depth : Kodaira → ℕ
  | .I _ => 0 | .II => 2 | .III => 3 | .IV => 4 | .Istar _ => 6 | .IVstar => 8 | .Obj13 => 9
  | .IIstar => 10

variable (π V) in
def IsType (T : Kodaira) : Prop := Depth π V T.depth ∧ ¬Depth π V (T.depth + 1) ∧
  ∀ n, (T = .I n → π ^ n ∣ V.Δ ∧ ¬π ^ (n + 1) ∣ V.Δ) ∧
    (T = .Istar n → Star π V n ∧ ¬Star π V (n + 1))

lemma Reach.mono {i j k l m i' j' k' l' m' : ℕ} (h : Reach π V i j k l m) (hi : i' ≤ i)
    (hj : j' ≤ j) (hk : k' ≤ k) (hl : l' ≤ l) (hm : m' ≤ m) : Reach π V i' j' k' l' m' :=
  have ⟨γ, h₁, h₂, h₃, h₄, h₆⟩ := h
  ⟨γ, (pow_dvd_pow π hi).trans h₁, (pow_dvd_pow π hj).trans h₂, (pow_dvd_pow π hk).trans h₃,
    (pow_dvd_pow π hl).trans h₄, (pow_dvd_pow π hm).trans h₆⟩

lemma Depth.mono {e e' : ℕ} (h : Depth π V e) (he : e' ≤ e) : Depth π V e' := by
  apply Reach.mono h <;> omega

lemma Star.mono {n n' : ℕ} (h : Star π V n) (hn : n' ≤ n) : Star π V n' := by
  apply Reach.mono h <;> omega

lemma reach_smul {i j k l m : ℕ} (γ : VariableChange R) :
    Reach π (γ • V) i j k l m ↔ Reach π V i j k l m :=
  ⟨fun ⟨δ, h⟩ => ⟨δ * γ, mul_smul δ γ V ▸ h⟩,
    fun ⟨δ, h⟩ => ⟨δ * γ⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩

lemma isType_smul {T} (γ : VariableChange R) : IsType π (γ • V) T ↔ IsType π V T := by
  simp only [IsType, Depth, Star, reach_smul, variableChange_Δ, ← Units.val_pow_eq_pow_val,
    Units.dvd_mul_left]

lemma IsType.not_depth {T} (h : IsType π V T) : ¬Depth π V 12 := fun h' =>
  h.2.1 (h'.mono (by cases T <;> simp [Kodaira.depth]))

lemma IsType.unique {T T'} (h : IsType π V T) (h' : IsType π V T') : T = T' := by
  have key {p : ℕ → Prop} (hp : ∀ {a b}, p a → b ≤ a → p b) {a b} (ha : p a ∧ ¬p (a + 1))
      (hb : p b ∧ ¬p (b + 1)) : a = b :=
    le_antisymm (not_lt.1 fun h => hb.2 (hp ha.1 h)) (not_lt.1 fun h => ha.2 (hp hb.1 h))
  have e := key Depth.mono ⟨h.1, h.2.1⟩ ⟨h'.1, h'.2.1⟩
  cases T <;> cases T' <;> simp only [Kodaira.depth, reduceCtorEq] at e ⊢ <;> try omega
  · exact congrArg _ (key (p := (π ^ · ∣ V.Δ)) (fun h l => (pow_dvd_pow π l).trans h)
      ((h.2.2 _).1 rfl) ((h'.2.2 _).1 rfl))
  · exact congrArg _ (key Star.mono ((h.2.2 _).2 rfl) ((h'.2.2 _).2 rfl))

theorem exists_smul_of_not_depth (hπ : Irreducible π) {V' : WeierstrassCurve R}
    (h : ¬Depth π V 12) (h' : ¬Depth π V' 12) {γ : VariableChange K}
    (e : γ • V.baseChange K = V'.baseChange K) : ∃ δ : VariableChange R, δ • V = V' := by
  wlog hu : ∃ u : R, algebraMap R K u = γ.u generalizing V V' γ
  · obtain ⟨δ, rfl⟩ := this h' h (γ := γ⁻¹) (by rw [← e, inv_smul_smul]) (by
      simpa [VariableChange.inv_def] using!
        (ValuationRing.isInteger_or_isInteger R (γ.u : K)).resolve_left hu)
    exact ⟨δ⁻¹, inv_smul_smul ..⟩
  obtain ⟨u, hu⟩ := hu
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset R⁰ {γ.r, γ.s, γ.t}
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩, t, ht⟩ := And.intro (hd γ.r (by simp))
    (And.intro (hd γ.s (by simp)) (hd γ.t (by simp)))
  obtain ⟨r, s, t, -, -, -, k₁, k₂, k₃, k₄, k₆⟩ := Scales.cancel (u := u) (r := d * r) (s := s)
      (t := d ^ 2 * t) (V := V) (W := V') (nonZeroDivisors.coe_ne_zero d) (by
    obtain ⟨k₁, k₂, k₃, k₄, k₆⟩ := smul_a γ (V.baseChange K)
    simp only [e, ← hu, baseChange_a] at k₁ k₂ k₃ k₄ k₆
    simp only [Scales, ← (IsFractionRing.injective R K).eq_iff, map_add, map_sub, map_mul, map_pow,
      map_ofNat, hr, hs, ht, Algebra.smul_def]
    generalize algebraMap R K d = d
    exact ⟨by linear_combination d * k₁, by linear_combination d ^ 2 * k₂,
      by linear_combination d ^ 3 * k₃, by linear_combination d ^ 4 * k₄,
      by linear_combination d ^ 6 * k₆⟩)
  obtain ⟨u, rfl⟩ : IsUnit u := by
    by_contra hu
    obtain ⟨w, rfl⟩ : π ∣ u := Ideal.mem_span_singleton.1 (hπ.maximalIdeal_eq ▸ hu)
    refine h ⟨⟨1, r, s, t⟩, ?_⟩
    simp only [variableChange_def, ← k₁, ← k₂, ← k₃, ← k₄, ← k₆]
    simp [mul_pow, mul_assoc]
  refine ⟨⟨u, r, s, t⟩, ?_⟩
  ext <;> simp [variableChange_def, ← k₁, ← k₂, ← k₃, ← k₄, ← k₆, ← mul_assoc, ← mul_pow]

lemma rescale_smul (hπ : π ≠ 0) (a₁ a₂ a₃ a₄ a₆ : R) :
    (⟨.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ), 0, 0, 0⟩ :
      VariableChange K) • baseChange ⟨π * a₁, π ^ 2 * a₂, π ^ 3 * a₃, π ^ 4 * a₄, π ^ 6 * a₆⟩ K =
      baseChange ⟨a₁, a₂, a₃, a₄, a₆⟩ K := by
  have := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ
  ext <;> simp [variableChange_def, this]

lemma not_depth_of_isMinimal (hπ : Irreducible π) (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsMinimal R] : ¬Depth π (W.integralModel R) 12 := by
  rintro ⟨γ, ⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, ⟨a₄, h₄⟩, a₆, h₆⟩
  have e := rescale_smul (K := K) hπ.ne_zero a₁ a₂ a₃ a₄ a₆
  rw [← show γ • W.integralModel R = ⟨_, _, _, _, _⟩ from WeierstrassCurve.ext
    (h₁.trans (by simp)) h₂ h₃ h₄ h₆, baseChange, ← map_variableChange, ← baseChange,
    baseChange_integralModel_eq, ← mul_smul] at e
  have hI : WeierstrassCurve.IsIntegral R _ := ⟨_, e⟩
  have : IsIntegral R ((1 : VariableChange K) • W) := IsMinimal.val_Δ_maximal.1
  have lt : val R K (algebraMap R K π) ^ 12 < 1 :=
    pow_lt_one' ((val_lt_one hπ).2 dvd_rfl) (by norm_num)
  have u1 : val R K (algebraMap R K γ.u) = 1 := (mem_val.2 ⟨_, rfl⟩).eq_of_not_lt
    fun h => hπ.not_isUnit (isUnit_of_dvd_unit ((val_lt_one hπ).1 h) γ.u.isUnit)
  refine (IsMinimal.val_Δ_maximal (R := R) (W := W)).not_gt hI (Subtype.coe_lt_coe.1 ?_)
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, one_smul,
    variableChange_Δ, map_mul]
  refine lt_mul_of_one_lt_left (by simpa [zero_lt_iff] using W.isUnit_Δ.ne_zero) ?_
  simpa [VariableChange.mul_def, VariableChange.map, u1] using
    (one_lt_inv₀ (by simpa [zero_lt_iff] using hπ.ne_zero)).2 lt

section Ladder
variable (hπ : Irreducible π) {γ : VariableChange R} {d l m : ℕ} {a₁ a₂ a₃ a₄ a₆ : R}
include hπ

lemma dvd_lead {n : ℕ} {a b u : R} (c : R) (e : u * a = π ^ n * (b + π * c))
    (h : π ^ (n + 1) ∣ a) : π ∣ b := by
  have := h.mul_left u
  rwa [e, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero),
    dvd_add_left (dvd_mul_right ..)] at this

lemma dvd_r_t (h₃ : π ∣ V.a₃) (h₄ : π ∣ V.a₄) (h₆ : π ∣ V.a₆) (k₃ : π ∣ (γ • V).a₃)
    (k₄ : π ∣ (γ • V).a₄) (k₆ : π ∣ (γ • V).a₆) : π ∣ γ.r ∧ π ∣ γ.t := by
  obtain ⟨-, -, e₃, e₄, e₆⟩ := smul_a γ V
  simp only [dvd_iff_residue hπ] at *
  apply_fun residue R at e₃ e₄ e₆
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, h₃, h₄, h₆, k₃, k₄, k₆] at e₃ e₄ e₆
  grind

lemma dvd_s (h₁ : π ∣ V.a₁) (h₂ : π ∣ V.a₂) (k₂ : π ∣ (γ • V).a₂) (hr : π ∣ γ.r) : π ∣ γ.s := by
  obtain ⟨-, e₂, -⟩ := smul_a γ V
  rw [dvd_iff_residue hπ] at *
  apply_fun residue R at e₂
  simpa [h₁, h₂, k₂, hr] using e₂

lemma y_step (hV : V = ⟨π * a₁, π * a₂, π ^ (d + 1) * a₃, π ^ (d + 2) * a₄, π ^ (2 * d + 2) * a₆⟩)
    (h : π ^ (d + 1) ∣ γ.r ∧ π ^ (d + 1) ∣ γ.t) : ∃ z, γ.t = π ^ (d + 1) * z ∧
      (π ^ (2 * d + 3) ∣ (γ • V).a₆ → π ∣ z ^ 2 + a₃ * z - a₆) ∧
      (π ^ (d + 2) ∣ (γ • V).a₃ → π ∣ 2 * z + a₃) := by
  obtain ⟨⟨r, hr⟩, z, hz⟩ := h
  obtain ⟨-, -, e₃, -, e₆⟩ := smul_a γ V
  refine ⟨z, hz, dvd_lead hπ (u := -γ.u ^ 6) (r * z * a₁ - r * a₄ - r ^ 2 * a₂ - π ^ d * r ^ 3) ?_,
    dvd_lead hπ (r * a₁) (e₃.trans ?_)⟩
  · rw [neg_mul, e₆, hV, hr, hz]
    ring
  · rw [hV, hr, hz]
    ring

lemma x_step (hV : V = ⟨π * a₁, π * a₂, π ^ (d + 2) * a₃, π ^ (d + 2) * a₄, π ^ (2 * d + 3) * a₆⟩)
    (h : π ^ (d + 1) ∣ γ.r ∧ π ^ (d + 1) ∣ γ.t) (k₂ : π ∣ (γ • V).a₂)
    (k₆ : π ^ (2 * d + 3) ∣ (γ • V).a₆) : π ^ (d + 2) ∣ γ.t ∧ ∃ z, γ.r = π ^ (d + 1) * z ∧
      (π ^ (2 * d + 4) ∣ (γ • V).a₆ → π ∣ π ^ d * z ^ 3 + a₂ * z ^ 2 + a₄ * z + a₆) ∧
      (π ^ (d + 3) ∣ (γ • V).a₄ → π ∣ 3 * π ^ d * z ^ 2 + 2 * a₂ * z + a₄) := by
  obtain ⟨t, ht, h₆, -⟩ :=
    y_step hπ (a₃ := π * a₃) (a₆ := π * a₆) (hV.trans (by congr 1 <;> ring)) h
  obtain ⟨e, he⟩ := h₆ k₆
  obtain ⟨t, rfl⟩ : π ∣ t :=
    hπ.prime.dvd_of_dvd_pow (n := 2) ⟨e + a₆ - a₃ * t, by linear_combination he⟩
  obtain ⟨z, hz⟩ := h.1
  obtain ⟨s, hs⟩ := dvd_s hπ (by simp [hV]) (by simp [hV]) k₂ ⟨π ^ d * z, by rw [hz]; ring⟩
  obtain ⟨-, -, -, e₄, e₆⟩ := smul_a γ V
  refine ⟨⟨t, by rw [ht]; ring⟩, z, hz, dvd_lead hπ (-t * a₃ - t ^ 2 - z * t * a₁) (e₆.trans ?_),
    dvd_lead hπ (-s * a₃ - (t + z * s) * a₁ - 2 * s * t) (e₄.trans ?_)⟩
  · rw [hV, ht, hz]
    ring
  · rw [hV, ht, hz, hs]
    ring

lemma ladder (hd : d ≤ 1 ∨ ¬π ∣ a₂)
    (hV : V = ⟨π * a₁, π * a₂, π ^ (d + 1) * a₃, π ^ (d + 2) * a₄, π ^ (2 * d + 2) * a₆⟩)
    (k₂ : π ∣ (γ • V).a₂) (k₃ : π ∣ (γ • V).a₃) (k₄ : π ^ (d + 2) ∣ (γ • V).a₄)
    (k₆ : π ^ (2 * d + 2) ∣ (γ • V).a₆) : π ^ (d + 1) ∣ γ.r ∧ π ^ (d + 1) ∣ γ.t := by
  induction d generalizing a₃ a₄ a₆ with
  | zero =>
    simpa using dvd_r_t hπ (by simp [hV]) (by simp [hV, sq, mul_assoc])
      (by simp [hV, sq, mul_assoc]) k₃ ((dvd_pow_self π two_ne_zero).trans k₄)
      ((dvd_pow_self π two_ne_zero).trans k₆)
  | succ d ih =>
    obtain ⟨ht, z, hz, h₆, h₄⟩ := x_step hπ (d := d) (a₄ := π * a₄) (a₆ := π * a₆)
      (hV.trans (by congr 1 <;> ring))
      (ih (a₃ := π * a₃) (a₄ := π * a₄) (a₆ := π ^ 2 * a₆) (hd.imp_left (by omega))
        (hV.trans (by congr 1 <;> ring)) ((pow_dvd_pow π (by omega)).trans k₄)
        ((pow_dvd_pow π (by omega)).trans k₆)) k₂ ((pow_dvd_pow π (by omega)).trans k₆)
    obtain ⟨⟨e, he⟩, f, hf⟩ := And.intro (h₆ k₆) (h₄ k₄)
    refine ⟨hz ▸ pow_succ π (d + 1) ▸ mul_dvd_mul_left _ ?_, ht⟩
    obtain hd | hd := hd
    · obtain rfl : d = 0 := by omega
      exact hπ.prime.dvd_of_dvd_pow (n := 3)
        ⟨z * f - 2 * e + a₄ * z + 2 * a₆, by linear_combination z * hf - 2 * he⟩
    · exact hπ.prime.dvd_of_dvd_pow (n := 2) ((hπ.prime.dvd_or_dvd
        ⟨3 * e - z * f - 2 * a₄ * z - 3 * a₆, by linear_combination 3 * he - z * hf⟩).resolve_left hd)

lemma Reach.y_stop (h : Reach π V 1 1 (d + 2) (d + 2) (2 * d + 3)) (hd : d ≤ 1 ∨ ¬π ∣ a₂)
    (hV : V = ⟨π * a₁, π * a₂, π ^ (d + 1) * a₃, π ^ (d + 2) * a₄, π ^ (2 * d + 2) * a₆⟩) :
    ∃ z, π ∣ z ^ 2 + a₃ * z - a₆ ∧ π ∣ 2 * z + a₃ :=
  have ⟨_, _, k₂, k₃, k₄, k₆⟩ := h
  have ⟨z, _, h₆, h₃⟩ := y_step hπ hV (ladder hπ hd hV (pow_one π ▸ k₂)
    ((dvd_pow_self π (by omega)).trans k₃) k₄ ((pow_dvd_pow π (by omega)).trans k₆))
  ⟨z, h₆ k₆, h₃ k₃⟩

lemma Reach.x_stop (h : Reach π V 1 1 1 (d + 3) (2 * d + 3 + m)) (hd : d ≤ 1 ∨ ¬π ∣ a₂)
    (hV : V = ⟨π * a₁, π * a₂, π ^ (d + 2) * a₃, π ^ (d + 2) * a₄, π ^ (2 * d + 3) * a₆⟩) :
    ∃ z, (m = 1 → π ∣ π ^ d * z ^ 3 + a₂ * z ^ 2 + a₄ * z + a₆) ∧
      π ∣ 3 * π ^ d * z ^ 2 + 2 * a₂ * z + a₄ :=
  have ⟨_, _, k₂, k₃, k₄, k₆⟩ := h
  have ⟨_, z, _, h₆, h₄⟩ := x_step hπ hV (ladder hπ (a₃ := π * a₃) (a₆ := π * a₆) hd
    (hV.trans (by congr 1 <;> ring)) (pow_one π ▸ k₂) (pow_one π ▸ k₃)
    ((pow_dvd_pow π (by omega)).trans k₄) ((pow_dvd_pow π (by omega)).trans k₆)) (pow_one π ▸ k₂)
    ((pow_dvd_pow π (by omega)).trans k₆)
  ⟨z, fun hm => h₆ (by simpa [hm] using k₆), h₄ k₄⟩

lemma Reach.low_stop (h : Reach π V 1 1 1 (1 + l) 2)
    (hV : V = ⟨π * a₁, π * a₂, π * a₃, π * a₄, π * a₆⟩) : π ∣ a₆ ∧ (l = 1 → π ∣ a₄) := by
  obtain ⟨γ, -, k₂, k₃, k₄, k₆⟩ := h
  obtain ⟨⟨r, hr⟩, t, ht⟩ := dvd_r_t hπ (by simp [hV]) (by simp [hV]) (by simp [hV])
    (pow_one π ▸ k₃) ((dvd_pow_self π (by omega)).trans k₄) ((dvd_pow_self π two_ne_zero).trans k₆)
  obtain ⟨s, hs⟩ := dvd_s hπ (by simp [hV]) (by simp [hV]) (pow_one π ▸ k₂) ⟨r, hr⟩
  obtain ⟨-, -, -, e₄, e₆⟩ := smul_a γ V
  refine ⟨dvd_lead hπ (r * a₄ + π * r ^ 2 * (a₂ + r) - t * a₃ - t ^ 2 - π * r * t * a₁)
    (e₆.trans ?_) k₆, fun hl => dvd_lead hπ (n := 1)
      (2 * r * a₂ - s * a₃ - (t + π * r * s) * a₁ + 3 * r ^ 2 - 2 * s * t) (e₄.trans ?_) (hl ▸ k₄)⟩
  · rw [hV, hr, ht]
    ring
  · rw [hV, hr, ht, hs]
    ring

lemma Depth.star_stop (h : Depth π V 7)
    (hV : V = ⟨π * a₁, π * a₂, π ^ 2 * a₃, π ^ 3 * a₄, π ^ 4 * a₆⟩) : π ∣ a₂ := by
  obtain ⟨γ, -, k₂, k₃, k₄, k₆⟩ := h
  have k := (dvd_pow_self π two_ne_zero).trans k₂
  obtain ⟨⟨r, hr⟩, -⟩ := ladder hπ (d := 1) (.inl le_rfl) hV k
    ((dvd_pow_self π two_ne_zero).trans k₃) k₄ k₆
  obtain ⟨s, hs⟩ := dvd_s hπ (by simp [hV]) (by simp [hV]) k ⟨π * r, by rw [hr]; ring⟩
  refine dvd_lead hπ (n := 1) (3 * r - s * a₁ - s ^ 2) ((smul_a γ V).2.1.trans ?_) k₂
  rw [hV, hr, hs]
  ring

lemma Depth.dvd_b₂ (h : Depth π V 1) (h₃ : π ∣ V.a₃) (h₄ : π ∣ V.a₄) (h₆ : π ∣ V.a₆) :
    π ∣ V.b₂ := by
  obtain ⟨γ, ⟨c₁, k₁⟩, ⟨c₂, k₂⟩, k₃, k₄, k₆⟩ := h
  obtain ⟨⟨r, hr⟩, -⟩ := dvd_r_t hπ h₃ h₄ h₆ (pow_one π ▸ k₃) (pow_one π ▸ k₄) (pow_one π ▸ k₆)
  obtain ⟨e₁, e₂, -⟩ := smul_a γ V
  exact ⟨γ.u ^ 2 * (π * c₁ ^ 2 + 4 * c₂) - 12 * r, by grind [b₂]⟩

lemma exists_shape [PerfectField (ResidueField R)] (h₃ : π ∣ V.a₃) (h₄ : π ∣ V.a₄)
    (h : π ∣ V.b₂) : ∃ (γ : VariableChange R) (a₁ a₂ a₃ a₄ : R),
      γ • V = ⟨π * a₁, π * a₂, π * a₃, π * a₄, V.a₆⟩ ∧ (γ • V).b₆ = V.b₆ ∧ (γ • V).b₈ = V.b₈ := by
  obtain ⟨s, ⟨a₁, h₁⟩, a₂, h₂⟩ := exists_shear hπ h
  obtain ⟨⟨a₃, h₃⟩, a₄, h₄⟩ := And.intro h₃ h₄
  refine ⟨⟨1, 0, s, 0⟩, a₁, a₂, a₃, a₄ - s * a₃, ?_, by simp [variableChange_b₆],
    by simp [variableChange_b₈]⟩
  ext <;> simp [variableChange_def, *]
  ring
end Ladder

section
variable {R' : Type*} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] (f : R →+* R')
  (hπ : Irreducible π) (hπ' : Irreducible (f π))
include hπ hπ'

lemma map_pow_dvd {n : ℕ} {a : R} : f π ^ n ∣ f a ↔ π ^ n ∣ a := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  simp [(u.isUnit.map f).dvd_mul_left, pow_dvd_pow_iff, hπ.ne_zero, hπ'.ne_zero, hπ.not_isUnit,
    hπ'.not_isUnit]

lemma not_separable {a b c d : R} {z : R'} (h : f π ∣ f a * z ^ 3 + f b * z ^ 2 + f c * z + f d)
    (h' : f π ∣ 3 * f a * z ^ 2 + 2 * f b * z + f c) : ¬(redPoly a b c d).Separable := fun hs => by
  have := isLocalHom_of hπ hπ'.not_isUnit
  rw [dvd_iff_residue hπ'] at h h'
  apply hs.eval₂_derivative_ne_zero (ResidueField.map f) (x := residue R' z)
    (by simpa [redPoly] using h)
  simp [redPoly, map_ofNat] at h' ⊢
  linear_combination h'

variable (K) in
theorem Tate.isType_map [PerfectField (ResidueField R)] {T c} (h : Tate π V T c) :
    ∃ (V₀ : WeierstrassCurve R) (γ : VariableChange K),
      γ • V.baseChange K = V₀.baseChange K ∧ Tate π V₀ T c ∧ IsType (f π) (V₀.map f) T := by
  have dv {a} (h : f π ∣ f a) : π ∣ a := by simpa [h] using map_pow_dvd f hπ hπ' (n := 1) (a := a)
  have mk {j k l m a₁ a₂ a₃ a₄ a₆} : Reach (f π) (.map ⟨π * a₁, π ^ j * a₂, π ^ k * a₃, π ^ l * a₄,
      π ^ m * a₆⟩ f) 1 j k l m := ⟨1, by simp⟩
  have mk' {k l m a₁ a₂ a₃ a₄ a₆} := pow_one π ▸ @mk 1 k l m a₁ a₂ a₃ a₄ a₆
  have h₀ {V} : Depth (f π) V 0 := ⟨1, by simp⟩
  have sh {V : WeierstrassCurve R} {T} (γ : VariableChange R) (h : IsType (f π) ((γ • V).map f) T) :
      IsType (f π) (V.map f) T := by rwa [← map_variableChange, isType_smul] at h
  have h' := h
  induction h' with
  | change V T c γ h' ih =>
    obtain ⟨V₀, δ, e, h⟩ := ih h'
    exact ⟨V₀, δ * γ.map (algebraMap R K), by rwa [mul_smul, baseChange, map_variableChange], h⟩
  | rescale a₁ a₂ a₃ a₄ a₆ T c h' ih =>
    obtain ⟨V₀, δ, e, h⟩ := ih h'
    exact ⟨V₀, δ * _, by rwa [mul_smul, rescale_smul hπ.ne_zero], h⟩
  | good V hΔ =>
    refine ⟨V, 1, one_smul .., h, h₀, fun ⟨γ, _, _, k₃, k₄, k₆⟩ => hΔ (dv ?_), ?_⟩
    · simpa [variableChange_Δ, IsUnit.dvd_mul_left, Kodaira.depth] using dvd_Δ k₃ k₄ k₆
    · simpa using mt dv hΔ
  | mult V n h₃ h₄ h₆ hb hn hn' =>
    refine ⟨V, 1, one_smul .., h, h₀, fun k => hb (dv ?_), by simp [map_pow_dvd f hπ hπ', *]⟩
    simpa using k.dvd_b₂ hπ' (map_dvd f h₃) (map_dvd f h₄) (map_dvd f h₆)
  | two V h₃ h₄ h₆ hb h₆' =>
    obtain ⟨γ, a₁, a₂, a₃, a₄, e, -⟩ := exists_shape hπ h₃ h₄ hb
    obtain ⟨a₆, h₆⟩ := h₆
    refine ⟨V, 1, one_smul .., h, sh γ ?_⟩
    rw [e, h₆]
    refine ⟨⟨1, by simp [Kodaira.depth]⟩, fun k => h₆' ?_, by simp⟩
    rw [h₆, sq]
    exact mul_dvd_mul_left π (dv (Reach.low_stop hπ' (l := 0) k (by simp only [WeierstrassCurve.map, map_mul]; rfl)).1)
  | three V h₃ h₄ h₆ hb h₈ =>
    obtain ⟨γ, a₁, a₂, a₃, a₄, e, -, e₈⟩ := exists_shape hπ h₃ h₄ hb
    obtain ⟨a₆, h₆⟩ := h₆
    refine ⟨V, 1, one_smul .., h, sh γ ?_⟩
    rw [e, h₆] at e₈ ⊢
    refine ⟨⟨1, by simp [Kodaira.depth]⟩, fun k => h₈ ?_, by simp⟩
    exact e₈ ▸ (dvd_b₈_iff hπ).2 (dv ((Reach.low_stop hπ' (l := 1) k
      (by simp only [WeierstrassCurve.map, map_mul, sq, mul_assoc]; rfl)).2 rfl))
  | four V _ a₆ h₃ h₄ h₆ hb h₈ hb₆ =>
    obtain ⟨γ, a₁, a₂, a₃, a₄, e, e₆, e₈⟩ := exists_shape hπ ⟨_, h₃⟩ h₄ hb
    refine ⟨V, 1, one_smul .., h, sh γ ?_⟩
    rw [e, h₆] at e₆ e₈ ⊢
    obtain ⟨a₄, rfl⟩ := (dvd_b₈_iff hπ).1 (e₈ ▸ h₈)
    refine ⟨⟨1, by simp [Kodaira.depth, sq, ← mul_assoc]⟩, fun k => hb₆ ?_, by simp⟩
    obtain ⟨z, ⟨p, hp⟩, q, hq⟩ := Reach.y_stop hπ' (d := 0) (a₃ := f a₃) (a₄ := f a₄) (a₆ := f a₆) k
      (by simp) (by simp only [WeierstrassCurve.map, map_mul, map_pow]; congr 1 <;> ring)
    obtain ⟨w, hw⟩ := dv (a := a₃ ^ 2 + 4 * a₆) ⟨f π * q ^ 2 - 4 * p, by simp [map_ofNat]; grind⟩
    exact ⟨w, by rw [← e₆, b₆]; linear_combination π ^ 2 * hw⟩
  | star0 a₁ a₂ a₃ a₄ a₆ hs =>
    have no (k : Star (f π) (.map ⟨π * a₁, π * a₂, π ^ 2 * a₃, π ^ 2 * a₄, π ^ 3 * a₆⟩ f) 1) :
        False := by
      obtain ⟨z, hz, hz'⟩ := Reach.x_stop hπ' (d := 0) (m := 1) (by apply Reach.mono k <;> omega)
        (by simp)
        (by simp only [WeierstrassCurve.map, map_mul, map_pow]; rfl)
      exact not_separable f hπ hπ' (by simpa using hz) (by simpa using hz') hs
    exact ⟨_, 1, one_smul .., h, mk', fun k => no (by apply Reach.mono k <;> decide),
      by simpa using ⟨mk', no⟩⟩
  | starOdd k a₁ a₂ a₃ a₄ a₆ h₂ hs =>
    refine ⟨_, 1, one_smul .., h, by apply mk'.mono <;> simp [Kodaira.depth], fun k' => h₂ (dv
      (k'.star_stop hπ' (a₃ := f (π ^ k * a₃)) (a₄ := f (π ^ k * a₄)) (a₆ := f (π ^ (2 * k) * a₆))
        (by simp only [WeierstrassCurve.map, map_mul, map_pow]; congr 1 <;> ring))), fun n => ⟨nofun, ?_⟩⟩
    rintro ⟨⟩
    refine ⟨by apply mk'.mono <;> omega, fun k' => ?_⟩
    obtain ⟨z, hz, hz'⟩ := Reach.y_stop hπ' (d := k + 1) (by apply Reach.mono k' <;> omega)
      (.inr (mt dv h₂)) (by simp only [WeierstrassCurve.map, map_mul, map_pow]; rfl)
    exact not_separable f hπ hπ' (by simpa [sub_eq_add_neg] using hz) (by simpa using hz') hs
  | starEven k a₁ a₂ a₃ a₄ a₆ h₂ hs =>
    refine ⟨_, 1, one_smul .., h, by apply mk'.mono <;> simp [Kodaira.depth], fun k' => h₂ (dv
      (k'.star_stop hπ' (a₃ := f (π ^ (k + 1) * a₃)) (a₄ := f (π ^ k * a₄))
        (a₆ := f (π ^ (2 * k + 1) * a₆))
        (by simp only [WeierstrassCurve.map, map_mul, map_pow]; congr 1 <;> ring))), fun n => ⟨nofun, ?_⟩⟩
    rintro ⟨⟩
    refine ⟨by apply mk'.mono <;> omega, fun k' => ?_⟩
    obtain ⟨z, hz, p, hp⟩ := Reach.x_stop hπ' (d := k + 1) (m := 1) (by apply Reach.mono k' <;> omega)
      (.inr (mt dv h₂)) (by simp only [WeierstrassCurve.map, map_mul, map_pow]; rfl)
    obtain ⟨q, hq⟩ := hz rfl
    exact not_separable f hπ hπ' (z := z) ⟨q - f π ^ k * z ^ 3, by simp; linear_combination hq⟩
      ⟨p - 3 * f π ^ k * z ^ 2, by simp; linear_combination hp⟩ hs
  | fourStar a₁ a₂ a₃ a₄ a₆ hs =>
    refine ⟨_, 1, one_smul .., h, mk, fun k => ?_, by simp⟩
    obtain ⟨z, hz, hz'⟩ := Reach.y_stop hπ' (d := 1) (a₂ := f π * f a₂)
      (by apply Reach.mono k <;> decide) (by simp)
      (by simp only [WeierstrassCurve.map, map_mul, map_pow]; congr 1; ring)
    exact not_separable f hπ hπ' (by simpa [sub_eq_add_neg] using hz) (by simpa using hz') hs
  | threeStar a₁ a₂ a₃ a₄ a₆ h₄ =>
    refine ⟨_, 1, one_smul .., h, mk, fun k => ?_, by simp⟩
    obtain ⟨z, -, p, hp⟩ := Reach.x_stop hπ' (d := 1) (m := 0) (a₂ := f π * f a₂)
      (by apply Reach.mono k <;> decide) (by simp)
      (by simp only [WeierstrassCurve.map, map_mul, map_pow]; congr 1; ring)
    exact h₄ (dv ⟨p - 3 * z ^ 2 - 2 * f a₂ * z, by linear_combination hp⟩)
  | twoStar a₁ a₂ a₃ a₄ a₆ h₆ =>
    refine ⟨_, 1, one_smul .., h, mk, fun k => ?_, by simp⟩
    obtain ⟨z, hz, -⟩ := Reach.x_stop hπ' (d := 1) (m := 1) (a₂ := f π * f a₂) (a₄ := f π * f a₄)
      (by apply Reach.mono k <;> decide) (by simp)
      (by simp only [WeierstrassCurve.map, map_mul, map_pow]; congr 1 <;> ring)
    obtain ⟨p, hp⟩ := hz rfl
    exact h₆ (dv ⟨p - z ^ 3 - f a₂ * z ^ 2 - f a₄ * z, by linear_combination hp⟩)

theorem not_depth_map [PerfectField (ResidueField R)] (hΔ : V.Δ ≠ 0) (h : ¬Depth π V 12) :
    ¬Depth (f π) (V.map f) 12 := by
  obtain ⟨T, c, hT⟩ := tate_exists hπ hΔ
  obtain ⟨V₀, γ, e, -, hT⟩ := hT.isType_map (FractionRing R) f hπ hπ'
  obtain ⟨δ, rfl⟩ := exists_smul_of_not_depth hπ h (fun ⟨δ, h⟩ => hT.not_depth
    ⟨δ.map f, by simpa only [map_variableChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_pow_dvd f hπ hπ'] using h⟩) e
  rw [← map_variableChange, isType_smul] at hT
  exact hT.not_depth
end

variable (K) in
theorem Tate.isType [PerfectField (ResidueField R)] (hπ : Irreducible π) {T c} (h : Tate π V T c) :
    ∃ (V₀ : WeierstrassCurve R) (γ : VariableChange K),
      γ • V.baseChange K = V₀.baseChange K ∧ Tate π V₀ T c ∧ IsType π V₀ T :=
  h.isType_map K (.id R) hπ hπ

end Map
