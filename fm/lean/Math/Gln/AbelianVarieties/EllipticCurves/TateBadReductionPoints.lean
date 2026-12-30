import Gln.AbelianVarieties.EllipticCurves.TateAlgorithmTermination

namespace Map
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}

variable (R K) in
noncomputable abbrev val := (IsDiscreteValuationRing.maximalIdeal R).valuation K

instance : (V.baseChange K).IsIntegral (val R K).integer := by
  apply isIntegral_of_exists_lift <;>
    exact ⟨⟨algebraMap R K _, IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _⟩, rfl⟩

variable (K V) in
noncomputable abbrev good := E₀ (V.baseChange K) (val R K)

lemma nonsingular_smul (W : WeierstrassCurve K) (γ : VariableChange K) {x y : K}
    (h : (γ • W).toAffine.Nonsingular x y) :
    W.toAffine.Nonsingular (γ.u ^ 2 * x + γ.r) (γ.u ^ 3 * y + γ.u ^ 2 * γ.s * x + γ.t) := by
  have hu := γ.u.ne_zero
  simp only [Affine.nonsingular_iff', Affine.equation_iff, ← not_and_or, variableChange_def,
    Units.val_inv_eq_inv_val, ne_eq] at h ⊢
  refine ⟨?_, fun ⟨h₁, h₂⟩ => h.2 ⟨?_, ?_⟩⟩
  · have := h.1
    field_simp at this
    linear_combination this
  · field_simp
    linear_combination h₁ + γ.s * h₂
  · field_simp
    linear_combination h₂

lemma add_eq_zero_of_chord {W : WeierstrassCurve K} {P Q S : W.toAffine.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (hS : S ≠ 0) (h0 : P + Q ≠ 0) {l n : K} (h₁ : yc P = l * xc P + n)
    (h₂ : yc Q = l * xc Q + n) (h₃ : yc S = l * xc S + n)
    (h₄ : xc P + xc Q + xc S = l ^ 2 + W.a₁ * l - W.a₂)
    (h₅ : xc P * xc Q + xc Q * xc S + xc S * xc P = W.a₄ - 2 * l * n - W.a₁ * n - W.a₃ * l) :
    S = -(P + Q) := by
  obtain ⟨l', n', e₁, e₂, e₃, e₄, e₅⟩ := chord hP hQ (neg_ne_zero.2 h0) (add_neg_cancel _)
  obtain rfl : l = l' := by
    by_contra hl
    have hx : xc P = xc Q := mul_left_cancel₀ (sub_ne_zero.2 hl) (by
      linear_combination e₁ - e₂ - h₁ + h₂)
    refine h0 (eq_neg_iff_add_eq_zero.1 (pt_ext hP (neg_ne_zero.2 hQ) (by simpa) ?_))
    apply mul_left_cancel₀ (sub_ne_zero.2 hl)
    obtain rfl : n = yc Q - l * xc Q := by linear_combination -h₂
    obtain rfl : n' = yc Q - l' * xc Q := by linear_combination -e₂
    rw [yCoord_neg hQ, h₁]
    rw [hx] at *
    linear_combination h₅ - e₅ - 2 * xc Q * (h₄ - e₄)
  have hx : xc S = xc (-(P + Q)) := by linear_combination h₄ - e₄
  exact pt_ext hS (neg_ne_zero.2 h0) hx (by linear_combination h₃ - e₃ - h₁ + e₁ + l * hx)

theorem exists_pointEquiv (W : WeierstrassCurve K) (γ : VariableChange K) :
    ∃ e : (γ • W).toAffine.Point ≃+ W.toAffine.Point, ∀ P ≠ 0,
      xc (e P) = γ.u ^ 2 * xc P + γ.r ∧
        yc (e P) = γ.u ^ 3 * yc P + γ.u ^ 2 * γ.s * xc P + γ.t := by
  have hu := γ.u.ne_zero
  obtain ⟨k₁, k₂, k₃, k₄, -⟩ := smul_a γ W
  obtain ⟨f, f0, hf⟩ : ∃ f : (γ • W).toAffine.Point → W.toAffine.Point, f 0 = 0 ∧ ∀ P ≠ 0, f P ≠ 0 ∧
      xc (f P) = γ.u ^ 2 * xc P + γ.r ∧ yc (f P) = γ.u ^ 3 * yc P + γ.u ^ 2 * γ.s * xc P + γ.t :=
    ⟨fun | .zero => 0 | .some _ _ h => .some _ _ (nonsingular_smul W γ h), rfl,
      fun | .zero, h => (h rfl).elim | .some .., _ => ⟨nofun, rfl, rfl⟩⟩
  have neg (P) (h : P ≠ 0) : f (-P) = -f P := by
    obtain ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩ := And.intro (hf P h) (hf _ (neg_ne_zero.2 h))
    refine pt_ext h₄ (neg_ne_zero.2 h₁) (by simp [h₂, h₅]) ?_
    rw [h₆, yCoord_neg h, yCoord_neg h₁, h₂, h₃, xCoord_neg₆]
    grind
  have inj (P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (e : f P = f Q) : P = Q := by
    obtain ⟨⟨-, h₂, h₃⟩, -, h₅, h₆⟩ := And.intro (e ▸ hf P hP) (hf Q hQ)
    have hx : xc P = xc Q := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination h₅ - h₂)
    exact pt_ext hP hQ hx (mul_left_cancel₀ (pow_ne_zero 3 hu)
      (by linear_combination h₆ - h₃ - γ.u ^ 2 * γ.s * hx))
  have add (P Q) : f (P + Q) = f P + f Q := by
    obtain rfl | hP := eq_or_ne P 0
    · simp [f0]
    obtain rfl | hQ := eq_or_ne Q 0
    · simp [f0]
    obtain rfl | h := eq_or_ne P (-Q)
    · simp [f0, neg Q hQ]
    have h0 : P + Q ≠ 0 := mt eq_neg_iff_add_eq_zero.2 h
    obtain ⟨l, n, e₁, e₂, e₃, e₄, e₅⟩ := chord hP hQ (neg_ne_zero.2 h0) (add_neg_cancel _)
    obtain ⟨⟨p₀, p₁, p₂⟩, ⟨q₀, q₁, q₂⟩, s₀, s₁, s₂⟩ :=
      And.intro (hf P hP) (And.intro (hf Q hQ) (hf _ (neg_ne_zero.2 h0)))
    rw [← neg_inj, ← neg _ h0]
    refine add_eq_zero_of_chord p₀ q₀ s₀ (l := γ.u * l + γ.s)
      (n := γ.u ^ 3 * n + γ.t - (γ.u * l + γ.s) * γ.r) (fun e => h (inj _ _ hP (neg_ne_zero.2 hQ)
        (neg Q hQ ▸ eq_neg_of_add_eq_zero_left e))) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [p₁, p₂, q₁, q₂, s₁, s₂, e₁, e₂, e₃]
    all_goals
      clear * - e₄ e₅ k₁ k₂ k₃ k₄
      grind
  refine ⟨.ofBijective (AddMonoidHom.mk' f add) ⟨(injective_iff_map_eq_zero _).2 fun P h =>
    of_not_not fun h0 => (hf P h0).1 h, ?_⟩, fun P h => (hf P h).2⟩
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, f0⟩
  obtain ⟨h₀, h₁, h₂⟩ := hf (.some _ _ (nonsingular_smul (γ • W) γ⁻¹ (by rwa [inv_smul_smul]))) nofun
  refine ⟨_, pt_ext h₀ nofun (h₁.trans ?_) (h₂.trans ?_)⟩ <;>
    simp only [xc, yc, VariableChange.inv_def, Units.val_inv_eq_inv_val] <;> field_simp <;> ring

lemma Scales.veluGradient_variableChange {u r s t : K} {W W' : WeierstrassCurve K} (h : Scales u r s t W W')
    {P : W'.toAffine.Point} {Q : W.toAffine.Point}
    (e : xc Q = u ^ 2 * xc P + r ∧ yc Q = u ^ 3 * yc P + u ^ 2 * s * xc P + t) :
    veluGy Q = u ^ 3 * veluGy P ∧ veluGx Q + s * veluGy Q = u ^ 4 * veluGx P := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := h
  simp only [veluGx, veluGy, e]
  exact ⟨by linear_combination u ^ 2 * xc P * h₁ + h₃,
    by linear_combination u ^ 3 * yc P * h₁ - 2 * u ^ 2 * xc P * h₂ - h₄⟩

lemma exists_point [(V.baseChange K).IsElliptic] {x y : R}
    (h : y ^ 2 + V.a₁ * x * y + V.a₃ * y = x ^ 3 + V.a₂ * x ^ 2 + V.a₄ * x + V.a₆) :
    ∃ P : (V.baseChange K).toAffine.Point, P ≠ 0 ∧ xc P = algebraMap R K x ∧
      yc P = algebraMap R K y :=
  ⟨.some _ _ (Affine.equation_iff_nonsingular.1
    (((V.toAffine.equation_iff x y).2 h).map (algebraMap R K))), nofun, rfl, rfl⟩

lemma equation_of {P : (V.baseChange K).toAffine.Point} (hP : P ≠ 0) {x y : R}
    (hx : xc P = algebraMap R K x) (hy : yc P = algebraMap R K y) :
    y ^ 2 + V.a₁ * x * y + V.a₃ * y = x ^ 3 + V.a₂ * x ^ 2 + V.a₄ * x + V.a₆ := by
  apply IsFractionRing.injective R K
  simpa [hx, hy] using equation hP

lemma val_lt_one (hπ : Irreducible π) {r : R} : val R K (algebraMap R K r) < 1 ↔ π ∣ r := by
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem, ← Ideal.mem_span_singleton,
    ← hπ.maximalIdeal_eq]
  rfl

lemma mem_val {x : K} : x ∈ (val R K).integer ↔ ∃ r, x = algebraMap R K r :=
  ⟨fun h => (IsDiscreteValuationRing.exists_lift_of_le_one h).imp fun _ => Eq.symm,
    fun ⟨_, h⟩ => h ▸ IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _⟩

lemma not_mem_good' (hπ : Irreducible π) {P : (V.baseChange K).toAffine.Point} : P ∉ good K V ↔
    P ≠ 0 ∧ ∃ x y : R, xc P = algebraMap R K x ∧ yc P = algebraMap R K y ∧
      π ∣ 3 * x ^ 2 + 2 * V.a₂ * x + V.a₄ - V.a₁ * y ∧ π ∣ -2 * y - V.a₁ * x - V.a₃ := by
  simp only [← val_lt_one (K := K) hπ]
  refine Classical.not_imp.trans ⟨fun ⟨h, hs⟩ => ?_, fun ⟨h0, x, y, hx, hy, hs⟩ =>
    ⟨(not_mem_E₁ _).2 ⟨h0, mem_val.2 ⟨x, hx⟩⟩, not_not.2 ?_⟩⟩
  · obtain ⟨h0, h⟩ := (not_mem_E₁ _).1 h
    obtain ⟨x, hx⟩ := mem_val.1 h
    obtain ⟨y, hy⟩ := mem_val.1 (yCoord_mem_integer _ h)
    exact ⟨h0, x, y, hx, hy, by simpa [veluGx, veluGy, hx, hy, map_ofNat] using hs⟩
  · simpa [veluGx, veluGy, hx, hy, map_ofNat] using hs

lemma index_smul (γ : VariableChange R) : (good K (γ • V)).index = (good K V).index := by
  suffices h : ∀ (γ : VariableChange R) V, (good K (γ • V)).index ∣ (good K V).index from
    Nat.dvd_antisymm (h γ V) (by have := h γ⁻¹ (γ • V); rwa [inv_smul_smul] at this)
  intro γ V
  have := And.intro (exists_pointEquiv (V.map (algebraMap R K)) (γ.map (algebraMap R K)))
    (smul_a (γ.map (algebraMap R K)) (V.map (algebraMap R K)))
  rw [map_variableChange] at this
  obtain ⟨⟨e, he⟩, hs⟩ := this
  rw [← (good K V).index_comap_of_surjective (f := e.toAddMonoidHom) e.surjective]
  refine AddSubgroup.index_dvd_of_le fun P hP h ⟨gx, gy⟩ => ?_
  obtain ⟨h0, hx⟩ := (not_mem_E₁ _).1 h
  obtain ⟨e₁, e₂⟩ := hs.veluGradient_variableChange (he P h0)
  have m (r : R) : algebraMap R K r ∈ (val R K).integer := mem_val.2 ⟨r, rfl⟩
  replace gy := small_mul _ gy (pow_mem (m γ.u) 3)
  replace gx := small_mul _ gx (pow_mem (m γ.u) 4)
  erw [mul_comm, ← e₁] at gy
  erw [mul_comm, ← e₂] at gx
  refine hP ((not_mem_E₁ _).2 ⟨e.map_ne_zero_iff.2 h0,
    (he P h0).1 ▸ add_mem (mul_mem (pow_mem (m γ.u) 2) hx) (m γ.r)⟩) ⟨?_, gy⟩
  simpa [mul_comm] using! (val R K).map_sub_lt gx (small_mul _ gy (m γ.s))

lemma tamagawa_eq (W : WeierstrassCurve K) :
    tamagawa R W = (good K ((W.minimal R).integralModel R)).index := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [tamagawa, reduction]
  have e := baseChange_integralModel_eq R (W.minimal R)
  generalize (W.minimal R).integralModel R = V at *
  rw [← e, ← (good K V).closure_eq]
  congr! 2 with P
  ext P
  rw [SetLike.mem_coe, ← not_iff_not, not_mem_good' hπ]
  simp only [Set.mem_ofPred_eq, not_forall, Affine.nonsingular_iff', dvd_iff_residue hπ, ← not_and_or, ne_eq]
  refine ⟨fun ⟨x, y, h0, hx, hy, h⟩ => ⟨h0, x, y, hx, hy, ?_⟩,
    fun ⟨h0, x, y, hx, hy, h⟩ => ⟨x, y, h0, hx, hy, fun h' => h'.2 ?_⟩⟩
  · replace h := of_not_not fun h' => h
      ⟨((V.toAffine.equation_iff x y).2 (equation_of h0 hx hy)).map (residue R), h'⟩
    simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_sub, map_add, map_mul, map_neg, map_pow,
      map_ofNat] at h ⊢
    grind
  · simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_sub, map_add, map_mul, map_neg, map_pow,
      map_ofNat] at h ⊢
    grind

variable (hπ : Irreducible π) (h₃ : π ∣ V.a₃) (h₄ : π ∣ V.a₄) (h₆ : π ∣ V.a₆)
include hπ h₃ h₄ h₆

lemma not_mem_good {P : (V.baseChange K).toAffine.Point} : P ∉ good K V ↔
    P ≠ 0 ∧ ∃ x y : R, xc P = algebraMap R K (π * x) ∧ yc P = algebraMap R K (π * y) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := And.intro h₃ (And.intro h₄ h₆)
  refine (not_mem_good' hπ).trans (and_congr_right fun h0 => ⟨?_, fun ⟨x, y, hx, hy⟩ =>
    ⟨_, _, hx, hy, ⟨3 * π * x ^ 2 + 2 * V.a₂ * x + b - V.a₁ * y, by rw [hb]; ring⟩,
      ⟨-2 * y - V.a₁ * x - a, by rw [ha]; ring⟩⟩⟩)
  rintro ⟨x, y, hx, hy, ⟨g, hg⟩, ⟨g', hg'⟩⟩
  have e := equation_of h0 hx hy
  rw [ha, hb, hc] at *
  obtain ⟨x, rfl⟩ := hπ.prime.dvd_of_dvd_pow (a := x) (n := 3)
    ⟨x * g + y * g' - a * y + b * x + 2 * c, by linear_combination 2 * e + x * hg + y * hg'⟩
  obtain ⟨y, rfl⟩ := hπ.prime.dvd_of_dvd_pow (a := y) (n := 2)
    ⟨π ^ 2 * x ^ 3 + V.a₂ * π * x ^ 2 + π * b * x + c - V.a₁ * x * y - a * y, by
      linear_combination e⟩
  exact ⟨x, y, hx, hy⟩

lemma not_mem_good_iff {P : (V.baseChange K).toAffine.Point} :
    P ∉ good K V ↔ P ≠ 0 ∧ val R K (xc P) < 1 := by
  refine (not_mem_good hπ h₃ h₄ h₆).trans (and_congr_right fun h0 =>
    ⟨fun ⟨x, _, hx, _⟩ => hx ▸ (val_lt_one hπ).2 ⟨x, rfl⟩, fun h => ?_⟩)
  obtain ⟨x, hx⟩ := mem_val.1 h.le
  obtain ⟨y, hy⟩ := mem_val.1 (yCoord_mem_integer _ h.le)
  obtain ⟨x, rfl⟩ := (val_lt_one hπ).1 (hx ▸ h)
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := And.intro h₃ h₆
  obtain ⟨y, rfl⟩ := hπ.prime.dvd_of_dvd_pow (a := y) (n := 2)
    ⟨π ^ 2 * x ^ 3 + V.a₂ * π * x ^ 2 + V.a₄ * x + c - V.a₁ * x * y - a * y, by
      linear_combination equation_of h0 hx hy - y * ha + hc⟩
  exact ⟨x, y, hx, hy⟩

variable {P Q : (V.baseChange K).toAffine.Point} (hP : P ∉ good K V) (hQ : Q ∉ good K V)
  {x₁ y₁ x₂ y₂ : R} (hx₁ : xc P = algebraMap R K x₁) (hy₁ : yc P = algebraMap R K y₁)
  (hx₂ : xc Q = algebraMap R K x₂) (hy₂ : yc Q = algebraMap R K y₂)
include hP hQ hx₁ hy₁ hx₂ hy₂

lemma exists_slope (h : P + Q ≠ 0) : ∃ l : K,
    (P + Q ∉ good K V ↔ val R K (l ^ 2 + algebraMap R K V.a₁ * l - algebraMap R K V.a₂) < 1) ∧
    l * algebraMap R K (x₁ - x₂) = algebraMap R K (y₁ - y₂) ∧
    l * algebraMap R K (y₁ + y₂ + V.a₁ * x₂ + V.a₃) =
      algebraMap R K (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + V.a₂ * (x₁ + x₂) + V.a₄ - V.a₁ * y₁) := by
  rw [not_mem_good_iff hπ h₃ h₄ h₆] at hP hQ ⊢
  obtain ⟨l, n, e₁, e₂, -, e₃, e₄⟩ := chord hP.1 hQ.1 (neg_ne_zero.2 h) (add_neg_cancel _)
  simp only [xCoord_neg₆, baseChange_a] at e₃ e₄
  have s := (val R K).map_add_lt hP.2 hQ.2
  refine ⟨l, ⟨fun h => e₃ ▸ (val R K).map_add_lt s h.2, fun h' => ⟨h, ?_⟩⟩, ?_, ?_⟩
  · simpa [← e₃] using (val R K).map_sub_lt h' s
  · simp only [map_sub, ← hx₁, ← hx₂, ← hy₁, ← hy₂]
    linear_combination e₂ - e₁
  · simp only [map_sub, map_add, map_mul, map_pow, ← hx₁, ← hx₂, ← hy₁, ← hy₂, e₁, e₂]
    linear_combination e₄ - (xc P + xc Q) * e₃

theorem slope_of_add_not_mem (h : P + Q ∉ good K V) : ∃ l : R, π ∣ l ^ 2 + V.a₁ * l - V.a₂ ∧
    l * (x₁ - x₂) = y₁ - y₂ ∧ l * (y₁ + y₂ + V.a₁ * x₂ + V.a₃) =
      x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + V.a₂ * (x₁ + x₂) + V.a₄ - V.a₁ * y₁ := by
  obtain ⟨l, e, e₁, e₂⟩ := exists_slope hπ h₃ h₄ h₆ hP hQ hx₁ hy₁ hx₂ hy₂ fun e => h (e ▸ zero_mem _)
  obtain ⟨l, rfl⟩ := mem_val.1 (mem_of_sq (val R K) (z := l) (neg_mem (mem_val.2 ⟨V.a₁, rfl⟩))
    (add_mem (show _ ∈ (val R K).integer from (e.1 h).le) (mem_val.2 ⟨V.a₂, rfl⟩)) (by ring))
  exact ⟨l, (val_lt_one (K := K) hπ).1 (by simpa using e.1 h),
    IsFractionRing.injective R K (map_mul (algebraMap R K) _ _ ▸ e₁),
    IsFractionRing.injective R K (map_mul (algebraMap R K) _ _ ▸ e₂)⟩

theorem add_not_mem_of_slope {l : R} (hl : π ∣ l ^ 2 + V.a₁ * l - V.a₂)
    (h : x₁ ≠ x₂ ∧ l * (x₁ - x₂) = y₁ - y₂ ∨ y₁ + y₂ + V.a₁ * x₂ + V.a₃ ≠ 0 ∧
      l * (y₁ + y₂ + V.a₁ * x₂ + V.a₃) =
        x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + V.a₂ * (x₁ + x₂) + V.a₄ - V.a₁ * y₁) : P + Q ∉ good K V := by
  have inj := IsFractionRing.injective R K
  have h0 : P + Q ≠ 0 := fun e => by
    obtain rfl := eq_neg_of_add_eq_zero_left e
    rw [yCoord_neg (P := Q) fun e => hQ (e ▸ zero_mem _), hx₂, hy₂] at hy₁
    refine h.elim (fun h => h.1 (inj (hx₁.symm.trans ((xCoord_neg₆ Q).trans hx₂)))) fun h => h.1 (inj ?_)
    simp only [baseChange_a] at hy₁
    simp only [map_add, map_mul, map_zero]
    linear_combination -hy₁
  obtain ⟨l', e, e₁, e₂⟩ := exists_slope hπ h₃ h₄ h₆ hP hQ hx₁ hy₁ hx₂ hy₂ h0
  obtain rfl : l' = algebraMap R K l := h.elim
    (fun h => mul_right_cancel₀ ((map_ne_zero_iff _ inj).2 (sub_ne_zero.2 h.1))
      (by rw [e₁, ← h.2, map_mul]))
    fun h => mul_right_cancel₀ ((map_ne_zero_iff _ inj).2 h.1) (by rw [e₂, ← h.2, map_mul])
  exact e.2 (by simpa using (val_lt_one (K := K) hπ).2 hl)

end Map
