import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

namespace BoundedPoleFunctions

variable {F X : Type} [Field F] [Algebra ℂ F] (V : Places F X)

private lemma le_iff_apply {D E : X →₀ ℤ} : D ≤ E ↔ ∀ P, D P ≤ E P := Iff.rfl

private lemma degree_nonneg_of_nonneg {D : X →₀ ℤ} (h : 0 ≤ D) : 0 ≤ D.degree := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_nonneg fun i _ => by simpa using h i

private lemma eq_zero_of_nonneg_of_degree_nonpos {D : X →₀ ℤ} (h : 0 ≤ D) (h' : D.degree ≤ 0) :
    D = 0 := by
  have hs : ∑ i ∈ D.support, D i = 0 :=
    le_antisymm (by rwa [← Finsupp.degree_apply]) (Finset.sum_nonneg fun i _ => by simpa using h i)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by simpa using h i)] at hs
  ext i
  by_cases hi : i ∈ D.support
  · exact hs i hi
  · simpa using hi

private lemma divisor_zero₂ : V.dv 0 = 0 := by simpa using V.const 0

private lemma divisor_one₂ : V.dv 1 = 0 := by simpa using V.const 1

private lemma divisor_inv₃ (f : F) : V.dv f⁻¹ = -V.dv f := by
  by_cases hf : f = 0
  · simp [hf, divisor_zero₂]
  · have h := V.mul f f⁻¹ hf (inv_ne_zero hf)
    rw [mul_inv_cancel₀ hf, divisor_one₂] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm

private lemma divisor_smul₂ (f : F) {r : ℂ} (hr : r ≠ 0) : V.dv (r • f) = V.dv f := by
  by_cases hf : f = 0
  · simp [hf]
  · rw [Algebra.smul_def, V.mul _ _ ((map_ne_zero (algebraMap ℂ F)).mpr hr) hf, V.const, zero_add]

private lemma divisor_neg (f : F) : V.dv (-f) = V.dv f := by
  rw [← neg_one_smul ℂ f]
  exact divisor_smul₂ V f (by norm_num)

private lemma divisor_pow₄ (f : F) (hf : f ≠ 0) (n : ℕ) : V.dv (f ^ n) = n • V.dv f := by
  induction n with
  | zero => simp [divisor_one₂]
  | succ k ih => rw [pow_succ, V.mul _ _ (pow_ne_zero k hf) hf, ih, succ_nsmul]

private lemma divisor_zpow₂ (f : F) (n : ℤ) : V.dv (f ^ n) = n • V.dv f := by
  by_cases hf : f = 0
  · subst hf
    rcases eq_or_ne n 0 with rfl | hn
    · simp [divisor_one₂]
    · simp [zero_zpow n hn, divisor_zero₂]
  · obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [zpow_natCast, divisor_pow₄ V f hf, natCast_zsmul]
    · rw [zpow_neg, zpow_natCast, divisor_inv₃, divisor_pow₄ V f hf, neg_smul, natCast_zsmul]

private lemma divisor_add_of_lt {f g : F} {P : X} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : V.dv f P < V.dv g P) : f + g ≠ 0 ∧ V.dv (f + g) P = V.dv f P := by
  have hfg : f + g ≠ 0 := by
    intro h0
    rw [eq_neg_of_add_eq_zero_right h0, divisor_neg] at h
    exact lt_irrefl _ h
  refine ⟨hfg, le_antisymm ?_ (le_trans (le_min le_rfl h.le) (V.add f g P hf hg hfg))⟩
  have h1 := V.add (f + g) (-g) P hfg (neg_ne_zero.mpr hg) (by simpa using hf)
  rw [divisor_neg, add_neg_cancel_right] at h1
  omega

private lemma mem_L {D : X →₀ ℤ} {f : F} : f ∈ V.L D ↔ f = 0 ∨ 0 ≤ V.dv f + D := Iff.rfl

private lemma L_mono {D E : X →₀ ℤ} (h : D ≤ E) : V.L D ≤ V.L E := by
  intro f hf
  rcases (mem_L V).mp hf with h0 | h0
  · exact (mem_L V).mpr (Or.inl h0)
  · refine (mem_L V).mpr (Or.inr fun P => ?_)
    have a := h0 P
    have b := h P
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at a ⊢
    omega

private lemma L_inf (D E : X →₀ ℤ) : V.L (D ⊓ E) = V.L D ⊓ V.L E := by
  ext f
  rw [Submodule.mem_inf, mem_L, mem_L, mem_L]
  by_cases hf : f = 0
  · simp [hf]
  · simp only [hf, false_or, le_iff_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero,
      Pi.zero_apply, Finsupp.inf_apply]
    constructor
    · intro h
      exact ⟨fun P => by have := h P; omega, fun P => by have := h P; omega⟩
    · rintro ⟨h1, h2⟩ P
      have := h1 P
      have := h2 P
      omega

private lemma mul_mem_L {D E : X →₀ ℤ} {f g : F} (hf : f ∈ V.L D) (hg : g ∈ V.L E) :
    f * g ∈ V.L (D + E) := by
  rcases (mem_L V).mp hf with h1 | h1
  · simp [h1]
  rcases (mem_L V).mp hg with h2 | h2
  · simp [h2]
  by_cases hf0 : f = 0
  · simp [hf0]
  by_cases hg0 : g = 0
  · simp [hg0]
  refine (mem_L V).mpr (Or.inr ?_)
  rw [V.mul f g hf0 hg0]
  have := add_nonneg h1 h2
  rwa [show V.dv f + V.dv g + (D + E) = V.dv f + D + (V.dv g + E) by abel]

private lemma L_eq_bot {D : X →₀ ℤ} (h : D.degree < 0) : V.L D = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hf0
  have h1 := degree_nonneg_of_nonneg (((mem_L V).mp hf).resolve_left hf0)
  rw [map_add, V.deg, zero_add] at h1
  omega


private lemma mem_L_of_mem_add_single {D : X →₀ ℤ} {P : X} {g : F}
    (hg : g ∈ V.L (D + Finsupp.single P 1)) (hP : g ≠ 0 → 0 ≤ V.dv g P + D P) : g ∈ V.L D := by
  by_cases g0 : g = 0
  · exact (mem_L V).mpr (Or.inl g0)
  refine (mem_L V).mpr (Or.inr fun Q => ?_)
  have h := ((mem_L V).mp hg).resolve_left g0 Q
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h ⊢
  by_cases hQ : Q = P
  · subst hQ
    exact hP g0
  · rw [Finsupp.single_eq_of_ne hQ] at h
    omega

private lemma exact_order {D : X →₀ ℤ} {P : X} {f : F} (hf : f ∈ V.L (D + Finsupp.single P 1))
    (hn : f ∉ V.L D) : f ≠ 0 ∧ V.dv f P + D P + 1 = 0 := by
  have f0 : f ≠ 0 := fun h => hn ((mem_L V).mpr (Or.inl h))
  refine ⟨f0, ?_⟩
  have h := ((mem_L V).mp hf).resolve_left f0 P
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply,
    Finsupp.single_eq_same] at h
  by_contra hne
  exact hn (mem_L_of_mem_add_single V hf fun _ => by omega)

private lemma exists_sub_smul_mem {D : X →₀ ℤ} {P : X} {f f₀ : F}
    (hf : f ∈ V.L (D + Finsupp.single P 1)) (hf₀ : f₀ ∈ V.L (D + Finsupp.single P 1))
    (hn : f₀ ∉ V.L D) : ∃ r : ℂ, f - r • f₀ ∈ V.L D := by
  by_cases hfD : f ∈ V.L D
  · exact ⟨0, by simpa using hfD⟩
  obtain ⟨f0, hfP⟩ := exact_order V hf hfD
  obtain ⟨g0, hgP⟩ := exact_order V hf₀ hn
  have hq : V.dv (f / f₀) P = 0 := by
    rw [div_eq_mul_inv, V.mul _ _ f0 (inv_ne_zero g0), divisor_inv₃]
    simp only [Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply]
    omega
  obtain ⟨r, hr⟩ := V.val (f / f₀) P hq
  refine ⟨r, mem_L_of_mem_add_single V (Submodule.sub_mem _ hf (Submodule.smul_mem _ r hf₀)) ?_⟩
  intro hne
  have heq : f - r • f₀ = f₀ * (f / f₀ - algebraMap ℂ F r) := by
    rw [mul_sub, mul_div_cancel₀ _ g0, Algebra.smul_def, mul_comm]
  rcases hr with hr | hr
  · exact absurd (by rw [heq, hr, sub_self, mul_zero]) hne
  · have h0 : f / f₀ - algebraMap ℂ F r ≠ 0 := by
      intro h
      rw [heq, h, mul_zero] at hne
      exact hne rfl
    rw [heq, V.mul _ _ g0 h0]
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega

private lemma exists_le_sup_span (D : X →₀ ℤ) (P : X) :
    ∃ f₀ : F, V.L (D + Finsupp.single P 1) ≤ V.L D ⊔ ℂ ∙ f₀ := by
  by_cases h : ∃ f₀ ∈ V.L (D + Finsupp.single P 1), f₀ ∉ V.L D
  · obtain ⟨f₀, hf₀, hn⟩ := h
    refine ⟨f₀, fun f hf => ?_⟩
    obtain ⟨r, hr⟩ := exists_sub_smul_mem V hf hf₀ hn
    exact Submodule.mem_sup.mpr
      ⟨f - r • f₀, hr, r • f₀, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩, sub_add_cancel f _⟩
  · simp only [not_exists, not_and, not_not] at h
    exact ⟨0, fun f hf => Submodule.mem_sup_left (h f hf)⟩

private lemma finite_L_add_single (D : X →₀ ℤ) (P : X) [FiniteDimensional ℂ (V.L D)] :
    FiniteDimensional ℂ (V.L (D + Finsupp.single P 1)) := by
  obtain ⟨f₀, h⟩ := exists_le_sup_span V D P
  exact Submodule.finiteDimensional_of_le h

private lemma finite_L [Nonempty X] (D : X →₀ ℤ) : FiniteDimensional ℂ (V.L D) := by
  obtain ⟨P⟩ := ‹Nonempty X›
  suffices h : ∀ k : ℕ, ∀ E : X →₀ ℤ, E.degree < k → FiniteDimensional ℂ (V.L E) from
    h (D.degree + 1).toNat D (by omega)
  intro k
  induction k with
  | zero =>
    intro E hE
    rw [L_eq_bot V (by exact_mod_cast hE)]
    infer_instance
  | succ k ih =>
    intro E hE
    have h1 : FiniteDimensional ℂ (V.L (E - Finsupp.single P 1)) :=
      ih _ (by rw [map_sub, Finsupp.degree_single]; push_cast at hE; omega)
    have h2 := finite_L_add_single V (E - Finsupp.single P 1) P
    rwa [sub_add_cancel] at h2

private lemma l_mono [Nonempty X] {D E : X →₀ ℤ} (h : D ≤ E) : V.l D ≤ V.l E := by
  have := finite_L V E
  exact Submodule.finrank_mono (L_mono V h)

private lemma l_add_single [Nonempty X] (D : X →₀ ℤ) (P : X) :
    V.l (D + Finsupp.single P 1) ≤ V.l D + 1 := by
  have := finite_L V D
  obtain ⟨f₀, h⟩ := exists_le_sup_span V D P
  have h1 : Module.finrank ℂ (ℂ ∙ f₀) ≤ 1 := by
    by_cases hf : f₀ = 0
    · rw [hf, Submodule.span_zero_singleton, finrank_bot]
      omega
    · rw [finrank_span_singleton hf]
  calc V.l (D + Finsupp.single P 1) ≤ Module.finrank ℂ ↥(V.L D ⊔ ℂ ∙ f₀) :=
        Submodule.finrank_mono h
    _ ≤ V.l D + Module.finrank ℂ (ℂ ∙ f₀) := Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ V.l D + 1 := by omega

private lemma l_le_add [Nonempty X] {D E : X →₀ ℤ} (h : D ≤ E) :
    (V.l E : ℤ) ≤ V.l D + (E - D).degree := by
  suffices key : ∀ n : ℕ, ∀ E : X →₀ ℤ, D ≤ E → (E - D).degree = n →
      (V.l E : ℤ) ≤ V.l D + n by
    have h0 : 0 ≤ (E - D).degree :=
      degree_nonneg_of_nonneg fun P => by simpa using h P
    have := key (E - D).degree.toNat E h (by omega)
    rwa [Int.toNat_of_nonneg h0] at this
  intro n
  induction n with
  | zero =>
    intro E hE hn
    have : E - D = 0 :=
      eq_zero_of_nonneg_of_degree_nonpos (fun P => by simpa using hE P) (by simp [hn])
    rw [sub_eq_zero.mp this]
    simp
  | succ n ih =>
    intro E hE hn
    obtain ⟨P, hP⟩ : ∃ P, D P < E P := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      have : E = D := le_antisymm hc hE
      rw [this, sub_self, map_zero] at hn
      omega
    have hE' : D ≤ E - Finsupp.single P 1 := by
      intro Q
      by_cases hQ : Q = P
      · subst hQ
        simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_of_ne hQ]
        simpa using hE Q
    have hn' : (E - Finsupp.single P 1 - D).degree = (n : ℤ) := by
      rw [map_sub, map_sub, Finsupp.degree_single]
      rw [map_sub] at hn
      push_cast at hn
      omega
    have h1 := ih _ hE' hn'
    have h2 := l_add_single V (E - Finsupp.single P 1) P
    rw [sub_add_cancel] at h2
    push_cast
    omega

private lemma riemannRochDim_add_divisor {f : F} (hf : f ≠ 0) (D : X →₀ ℤ) : V.l (D + V.dv f) = V.l D := by
  have hinj : Function.Injective (LinearMap.mulRight ℂ f) := fun a b hab =>
    mul_right_cancel₀ hf (by simpa using hab)
  have hmap : (V.L (D + V.dv f)).map (LinearMap.mulRight ℂ f) = V.L D := by
    ext h
    simp only [Submodule.mem_map, LinearMap.mulRight_apply]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rcases (mem_L V).mp hg with g0 | hg
      · exact (mem_L V).mpr (Or.inl (by simp [g0]))
      by_cases g0 : g = 0
      · exact (mem_L V).mpr (Or.inl (by simp [g0]))
      refine (mem_L V).mpr (Or.inr ?_)
      rw [V.mul g f g0 hf]
      rwa [show V.dv g + V.dv f + D = V.dv g + (D + V.dv f) by abel]
    · intro hh
      refine ⟨h * f⁻¹, ?_, by rw [mul_assoc, inv_mul_cancel₀ hf, mul_one]⟩
      rcases (mem_L V).mp hh with h0 | hh
      · exact (mem_L V).mpr (Or.inl (by simp [h0]))
      by_cases h0 : h = 0
      · exact (mem_L V).mpr (Or.inl (by simp [h0]))
      refine (mem_L V).mpr (Or.inr ?_)
      rw [V.mul h f⁻¹ h0 (inv_ne_zero hf), divisor_inv₃]
      rwa [show V.dv h + -V.dv f + (D + V.dv f) = V.dv h + D by abel]
  unfold Places.l
  rw [← hmap]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq

private lemma L_zero [Nonempty X] {f : F} : f ∈ V.L 0 ↔ ∃ r : ℂ, f = algebraMap ℂ F r := by
  constructor
  · intro hf
    by_cases f0 : f = 0
    · exact ⟨0, by simp [f0]⟩
    have h0 : V.dv f = 0 := by
      have h := ((mem_L V).mp hf).resolve_left f0
      rw [add_zero] at h
      exact eq_zero_of_nonneg_of_degree_nonpos h (by rw [V.deg])
    obtain ⟨P⟩ := ‹Nonempty X›
    obtain ⟨r, hr⟩ := V.val f P (by simp [h0])
    refine ⟨r, hr.resolve_right fun hpos => ?_⟩
    by_cases hd : f - algebraMap ℂ F r = 0
    · rw [hd, divisor_zero₂] at hpos
      simp at hpos
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp [h0] at hpos
    have hge : 0 ≤ V.dv (f - algebraMap ℂ F r) := by
      intro Q
      have := V.add f (-algebraMap ℂ F r) Q f0
        (neg_ne_zero.mpr ((map_ne_zero (algebraMap ℂ F)).mpr hr0)) (by rwa [← sub_eq_add_neg])
      rw [divisor_neg, V.const, h0, ← sub_eq_add_neg] at this
      simpa using this
    have hz := eq_zero_of_nonneg_of_degree_nonpos hge (by rw [V.deg])
    rw [hz] at hpos
    simp at hpos
  · rintro ⟨r, rfl⟩
    exact (mem_L V).mpr (Or.inr (by rw [V.const, add_zero]))

private lemma L_zero_eq_span [Nonempty X] : V.L 0 = ℂ ∙ (1 : F) := by
  ext f
  rw [L_zero V, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, (Algebra.algebraMap_eq_smul_one r).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, (Algebra.algebraMap_eq_smul_one r).symm⟩

private lemma l_zero [Nonempty X] : V.l 0 = 1 := by
  unfold Places.l
  rw [L_zero_eq_span V]
  exact finrank_span_singleton one_ne_zero

private lemma l_pos_iff [Nonempty X] {D : X →₀ ℤ} : 0 < V.l D ↔ ∃ f ≠ 0, 0 ≤ V.dv f + D := by
  have := finite_L V D
  unfold Places.l
  rw [Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨⟨f, hf⟩, hne⟩
    have f0 : f ≠ 0 := fun h => hne (by simp [h])
    exact ⟨f, f0, ((mem_L V).mp hf).resolve_left f0⟩
  · rintro ⟨f, f0, hf⟩
    exact ⟨⟨f, (mem_L V).mpr (Or.inr hf)⟩, fun h => f0 (by simpa using congrArg Subtype.val h)⟩

private lemma l_lt_iff [Nonempty X] {D : X →₀ ℤ} (P : X) :
    V.l (D - Finsupp.single P 1) < V.l D ↔
      ∃ f ≠ 0, 0 ≤ V.dv f + D ∧ V.dv f P + D P = 0 := by
  have hle : V.L (D - Finsupp.single P 1) ≤ V.L D :=
    L_mono V (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one))
  constructor
  · intro hlt
    by_contra hc
    simp only [not_exists, not_and] at hc
    have hge : V.L D ≤ V.L (D - Finsupp.single P 1) := by
      intro f hf
      rcases (mem_L V).mp hf with f0 | hf'
      · exact (mem_L V).mpr (Or.inl f0)
      by_cases f0 : f = 0
      · exact (mem_L V).mpr (Or.inl f0)
      have hP := hc f f0 hf'
      refine (mem_L V).mpr (Or.inr fun Q => ?_)
      have := hf' Q
      have hP0 := hf' P
      simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.coe_zero,
        Pi.zero_apply] at this hP0 ⊢
      by_cases hQ : Q = P
      · subst hQ
        simp only [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hQ]
        omega
    unfold Places.l at hlt
    rw [le_antisymm hle hge] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨f, f0, hf, hP⟩
    have := finite_L V D
    have hn : f ∉ V.L (D - Finsupp.single P 1) := by
      intro hm
      have := ((mem_L V).mp hm).resolve_left f0 P
      simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne hle fun h => hn (h ▸ (mem_L V).mpr (Or.inr hf)))

private lemma l_inf_sup [Nonempty X] (D E : X →₀ ℤ) : V.l D + V.l E ≤ V.l (D ⊓ E) + V.l (D ⊔ E) := by
  have := finite_L V D
  have := finite_L V E
  have := finite_L V (D ⊔ E)
  have hsup : V.L D ⊔ V.L E ≤ V.L (D ⊔ E) := sup_le (L_mono V le_sup_left) (L_mono V le_sup_right)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V.L D) (V.L E)
  have h2 : Module.finrank ℂ ↥(V.L D ⊔ V.L E) ≤ V.l (D ⊔ E) := Submodule.finrank_mono hsup
  unfold Places.l at h2 ⊢
  rw [L_inf V]
  omega

end BoundedPoleFunctions

theorem functionFieldPlaceLemmas_holds : FunctionFieldPlaceLemmasOf := by
  intro _
  exact
    { Places_mem_L := fun V => BoundedPoleFunctions.mem_L V
      Places_divisor_inv₂ := fun V f => BoundedPoleFunctions.divisor_inv₃ V f
      Places_divisor_neg₂ := fun V f => BoundedPoleFunctions.divisor_neg V f
      Places_divisor_zpow₂ := fun V f n => BoundedPoleFunctions.divisor_zpow₂ V f n
      Places_divisor_smul₂ := fun V f _ hr => BoundedPoleFunctions.divisor_smul₂ V f hr
      Places_divisor_add_of_lt₂ := fun V _ _ _ hf hg h => BoundedPoleFunctions.divisor_add_of_lt V hf hg h
      Places_L_mono := fun V _ _ h => BoundedPoleFunctions.L_mono V h
      Places_L_inf := fun V D E => BoundedPoleFunctions.L_inf V D E
      Places_mul_mem_L := fun V _ _ _ _ hf hg => BoundedPoleFunctions.mul_mem_L V hf hg
      Places_L_eq_bot := fun V _ h => BoundedPoleFunctions.L_eq_bot V h
      Places_finite_L := fun V _ D => BoundedPoleFunctions.finite_L V D
      Places_l_mono := fun V _ _ _ h => BoundedPoleFunctions.l_mono V h
      Places_l_add_single := fun V _ D P => BoundedPoleFunctions.l_add_single V D P
      Places_l_le_add := fun V _ _ _ h => BoundedPoleFunctions.l_le_add V h
      Places_dimension_add_divisor := fun V _ hf D => BoundedPoleFunctions.riemannRochDim_add_divisor V hf D
      Places_L_zero := fun V _ _ => BoundedPoleFunctions.L_zero V
      Places_l_zero := fun V _ => BoundedPoleFunctions.l_zero V
      Places_l_pos_iff := fun V _ _ => BoundedPoleFunctions.l_pos_iff V
      Places_l_lt_iff := fun V _ _ P => BoundedPoleFunctions.l_lt_iff V P
      Places_l_inf_sup := fun V _ D E => BoundedPoleFunctions.l_inf_sup V D E }

end AbcNumberFields.Torelli
