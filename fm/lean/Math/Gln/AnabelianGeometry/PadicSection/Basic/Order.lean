import Gln.AnabelianGeometry.PadicSection.Basic.Places
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.InertiaAndRamification

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Curve
open SectionsAndComplements.FunctionField₂
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Z : X.Cover} {σ : X.Galois} {a f g y : X.Ω}
  {w z : ValuationSubring X.Ω} {m m' : ℤ} {n : ℕ} {D D' : Set (ValuationSubring X.Ω)}

private theorem exists_valuation_eq_zpow (hw : IsPlace X.k w) :
    ∃ π ∈ (⊥ : X.Cover), π ≠ 0 ∧ w.valuation π < 1 ∧
      ∀ a ∈ (⊥ : X.Cover), a ≠ 0 → ∃ m : ℤ, w.valuation a = w.valuation π ^ m := by
  let v := w.comap (algebraMap X.F X.Ω)
  have : IsDiscreteValuationRing v :=
    ((isPlace_comap_iff (F := X.F) w).2 hw).isDiscreteValuationRing X.isCurve
  let i : v →+* w := incl v w fun _ h => h
  have : IsLocalHom i := incl_isLocalHom v w fun _ => Iff.rfl
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v
  have key (a : v) (ha : (i a).1 ≠ 0) : ∃ m : ℤ, w.valuation (i a).1 = w.valuation (i π).1 ^ m := by
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := a)
      (by rintro rfl; simp at ha) hπ
    exact ⟨n, by simp [(w.valuation_eq_one_iff _).1 (u.isUnit.map i)]⟩
  refine ⟨i π, ⟨π.1, rfl⟩, (map_ne_zero (algebraMap X.F X.Ω)).2 fun h => hπ.ne_zero (Subtype.ext h),
    (w.valuation_lt_one_iff _).1 fun h => hπ.not_isUnit (h.of_map i), fun a ha h0 => ?_⟩
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 ha
  rcases v.mem_or_inv_mem a with h | h
  · exact key ⟨a, h⟩ h0
  · have e : (i ⟨a⁻¹, h⟩).1 = (algebraMap X.F X.Ω a)⁻¹ := map_inv₀ (algebraMap X.F X.Ω) a
    obtain ⟨m, hm⟩ := key ⟨a⁻¹, h⟩ (e ▸ inv_ne_zero h0)
    exact ⟨-m, by rw [zpow_neg, ← hm, e, map_inv₀, inv_inv]⟩

private theorem hasOrder_one_of_zpow {π : X.Ω} (hπ : π ∈ (⊥ : X.Cover)) (h0 : π ≠ 0)
    (h1 : w.valuation π < 1)
    (h : ∀ a ∈ (⊥ : X.Cover), a ≠ 0 → ∃ m : ℤ, w.valuation a = w.valuation π ^ m) :
    X.HasOrder w π 1 := by
  refine ⟨π, hπ, h1, fun a ha ha1 => ?_, (zpow_one _).symm⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  obtain ⟨m, hm⟩ := h a ha ha0
  have anti := zpow_right_strictAnti₀ (w.valuation.pos_iff.2 h0) h1
  have : 0 < m := anti.lt_iff_gt.1 (by simpa [hm] using ha1)
  simpa [hm] using anti.antitone (show 1 ≤ m from this)

theorem exists_uniformizer (hw : IsPlace X.k w) : ∃ π ∈ (⊥ : X.Cover), X.HasOrder w π 1 :=
  let ⟨π, hπ, h0, h1, h⟩ := exists_valuation_eq_zpow hw
  ⟨π, hπ, hasOrder_one_of_zpow hπ h0 h1 h⟩

theorem HasOrder.ne_zero (h : X.HasOrder w f m) (hw : IsPlace X.k w) : f ≠ 0 := by
  obtain ⟨π, hπ, h0, h1, -⟩ := exists_valuation_eq_zpow hw
  obtain ⟨π', -, -, hle, e⟩ := h
  exact w.valuation.pos_iff.1 (e ▸ zpow_pos ((w.valuation.pos_iff.2 h0).trans_le (hle π hπ h1)) m)

theorem hasOrder_iff {π : X.Ω} (hπ : X.HasOrder w π 1) :
    X.HasOrder w f m ↔ w.valuation f = w.valuation π ^ m := by
  obtain ⟨π₀, h₀, h1, hle, e⟩ := hπ
  rw [e, zpow_one]
  refine ⟨fun ⟨π', h', h1', hle', e'⟩ => ?_, fun h => ⟨π₀, h₀, h1, hle, h⟩⟩
  rw [e', le_antisymm (hle π' h' h1') (hle' π₀ h₀ h1)]

theorem HasOrder.of_valuation_eq (h : X.HasOrder w f m) (e : w.valuation g = w.valuation f) :
    X.HasOrder w g m := by
  rwa [HasOrder, e]

theorem exists_hasOrder_of_mem_bot (hw : IsPlace X.k w) (hf : f ∈ (⊥ : X.Cover)) (hf0 : f ≠ 0) :
    ∃ m, X.HasOrder w f m :=
  let ⟨_, hπ, h0, h1, h⟩ := exists_valuation_eq_zpow hw
  (h f hf hf0).imp fun _ => (hasOrder_iff (hasOrder_one_of_zpow hπ h0 h1 h)).2

theorem HasOrder.le_iff (hf : X.HasOrder w f m) (hg : X.HasOrder w g m') (hw : IsPlace X.k w) :
    w.valuation f ≤ w.valuation g ↔ m' ≤ m := by
  obtain ⟨π, hπ, h0, h1, h⟩ := exists_valuation_eq_zpow hw
  rw [hasOrder_iff (hasOrder_one_of_zpow hπ h0 h1 h)] at hf hg
  rw [hf, hg]
  exact (zpow_right_strictAnti₀ (w.valuation.pos_iff.2 h0) h1).le_iff_ge

theorem HasOrder.unique (h : X.HasOrder w f m) (h' : X.HasOrder w f m') (hw : IsPlace X.k w) :
    m = m' :=
  le_antisymm ((h'.le_iff h hw).1 le_rfl) ((h.le_iff h' hw).1 le_rfl)

theorem hasOrder_zero_iff (hw : IsPlace X.k w) : X.HasOrder w f 0 ↔ w.valuation f = 1 := by
  obtain ⟨π, -, hπ⟩ := exists_uniformizer hw
  rw [hasOrder_iff hπ, zpow_zero]

theorem hasOrder_one (hw : IsPlace X.k w) : X.HasOrder w 1 0 := (hasOrder_zero_iff hw).2 (map_one _)

theorem hasOrder_of_isAlgebraic (hw : IsPlace X.k w) (ha : IsAlgebraic X.k a) (h : a ≠ 0) :
    X.HasOrder w a 0 :=
  (hasOrder_zero_iff hw).2 (valuation_eq_one_of_isAlgebraic hw ha h)

theorem HasOrder.mem_iff (h : X.HasOrder w f m) (hw : IsPlace X.k w) : f ∈ w ↔ 0 ≤ m := by
  rw [← h.le_iff (hasOrder_one hw) hw, map_one, w.valuation_le_one_iff]

theorem HasOrder.mem_nonunits_iff (h : X.HasOrder w f m) (hw : IsPlace X.k w) :
    f ∈ w.nonunits ↔ 0 < m := by
  rw [← not_le, ← (hasOrder_one hw).le_iff h hw, map_one, not_le, w.mem_nonunits_iff]

theorem HasOrder.mul (hf : X.HasOrder w f m) (hg : X.HasOrder w g m') (hw : IsPlace X.k w) :
    X.HasOrder w (f * g) (m + m') := by
  obtain ⟨π, -, hπ⟩ := exists_uniformizer hw
  rw [hasOrder_iff hπ] at hf hg ⊢
  rw [map_mul, hf, hg, zpow_add₀ ((map_ne_zero _).2 (hπ.ne_zero hw))]

theorem HasOrder.zpow (h : X.HasOrder w f m) (n : ℤ) : X.HasOrder w (f ^ n) (n * m) :=
  let ⟨π, hπ, h1, hle, e⟩ := h
  ⟨π, hπ, h1, hle, by rw [map_zpow₀, e, zpow_mul']⟩

theorem HasOrder.pow (h : X.HasOrder w f m) (n : ℕ) : X.HasOrder w (f ^ n) (n * m) := by
  simpa using h.zpow n

theorem HasOrder.inv (h : X.HasOrder w f m) : X.HasOrder w f⁻¹ (-m) := by
  simpa using h.zpow (-1)

theorem HasOrder.div (hf : X.HasOrder w f m) (hg : X.HasOrder w g m') (hw : IsPlace X.k w) :
    X.HasOrder w (f / g) (m - m') :=
  div_eq_mul_inv f g ▸ hf.mul hg.inv hw

theorem hasOrder_prod {ι : Type*} {s : Finset ι} {f : ι → X.Ω} {m : ι → ℤ} (hw : IsPlace X.k w)
    (h : ∀ i ∈ s, X.HasOrder w (f i) (m i)) : X.HasOrder w (∏ i ∈ s, f i) (∑ i ∈ s, m i) := by
  induction s using Finset.cons_induction with
  | empty => exact hasOrder_one hw
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.prod_cons, Finset.sum_cons]
    exact h.1.mul (ih h.2) hw

private theorem valuation_eq_of_pow (hn : n ≠ 0) (h : w.valuation (f ^ n) = w.valuation (g ^ n)) :
    w.valuation f = w.valuation g := by
  rwa [map_pow, map_pow, pow_left_inj₀ (by simp) (by simp) hn] at h

theorem HasOrder.of_pow (h : X.HasOrder w (f ^ n) (n * m)) (hn : n ≠ 0) : X.HasOrder w f m := by
  obtain ⟨π, hπ, h1, hle, e⟩ := h
  refine ⟨π, hπ, h1, hle, ?_⟩
  rw [← map_zpow₀] at e ⊢
  exact valuation_eq_of_pow hn (by rw [e, zpow_mul', zpow_natCast])

private theorem apply_of_mem_bot (σ : X.Galois) (ha : a ∈ (⊥ : X.Cover)) : σ a = a := by
  obtain ⟨a, rfl⟩ := ha
  exact σ.commutes a

theorem HasOrder.smul (h : X.HasOrder w f m) (σ : X.Galois) : X.HasOrder (σ • w) (σ f) m := by
  obtain ⟨π, hπ, h1, hle, e⟩ := h
  have lt (a : X.Ω) : (σ • w).valuation (σ a) < 1 ↔ w.valuation a < 1 := apply_mem_nonunits_smul
  refine ⟨σ π, by rwa [apply_of_mem_bot σ hπ], (lt π).2 h1, fun a ha ha1 => ?_, ?_⟩
  · rw [← apply_of_mem_bot σ ha] at ha1 ⊢
    exact valuation_smul_le_iff.2 (hle a ha ((lt a).1 ha1))
  · rw [← map_zpow₀, ← map_zpow₀, valuation_smul_eq_iff, e, map_zpow₀]

theorem hasOrder_smul_iff (σ : X.Galois) : X.HasOrder (σ • w) (σ f) m ↔ X.HasOrder w f m :=
  ⟨fun h => by simpa using h.smul σ⁻¹, fun h => h.smul σ⟩

private theorem valuation_term_le (hw : IsPlace X.k w) (hZ : ∀ f ∈ Z, f ≠ 0 → ∃ m, X.HasOrder w f m)
    (P : Polynomial Z) (hy : ∀ d ≤ P.natDegree, d ≠ 0 → ∀ m, ¬ X.HasOrder w (y ^ d) m) {i : ℕ}
    (hi : i ≤ P.natDegree) :
    w.valuation (P.coeff i * y ^ i) ≤ w.valuation (Polynomial.aeval y P) := by
  let t (i : ℕ) : X.Ω := P.coeff i * y ^ i
  have key (i j : ℕ) (hij : i < j) (hj : j ≤ P.natDegree) (h0 : w.valuation (t i) ≠ 0) :
      w.valuation (t i) ≠ w.valuation (t j) := fun e => by
    obtain ⟨hi0, hyi⟩ := mul_ne_zero_iff.1 ((map_ne_zero _).1 h0)
    have hj0 := left_ne_zero_of_mul ((map_ne_zero _).1 (e ▸ h0))
    obtain ⟨m, hm⟩ := hZ _ (P.coeff i).2 hi0
    obtain ⟨m', hm'⟩ := hZ _ (P.coeff j).2 hj0
    refine hy (j - i) (by omega) (by omega) _ ((hm.div hm' hw).of_valuation_eq ?_)
    rw [map_div₀, eq_div_iff ((map_ne_zero _).2 hj0)]
    refine mul_right_cancel₀ ((map_ne_zero w.valuation).2 hyi) ?_
    simp only [← map_mul]
    rw [mul_right_comm, pow_sub_mul_pow y hij.le, mul_comm]
    exact e.symm
  obtain ⟨j, hj, hmax⟩ := (Finset.range (P.natDegree + 1)).exists_max_image
    (fun i => w.valuation (t i)) ⟨0, by simp⟩
  refine (hmax i (Finset.mem_range_succ_iff.2 hi)).trans ?_
  rcases eq_or_ne (w.valuation (t j)) 0 with h0 | h0
  · simp only [h0, zero_le]
  rw [Polynomial.aeval_eq_sum_range]
  refine (w.valuation.map_sum_eq_of_lt (f := t) hj fun l hl => ?_).ge
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hl
  refine (hmax l hl.1).lt_of_ne fun e => ?_
  rcases lt_or_gt_of_ne hl.2 with h | h
  · exact key l j h (Finset.mem_range_succ_iff.1 hj) (e ▸ h0) e
  · exact key j l h (Finset.mem_range_succ_iff.1 hl.1) h0 e.symm

private theorem exists_hasOrder_pow_le (hw : IsPlace X.k w)
    (hZ : ∀ f ∈ Z, f ≠ 0 → ∃ m, X.HasOrder w f m) (h0 : y ≠ 0) :
    ∃ d ≤ (minpoly Z y).natDegree, d ≠ 0 ∧ ∃ m, X.HasOrder w (y ^ d) m := by
  by_contra! h
  have := valuation_term_le hw hZ _ h le_rfl
  rw [(minpoly.monic (Algebra.IsIntegral.isIntegral (R := Z) y)).coeff_natDegree] at this
  simp [h0] at this

theorem exists_hasOrder_pow (hw : IsPlace X.k w) (h0 : f ≠ 0) :
    ∃ (n : ℕ) (m : ℤ), n ≠ 0 ∧ X.HasOrder w (f ^ n) m :=
  let ⟨n, _, hn, m, h⟩ := exists_hasOrder_pow_le hw (fun _ => exists_hasOrder_of_mem_bot hw) h0
  ⟨n, m, hn, h⟩

theorem HasOrder.apply_eq (h : X.HasOrder w y m) (hw : IsPlace X.k w) (hσ : Inertial w σ) (hn : n ≠ 0)
    (hy : σ (y ^ n) = y ^ n) : σ y = y := by
  obtain ⟨π, hπ, h1⟩ := exists_uniformizer hw
  have h0 := h.ne_zero hw
  have hu : w.valuation (y / π ^ m) = 1 :=
    (hasOrder_zero_iff hw).1 (by simpa using h.div (h1.zpow m) hw)
  have hζ : IsAlgebraic X.k (σ y / y) :=
    isAlgebraic_of_pow_eq_one hn (by rw [div_pow, ← map_pow, hy, div_self (pow_ne_zero n h0)])
  have := hσ.2 _ ((w.valuation_le_one_iff _).1 hu.le)
  rw [map_div₀, map_zpow₀, apply_of_mem_bot σ hπ,
    show σ y / π ^ m - y / π ^ m = (σ y / y - 1) * (y / π ^ m) by field_simp, w.mem_nonunits_iff,
    map_mul, hu, mul_one] at this
  exact eq_of_div_eq_one (sub_eq_zero.1 (eq_zero_of_mem_nonunits hw (hζ.sub isAlgebraic_one) this))

theorem apply_div_eq_zpow {ρ : X.Ω} (hw : IsPlace X.k w) (hσ : Inertial w σ) (hn : n ≠ 0)
    (hρ : X.HasOrder w (ρ ^ n) 1) (hy : X.HasOrder w (y ^ n) m) (hσρ : σ (ρ ^ n) = ρ ^ n)
    (hσy : σ (y ^ n) = y ^ n) : σ y / y = (σ ρ / ρ) ^ m := by
  have hρ0 := ne_zero_pow hn (hρ.ne_zero hw)
  have e : (y / ρ ^ m) ^ n = y ^ n / (ρ ^ n) ^ m := by
    rw [div_pow, ← zpow_natCast (ρ ^ m), zpow_comm, zpow_natCast]
  have hu : X.HasOrder w (y / ρ ^ m) 0 := .of_pow (by simpa [e] using hy.div (hρ.zpow m) hw) hn
  have := hu.apply_eq hw hσ hn (by rw [e, map_div₀, map_zpow₀, hσρ, hσy])
  rwa [map_div₀, map_zpow₀, div_eq_div_iff_div_eq_div' (zpow_ne_zero m ((map_ne_zero σ).2 hρ0))
    (ne_zero_pow hn (hy.ne_zero hw)), ← div_zpow] at this

theorem exists_inertial_eqOn (hw : IsPlace X.k w) (h : ∀ f ∈ Z, f ∈ w → σ f - f ∈ w.nonunits) :
    ∃ τ : X.Galois, Inertial w τ ∧ ∀ f ∈ Z, τ f = σ f := by
  have : Normal Z X.Ω := .tower_top_of_normal X.F Z X.Ω
  have hc : Carries σ (σ⁻¹ • w) w := smul_eq_iff_forall.1 (smul_inv_smul σ w)
  have hm := mem_fibre_of_forall_mem (Z := Z) hw ((isPlace_smul_iff σ⁻¹).2 hw) fun f hf hfw =>
    (hc f).1 (by simpa using add_mem (w.nonunits_subset (h f hf hfw)) hfw)
  have : IsLocalHom hc.hom := ⟨fun x hx => by
    by_contra hx'
    exact ValuationSubring.coe_mem_nonunits_iff.1 (show ((hc.hom x : w) : X.Ω) ∈ _ from
      (hc.nonunits x).2 (ValuationSubring.coe_mem_nonunits_iff.2 hx')) hx⟩
  have key (x y : w) :
      IsLocalRing.residue w x = IsLocalRing.residue w y ↔ (x : X.Ω) - y ∈ w.nonunits := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ← ValuationSubring.coe_mem_nonunits_iff]
    rfl
  obtain ⟨τ, hτ, hτ'⟩ := exists_conj_residue (F := Z) (fun a => (hm a a.2).symm)
    (IsLocalRing.residue w) ((IsLocalRing.residue w).comp hc.hom) fun a ha =>
      Eq.symm ((key _ _).2 (h a a.2 ha))
  exact ⟨σ * τ.restrictScalars X.F,
    ⟨fun x => (hc _).trans (hτ x), fun x hx => (key _ _).1 (hτ' ⟨x, hx⟩)⟩,
    fun f hf => congrArg σ (τ.commutes ⟨f, hf⟩)⟩

private theorem exists_inertial_root {ρ ρ' : X.Ω} (hw : IsPlace X.k w)
    (hZ : ∀ f ∈ Z, f ≠ 0 → ∃ m, X.HasOrder w f m) (hn : n ≠ 0) (hρZ : ρ ^ n ∈ Z)
    (hρ : X.HasOrder w (ρ ^ n) 1) (e : ρ' ^ n = ρ ^ n) :
    ∃ σ : X.Galois, Inertial w σ ∧ σ ρ = ρ' ∧ ∀ f ∈ Z, σ f = f := by
  have : Normal Z X.Ω := .tower_top_of_normal X.F Z X.Ω
  have hint : IsIntegral Z ρ := Algebra.IsIntegral.isIntegral ρ
  have hle {d : ℕ} {m : ℤ} (hd : d ≠ 0) (h : X.HasOrder w (ρ ^ d) m) : n ≤ d :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Int.natCast_dvd_natCast.1
      ⟨m, by simpa using (hρ.pow d).unique (pow_right_comm ρ d n ▸ h.pow n) hw⟩)
  have hmin : .X ^ n - .C ⟨ρ ^ n, hρZ⟩ = minpoly Z ρ := by
    obtain ⟨d, hd, hd0, m, hm⟩ := exists_hasOrder_pow_le hw hZ (ne_zero_pow hn (hρ.ne_zero hw))
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (Polynomial.monic_X_pow_sub_C _ hn) (minpoly.dvd _ _ (by simp))
      (by simpa using (hle hd0 hm).trans hd)
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (x := ρ') hint.isAlgebraic (by simp [← hmin, e])
  suffices h : ∀ f ∈ Z⟮ρ⟯, f ∈ w → σ f - f ∈ w.nonunits by
    obtain ⟨τ, hτ, hτσ⟩ :=
      exists_inertial_eqOn (Z := Z⟮ρ⟯.restrictScalars X.F) (σ := σ.restrictScalars X.F) hw h
    exact ⟨τ, hτ, (hτσ ρ (IntermediateField.mem_adjoin_simple_self Z ρ)).trans hσ,
      fun f hf => (hτσ f (Z⟮ρ⟯.algebraMap_mem ⟨f, hf⟩)).trans (σ.commutes ⟨f, hf⟩)⟩
  intro f hf hfw
  obtain ⟨P, hP, rfl⟩ : ∃ P : Polynomial Z, P.natDegree < n ∧ f = Polynomial.aeval ρ P := by
    obtain ⟨P, hP, h⟩ := (IntermediateField.adjoin.powerBasis hint).exists_eq_aeval ⟨f, hf⟩
    exact ⟨P, by simpa [← hmin] using hP,
      (congrArg Subtype.val h).trans (Polynomial.aeval_algHom_apply Z⟮ρ⟯.val _ P).symm⟩
  have hP' : ∀ d ≤ P.natDegree, d ≠ 0 → ∀ m, ¬ X.HasOrder w (ρ ^ d) m :=
    fun d hd hd0 m hm => ((hle hd0 hm).trans hd).not_gt hP
  rw [← Polynomial.aeval_algHom_apply, hσ, Polynomial.aeval_eq_sum_range,
    Polynomial.aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine sum_mem fun i hi => ?_
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  rw [Finset.mem_range_succ_iff] at hi
  have hlt : w.valuation (P.coeff i * ρ ^ i) < 1 := by
    refine ((valuation_term_le hw hZ P hP' hi).trans ((w.valuation_le_one_iff _).2 hfw)).lt_of_ne
      fun h => ?_
    rw [← hasOrder_zero_iff hw] at h
    have h0 := left_ne_zero_of_mul (h.ne_zero hw)
    obtain ⟨m, hm⟩ := hZ _ (P.coeff i).2 h0
    exact hP' i hi hi0 _ (mul_div_cancel_left₀ (ρ ^ i) h0 ▸ h.div hm hw)
  have hlt' : w.valuation (P.coeff i * ρ' ^ i) < 1 := by
    rwa [map_mul, map_pow, valuation_eq_of_pow hn (congrArg w.valuation e), ← map_pow, ← map_mul]
  exact sub_mem hlt' hlt

theorem exists_inertial_apply_eq {ζ : X.Ω} (hw : IsPlace X.k w) (hn : n ≠ 0) (hζ : ζ ^ n = 1) :
    ∃ σ : X.Galois, Inertial w σ ∧
      ∀ (y : X.Ω) (m : ℤ), σ (y ^ n) = y ^ n → X.HasOrder w (y ^ n) m → σ y = ζ ^ m * y := by
  obtain ⟨π, hπ, hρ⟩ := exists_uniformizer hw
  obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π (Nat.pos_of_ne_zero hn)
  obtain ⟨σ, hσ, e, hfix⟩ := exists_inertial_root (ρ' := ζ * ρ) hw
    (fun _ => exists_hasOrder_of_mem_bot hw) hn hπ hρ (by rw [mul_pow, hζ, one_mul])
  refine ⟨σ, hσ, fun y m hσy hy => ?_⟩
  rw [← div_eq_iff (ne_zero_pow hn (hy.ne_zero hw)), apply_div_eq_zpow hw hσ hn hρ hy (hfix _ hπ) hσy,
    e, mul_div_cancel_right₀ _ (ne_zero_pow hn (hρ.ne_zero hw))]

theorem exists_hasOrder_of_inertial (hw : IsPlace X.k w) (h0 : f ≠ 0)
    (h : ∀ σ : X.Galois, Inertial w σ → σ f = f) : ∃ m, X.HasOrder w f m := by
  obtain ⟨n, m, hn, hm⟩ := exists_hasOrder_pow hw h0
  have : NeZero n := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X.Ω n
  obtain ⟨σ, hσ, e⟩ := exists_inertial_apply_eq hw hn hζ.pow_eq_one
  have := e f m (by rw [map_pow, h σ hσ]) hm
  rw [h σ hσ, right_eq_mul₀ h0, hζ.zpow_eq_one_iff_dvd] at this
  obtain ⟨m, rfl⟩ := this
  exact ⟨m, hm.of_pow hn⟩

theorem exists_hasOrder (hw : IsPlace X.k w) (hf : f ∈ X.universalCover) (h0 : f ≠ 0) :
    ∃ m, X.HasOrder w f m :=
  exists_hasOrder_of_inertial hw h0 fun σ => mem_universalCover_iff.1 hf w σ hw

theorem HasDivisorMod.ne_zero (h : X.HasDivisorMod n f D) : f ≠ 0 :=
  let ⟨w, hw⟩ := X.exists_isPlace
  let ⟨_, hm, _⟩ := h w hw
  hm.ne_zero hw

theorem hasDivisorMod_pow (hf : f ∈ X.universalCover) (h0 : f ≠ 0) (n : ℕ) :
    X.HasDivisorMod n (f ^ n) ∅ := fun _ hw =>
  let ⟨m, hm⟩ := exists_hasOrder hw hf h0
  ⟨n * m, hm.pow n, by simp⟩

theorem mem_universalCover_iff_hasDivisorMod (hn : n ≠ 0) (h0 : y ≠ 0) (hy : y ^ n ∈ X.universalCover) :
    y ∈ X.universalCover ↔ X.HasDivisorMod n (y ^ n) ∅ := by
  refine ⟨fun h => hasDivisorMod_pow h h0 n, fun h => mem_universalCover_iff.2 fun w σ hw hσ => ?_⟩
  obtain ⟨_, hm, -, hd⟩ := h w hw
  obtain ⟨m, rfl⟩ := hd id
  exact (hm.of_pow hn).apply_eq hw hσ hn (mem_universalCover_iff.1 hy w σ hw hσ)

theorem HasDivisorMod.div (hf : X.HasDivisorMod n f D) (hg : X.HasDivisorMod n g D) :
    X.HasDivisorMod n (f / g) ∅ := fun w hw => by
  obtain ⟨m, hm, h₁, h₂⟩ := hf w hw
  obtain ⟨m', hm', h₁', h₂'⟩ := hg w hw
  refine ⟨_, hm.div hm' hw, False.elim, fun _ => ?_⟩
  by_cases hD : w ∈ D
  · simpa using (h₁ hD).sub (h₁' hD)
  · exact (h₂ hD).sub (h₂' hD)

theorem HasDivisorMod.smul (h : X.HasDivisorMod n f D) (σ : X.Galois) :
    X.HasDivisorMod n (σ f) {w | σ⁻¹ • w ∈ D} := fun w hw =>
  let ⟨m, hm, hD⟩ := h (σ⁻¹ • w) ((isPlace_smul_iff σ⁻¹).2 hw)
  ⟨m, by simpa using hm.smul σ, hD⟩

end MainClauses.AnabelianReciprocity.PadicSection.Curve
