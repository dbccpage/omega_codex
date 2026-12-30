import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Chart

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open HahnSeries WithZero

namespace StableReduction

def laurentMap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) : LaurentSeries A →+* LaurentSeries B where
  toFun a := a.map φ
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom

@[simp] theorem coeff_laurentMap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : LaurentSeries A) (l : ℤ) :
    (laurentMap φ a).coeff l = φ (a.coeff l) := rfl

@[simp] theorem laurentMap_single {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (l : ℤ) (a : A) :
    laurentMap φ (single l a) = single l (φ a) := by ext; simp [coeff_single, apply_ite φ]

theorem laurentMap_injective {A B : Type} [CommRing A] [CommRing B] {φ : A →+* B} (h : Function.Injective φ) :
    Function.Injective (laurentMap φ) := fun _ _ e => HahnSeries.ext (funext fun l => h (congrArg (coeff · l) e))

theorem valuation_le_exp_iff {k : Type} [Field k] {a : LaurentSeries k} {m : ℤ} :
    Valued.v a ≤ exp m ↔ ∀ l < -m, a.coeff l = 0 := by
  rw [← LaurentSeries.valuation_le_iff_coeff_lt_eq_zero, neg_neg]

structure IsExpansion {k E : Type} [Field k] [CommRing E] [Algebra k E] (v : Valuation E ℤᵐ⁰)
    (φ : E →+* LaurentSeries k) : Prop where
  map_algebraMap : ∀ a, φ (algebraMap k E a) = C a
  valuation_eq : ∀ f, Valued.v (φ f) = v f

theorem IsExpansion.le_exp_iff {k E : Type} [Field k] [CommRing E] [Algebra k E] {v : Valuation E ℤᵐ⁰}
    {φ : E →+* LaurentSeries k} (h : IsExpansion v φ) {f : E} {m : ℤ} :
    v f ≤ exp m ↔ ∀ l < -m, (φ f).coeff l = 0 := by
  rw [← h.valuation_eq, valuation_le_exp_iff]

theorem IsExpansion.valuation_eq_exp_one {k E : Type} [Field k] [CommRing E] [Algebra k E] {v : Valuation E ℤᵐ⁰}
    {φ : E →+* LaurentSeries k} (h : IsExpansion v φ) {x : E} (hx : φ x = single (-1) 1) : v x = exp 1 := by
  rw [← h.valuation_eq, hx, LaurentSeries.valuation_single_zpow, neg_neg]

theorem IsExpansion.sub_coeff_le {k E : Type} [Field k] [CommRing E] [Algebra k E] {v : Valuation E ℤᵐ⁰}
    {φ : E →+* LaurentSeries k} (h : IsExpansion v φ) {f : E} (hf : v f ≤ 1) :
    v (f - algebraMap k E ((φ f).coeff 0)) ≤ exp (-1) := h.le_exp_iff.2 fun l hl => by
  rcases eq_or_ne l 0 with rfl | e
  · simp [h.map_algebraMap]
  · simp [h.map_algebraMap, e, (h.le_exp_iff (m := 0)).1 hf l (by omega)]

theorem exists_valuation_centre {R F E : Type} [CommRing R] [Field F] [Field E] (φ : R →+* F) (ψ : R →+* E)
    (h : Function.Injective φ) :
    ∃ A : ValuationSubring F, ∀ r, A.valuation (φ r) ≤ 1 ∧ (A.valuation (φ r) < 1 ↔ ψ r = 0) := by
  have := RingHom.ker_isPrime ψ
  let S := Localization.AtPrime (RingHom.ker ψ)
  obtain ⟨φ', e⟩ : ∃ φ' : S →+* F, ∀ r, φ' (algebraMap R S r) = φ r :=
    ⟨_, IsLocalization.lift_eq (M := (RingHom.ker ψ).primeCompl) fun r =>
      Ne.isUnit fun e => r.2 (by simp [(map_eq_zero_iff φ h).1 e])⟩
  obtain ⟨A, hA, hl⟩ := IsLocalRing.exists_factor_valuationRing φ'
  refine ⟨A, fun r => e r ▸ ⟨A.valuation_le_one ⟨_, hA _⟩, (A.valuation_lt_one_iff ⟨_, hA _⟩).symm.trans ?_⟩⟩
  exact (map_mem_nonunits_iff (φ'.codRestrict A.toSubring hA) _).trans
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S (RingHom.ker ψ) r)

end StableReduction

namespace Trait
open StableReduction
variable {k : Type} [Field k] (T : Trait k)

theorem exists_gauss : ∃ A : ValuationSubring (LaurentSeries T.K), ∀ w : LaurentSeries T.O,
    A.valuation (laurentMap (algebraMap T.O T.K) w) ≤ 1 ∧
      (A.valuation (laurentMap (algebraMap T.O T.K) w) < 1 ↔ laurentMap (T.special : T.O →+* k) w = 0) :=
  exists_valuation_centre _ _ (laurentMap_injective (IsFractionRing.injective T.O T.K))

def Value : Type := T.exists_gauss.choose.ValueGroup

instance instLinearOrderedCommGroupWithZeroValue : LinearOrderedCommGroupWithZero T.Value :=
  inferInstanceAs (LinearOrderedCommGroupWithZero T.exists_gauss.choose.ValueGroup)

def gauss : Valuation (LaurentSeries T.K) T.Value := T.exists_gauss.choose.valuation

def abs : Valuation T.K T.Value := T.gauss.comap C

theorem gauss_C (a : T.K) : T.gauss (C a) = T.abs a := rfl

theorem gauss_le_one (w : LaurentSeries T.O) : T.gauss (laurentMap (algebraMap T.O T.K) w) ≤ 1 :=
  (T.exists_gauss.choose_spec w).1

theorem gauss_lt_one_iff {w : LaurentSeries T.O} :
    T.gauss (laurentMap (algebraMap T.O T.K) w) < 1 ↔ laurentMap (T.special : T.O →+* k) w = 0 :=
  (T.exists_gauss.choose_spec w).2

theorem isUnit_iff_special {c : T.O} : IsUnit c ↔ T.special c ≠ 0 :=
  (isUnit_map_iff (T.special : T.O →+* k) c).symm.trans isUnit_iff_ne_zero

theorem abs_le_one (c : T.O) : T.abs (algebraMap T.O T.K c) ≤ 1 := by simpa [← gauss_C] using T.gauss_le_one (C c)

theorem abs_lt_one_iff {c : T.O} : T.abs (algebraMap T.O T.K c) < 1 ↔ T.special c = 0 := by
  simpa [← gauss_C] using T.gauss_lt_one_iff (w := C c)

theorem abs_eq_one {c : T.O} (h : T.special c ≠ 0) : T.abs (algebraMap T.O T.K c) = 1 :=
  (T.abs_le_one c).eq_of_not_lt (mt T.abs_lt_one_iff.1 h)

theorem abs_le_one_iff {a : T.K} : T.abs a ≤ 1 ↔ ∃ c : T.O, algebraMap T.O T.K c = a := by
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ => hc ▸ T.abs_le_one c⟩
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, map_zero _⟩
  obtain hc | ⟨c, hc⟩ := ValuationRing.isInteger_or_isInteger T.O a
  · exact hc
  obtain ⟨u, rfl⟩ := T.isUnit_iff_special.2 fun e => (T.abs_lt_one_iff (c := c).2 e).not_ge <| by
    rwa [hc, ← T.abs.val_le_one_iff ha]
  exact ⟨u⁻¹.1, by simp [hc]⟩

theorem abs_natCast {m : ℕ} (hm : m ≠ 0) : T.abs m = 1 := by
  simpa using T.abs_eq_one (c := m) (by simpa using (algebraMap k T.K).charZero.cast_injective.ne hm)

def Reduces (a : LaurentSeries T.K) (b : LaurentSeries k) : Prop :=
  T.gauss (a - laurentMap (algebraMap k T.K) b) < 1

def Specializes (a : LaurentSeries T.K) (b : LaurentSeries k) : Prop :=
  ∃ w, laurentMap (algebraMap T.O T.K) w = a ∧ laurentMap (T.special : T.O →+* k) w = b

variable {T} {a a' : LaurentSeries T.K} {b b' : LaurentSeries k}

theorem specializes_iff :
    T.Specializes a b ↔ ∀ l, ∃ c : T.O, algebraMap T.O T.K c = a.coeff l ∧ T.special c = b.coeff l := by
  classical
  refine ⟨fun ⟨w, h₁, h₂⟩ l => ⟨w.coeff l, h₁ ▸ rfl, h₂ ▸ rfl⟩, fun h => ?_⟩
  choose c h₁ h₂ using h
  exact ⟨⟨c, a.isPWO_support.mono fun l hl => by simpa [← h₁] using hl⟩, HahnSeries.ext (funext h₁),
    HahnSeries.ext (funext h₂)⟩

theorem specializes_single (l : ℤ) : T.Specializes (single l 1) (single l 1) := ⟨single l 1, by simp⟩

theorem specializes_laurentMap (b : LaurentSeries k) : T.Specializes (laurentMap (algebraMap k T.K) b) b :=
  specializes_iff.2 fun l => ⟨algebraMap k _ (b.coeff l), by simp [← IsScalarTower.algebraMap_apply]⟩

theorem specializes_C (c : T.O) : T.Specializes (C (algebraMap T.O T.K c)) (C (T.special c)) := ⟨C c, by simp⟩

namespace Specializes

theorem add (h : T.Specializes a b) (h' : T.Specializes a' b') : T.Specializes (a + a') (b + b') :=
  let ⟨w, h⟩ := h; let ⟨w', h'⟩ := h'; ⟨w + w', by simp [h, h']⟩

theorem sub (h : T.Specializes a b) (h' : T.Specializes a' b') : T.Specializes (a - a') (b - b') :=
  let ⟨w, h⟩ := h; let ⟨w', h'⟩ := h'; ⟨w - w', by simp [h, h']⟩

theorem pow (h : T.Specializes a b) (m : ℕ) : T.Specializes (a ^ m) (b ^ m) := let ⟨w, h⟩ := h; ⟨w ^ m, by simp [h]⟩

theorem mul (h : T.Specializes a b) (h' : T.Specializes a' b') : T.Specializes (a * a') (b * b') :=
  let ⟨w, h⟩ := h; let ⟨w', h'⟩ := h'; ⟨w * w', by simp [h, h']⟩

theorem coeff_eq_zero (h : T.Specializes a b) {l : ℤ} (hl : a.coeff l = 0) : b.coeff l = 0 := by
  obtain ⟨w, rfl, rfl⟩ := h
  simp_all

theorem valuation_le (h : T.Specializes a b) : Valued.v b ≤ Valued.v a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [show b = 0 from HahnSeries.ext (funext fun _ => h.coeff_eq_zero rfl)]
  have e := exp_log ((Valued.v (R := LaurentSeries T.K)).ne_zero_iff.2 ha)
  rw [← e, valuation_le_exp_iff]
  exact fun l hl => h.coeff_eq_zero (valuation_le_exp_iff.1 e.ge l hl)

theorem inv (h : T.Specializes a b) (hv : Valued.v a ≤ Valued.v b) : T.Specializes a⁻¹ b⁻¹ := by
  obtain ⟨w, rfl, rfl⟩ := h
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨0, by simp⟩
  obtain ⟨u, rfl⟩ : IsUnit w := HahnSeries.isUnit_iff.2 <| T.isUnit_iff_special.2 fun e => by
    have := valuation_le_exp_iff.1 (hv.trans ((valuation_le_exp_iff (m := -w.order - 1)).2 fun l hl => ?_))
      w.order (by omega)
    · simp [hw] at this
    rcases (show l = w.order ∨ l < w.order by omega) with rfl | hl
    · rwa [leadingCoeff_eq] at e
    · simp [coeff_eq_zero_of_lt_order hl]
  exact ⟨u⁻¹.1, by simp⟩

theorem gauss_le (h : T.Specializes a b) : T.gauss a ≤ 1 := let ⟨w, h, _⟩ := h; h ▸ T.gauss_le_one w

theorem gauss_lt_iff (h : T.Specializes a b) : T.gauss a < 1 ↔ b = 0 :=
  let ⟨_, h, h'⟩ := h; h ▸ h' ▸ T.gauss_lt_one_iff

theorem reduces (h : T.Specializes a b) : T.Reduces a b :=
  (h.sub (specializes_laurentMap b)).gauss_lt_iff.2 (sub_self b)

end Specializes

namespace Reduces

theorem add (h : T.Reduces a b) (h' : T.Reduces a' b') : T.Reduces (a + a') (b + b') := by
  simpa only [Reduces, map_add, add_sub_add_comm] using T.gauss.map_add_lt h h'

theorem neg (h : T.Reduces a b) : T.Reduces (-a) (-b) := by
  rwa [Reduces, map_neg, neg_sub_neg, Valuation.map_sub_swap]

theorem sub (h : T.Reduces a b) (h' : T.Reduces a' b') : T.Reduces (a - a') (b - b') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {ι : Type} {s : Finset ι} {a : ι → LaurentSeries T.K} {b : ι → LaurentSeries k}
    (h : ∀ i ∈ s, T.Reduces (a i) (b i)) : T.Reduces (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  simpa [Reduces] using T.gauss.map_sum_lt one_ne_zero h

theorem gauss_le (h : T.Reduces a b) : T.gauss a ≤ 1 := by
  simpa using T.gauss.map_add_le (le_of_lt h) (specializes_laurentMap b).gauss_le

theorem gauss_lt_iff (h : T.Reduces a b) : T.gauss a < 1 ↔ b = 0 :=
  ⟨fun ha => (specializes_laurentMap (T := T) b).gauss_lt_iff.1 (by simpa using T.gauss.map_sub_lt ha h),
    fun hb => by simpa [Reduces, hb] using h⟩

theorem gauss_eq (h : T.Reduces a b) (hb : b ≠ 0) : T.gauss a = 1 :=
  h.gauss_le.eq_of_not_lt (mt h.gauss_lt_iff.1 hb)

theorem mul (h : T.Reduces a b) (h' : T.Reduces a' b') : T.Reduces (a * a') (b * b') := by
  rw [Reduces, map_mul, show ∀ b b', a * a' - b * b' = a * (a' - b') + b' * (a - b) by intros; ring]
  refine T.gauss.map_add_lt ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' h.gauss_le).trans_lt h',
    (mul_le_of_le_one_left' (specializes_laurentMap b').gauss_le).trans_lt h]

theorem inv (h : T.Reduces a b) (hb : b ≠ 0) : T.Reduces a⁻¹ b⁻¹ := by
  rwa [Reduces, map_inv₀, inv_sub_inv (fun e => by simpa [e] using h.gauss_eq hb) ((map_ne_zero _).2 hb), map_div₀,
    map_mul, h.gauss_eq hb, (specializes_laurentMap b).reduces.gauss_eq hb, mul_one, div_one, Valuation.map_sub_swap]

theorem unique (h : T.Reduces a b) (h' : T.Reduces a b') : b = b' :=
  sub_eq_zero.1 ((h.sub h').gauss_lt_iff.1 (by simp))

end Reduces

theorem specializes_of_taylor {F E : Type} [CommRing F] [Algebra T.K F] [CommRing E] [Algebra k E]
    {v : Valuation F ℤᵐ⁰} {w : Valuation E ℤᵐ⁰} {φ : F →+* LaurentSeries T.K} {ψ : E →+* LaurentSeries k}
    (hφ : IsExpansion v φ) (hψ : IsExpansion w ψ) {x : F} {x₀ : E} (hx : φ x = single (-1) 1)
    (hx₀ : ψ x₀ = single (-1) 1) (R : F → E → Prop)
    (h : ∀ f f₀, R f f₀ → v f ≤ 1 ∧ w f₀ ≤ 1 ∧ ∃ c : T.O,
      R ((f - algebraMap T.K F (algebraMap T.O T.K c)) * x) ((f₀ - algebraMap k E (T.special c)) * x₀))
    {f : F} {f₀ : E} (hf : R f f₀) : T.Specializes (φ f) (ψ f₀) := by
  refine specializes_iff.2 fun l => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt l
  induction m generalizing l f f₀ with
  | zero =>
    obtain ⟨h₁, h₂, -⟩ := h f f₀ hf
    exact ⟨0, by simp [(hφ.le_exp_iff (m := 0)).1 h₁ l hm, (hψ.le_exp_iff (m := 0)).1 h₂ l hm]⟩
  | succ m ih =>
    obtain ⟨-, -, c, hc⟩ := h f f₀ hf
    obtain ⟨d, h₁, h₂⟩ := ih hc (l + -1) (by omega)
    simp only [map_mul, hx, hx₀, coeff_mul_single_add] at h₁ h₂
    refine ⟨d + if l = 0 then c else 0, ?_⟩
    split_ifs with e <;> simp [h₁, h₂, e, hφ.map_algebraMap, hψ.map_algebraMap]

theorem Specializes.change {F E : Type} [CommRing F] [Algebra T.K F] [CommRing E] [Algebra k E]
    {v : Valuation F ℤᵐ⁰} {w : Valuation E ℤᵐ⁰} {φ φ' : F →+* LaurentSeries T.K} {ψ ψ' : E →+* LaurentSeries k}
    (hφ : IsExpansion v φ) (hφ' : IsExpansion v φ') (hψ : IsExpansion w ψ) (hψ' : IsExpansion w ψ')
    {x f : F} {x₀ f₀ : E} (hx : φ' x = single (-1) 1) (hx₀ : ψ' x₀ = single (-1) 1)
    (hu : IsUnit x) (hu₀ : IsUnit x₀) (h : T.Specializes (φ x) (ψ x₀)) (hf : T.Specializes (φ f) (ψ f₀)) :
    T.Specializes (φ' f) (ψ' f₀) := by
  have vx : v x = exp 1 := hφ'.valuation_eq_exp_one hx
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨x₀, rfl⟩ := hu₀
  obtain ⟨m, hm⟩ : ∃ m : ℕ, v f ≤ exp (m : ℤ) := ⟨_, le_exp_of_log_le (Int.self_le_toNat _)⟩
  have hi := h.inv (by rw [hφ.valuation_eq, hψ.valuation_eq, vx, hψ'.valuation_eq_exp_one hx₀])
  have := specializes_of_taylor hφ' hψ' hx hx₀ (fun f f₀ => T.Specializes (φ f) (ψ f₀) ∧ v f ≤ 1) ?_
    (f := f * x⁻¹.1 ^ m) (f₀ := f₀ * x₀⁻¹.1 ^ m) ⟨by simpa using hf.mul (hi.pow m), ?_⟩
  · have := this.mul ((hx ▸ hx₀ ▸ specializes_single (T := T) (-1)).pow m)
    simpa only [← map_pow, ← map_mul, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one] using this
  · rintro f f₀ ⟨hs, hv⟩
    obtain ⟨c, hc, -⟩ := specializes_iff.1 hs 0
    refine ⟨hv, le_trans (hφ.valuation_eq f ▸ hψ.valuation_eq f₀ ▸ hs.valuation_le) hv, c, ?_, ?_⟩
    · simpa only [map_mul, map_sub, hφ.map_algebraMap, hψ.map_algebraMap] using (hs.sub (specializes_C c)).mul h
    · rw [map_mul, hc]
      exact (mul_le_mul' (hφ.sub_coeff_le hv) vx.le).trans (exp_add _ _).ge
  · simpa [vx, ← exp_nsmul] using mul_inv_le_one_of_le₀ hm zero_le

end Trait
end MainClauses.AnabelianReciprocity.Forms.Moduli
