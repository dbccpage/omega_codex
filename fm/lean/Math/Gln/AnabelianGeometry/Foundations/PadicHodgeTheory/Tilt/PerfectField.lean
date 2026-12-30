import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.Divisibility
noncomputable section
open Classical
namespace PadicSections.G.TiltConstruction
variable {C : Type} [NormedField C] [IsUltrametricDist C] {l : ℕ} [Fact l.Prime]
  [Fact ¬ IsUnit (l : ball C)] [IsAdicComplete (Ideal.span {(l : ball C)}) (ball C)]

instance preTilt_ball_isDomain : IsDomain (PreTilt (ball C) l) := preTilt_isDomain

abbrev TiltField₂ (C : Type) [NormedField C] [IsUltrametricDist C] (l : ℕ) [Fact l.Prime]
  [Fact ¬ IsUnit (l : ball C)] [IsAdicComplete (Ideal.span {(l : ball C)}) (ball C)] :=
  FractionRing (PreTilt (ball C) l)

def ut' (a : PreTilt (ball C) l) : C := ((PreTilt.untilt a : ball C) : C)

theorem ut'_mul (a b : PreTilt (ball C) l) : ut' (a * b) = ut' a * ut' b := by
  simp [ut', map_mul]

theorem ut'_ne_zero {a : PreTilt (ball C) l} (ha : a ≠ 0) : ut' a ≠ 0 := fun h =>
  untilt_ne_zero ha (Subtype.ext h)

theorem ut'_zero : ut' (0 : PreTilt (ball C) l) = 0 := by
  simp [ut', (untilt_eq_zero_iff (C := C) (l := l) (x := 0)).2 rfl]

theorem ex_div (x : TiltField₂ C l) : ∃ a b : PreTilt (ball C) l, b ≠ 0 ∧
    x = algebraMap _ (TiltField₂ C l) a / algebraMap _ (TiltField₂ C l) b := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := PreTilt (ball C) l) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

def auxiliaryTransform (x : TiltField₂ C l) : C := ut' (ex_div x).choose / ut' (ex_div x).choose_spec.choose

theorem am_inj : Function.Injective (algebraMap (PreTilt (ball C) l) (TiltField₂ C l)) :=
  IsFractionRing.injective _ _

theorem shf_eq_div {x : TiltField₂ C l} {a b : PreTilt (ball C) l} (hb : b ≠ 0)
    (h : x = algebraMap _ (TiltField₂ C l) a / algebraMap _ (TiltField₂ C l) b) : auxiliaryTransform x = ut' a / ut' b := by
  obtain ⟨hb', h'⟩ := (ex_div x).choose_spec.choose_spec
  set a' := (ex_div x).choose
  set b' := (ex_div x).choose_spec.choose
  change ut' a' / ut' b' = _
  have hb0 : algebraMap _ (TiltField₂ C l) b ≠ 0 := fun h0 => hb (am_inj (h0.trans (map_zero _).symm))
  have hb0' : algebraMap _ (TiltField₂ C l) b' ≠ 0 := fun h0 => hb' (am_inj (h0.trans (map_zero _).symm))
  have e : a' * b = a * b' := by
    apply am_inj
    rw [map_mul, map_mul]
    rw [h'] at h
    field_simp at h
    linear_combination h
  rw [div_eq_div_iff (ut'_ne_zero hb') (ut'_ne_zero hb), ← ut'_mul, ← ut'_mul, e]

theorem shf_algebraMap (a : PreTilt (ball C) l) : auxiliaryTransform (algebraMap _ (TiltField₂ C l) a) = ut' a := by
  rw [shf_eq_div (a := a) (b := 1) one_ne_zero (by rw [map_one, div_one])]
  simp [ut']

def sh : TiltField₂ C l →*₀ C where
  toFun := auxiliaryTransform
  map_zero' := by rw [← map_zero (algebraMap (PreTilt (ball C) l) (TiltField₂ C l)), shf_algebraMap, ut'_zero]
  map_one' := by rw [← map_one (algebraMap (PreTilt (ball C) l) (TiltField₂ C l)), shf_algebraMap]; simp [ut']
  map_mul' x y := by
    obtain ⟨a, b, hb, rfl⟩ := ex_div x
    obtain ⟨c, d, hd, rfl⟩ := ex_div y
    rw [shf_eq_div hb rfl, shf_eq_div hd rfl, shf_eq_div (a := a * c) (b := b * d) (mul_ne_zero hb hd) (by rw [map_mul, map_mul]; ring),
      ut'_mul, ut'_mul]
    ring

theorem sh_div {a b : PreTilt (ball C) l} (hb : b ≠ 0) :
    sh (algebraMap _ (TiltField₂ C l) a / algebraMap _ (TiltField₂ C l) b) = ut' a / ut' b := shf_eq_div hb rfl

theorem sh_am (a : PreTilt (ball C) l) : sh (algebraMap _ (TiltField₂ C l) a) = ut' a := shf_algebraMap a

theorem am_ne_zero {b : PreTilt (ball C) l} (hb : b ≠ 0) : algebraMap _ (TiltField₂ C l) b ≠ 0 :=
  fun h0 => hb (am_inj (h0.trans (map_zero _).symm))

def TiltValuationSubring : ValuationSubring (TiltField₂ C l) where
  toSubring := (algebraMap (PreTilt (ball C) l) (TiltField₂ C l)).range
  mem_or_inv_mem' x := by
    obtain ⟨a, b, hb, rfl⟩ := ex_div x
    rcases le_total ‖ut' a‖ ‖ut' b‖ with h | h
    · obtain ⟨q, rfl⟩ := preTilt_dvd_of_norm_untilt_le hb h
      exact Or.inl ⟨q, by rw [map_mul, mul_div_cancel_left₀ _ (am_ne_zero hb)]⟩
    · by_cases ha : a = 0
      · exact Or.inl ⟨0, by rw [ha]; simp⟩
      · obtain ⟨q, rfl⟩ := preTilt_dvd_of_norm_untilt_le ha h
        exact Or.inr ⟨q, by rw [inv_div, map_mul, mul_div_cancel_left₀ _ (am_ne_zero ha)]⟩

theorem mem_Ov_iff_norm_le_one (x : TiltField₂ C l) : x ∈ (TiltValuationSubring : ValuationSubring (TiltField₂ C l)) ↔ ‖sh x‖ ≤ 1 := by
  constructor
  · rintro ⟨r, rfl⟩
    rw [sh_am]; exact ball_norm _
  · intro h
    obtain ⟨a, b, hb, rfl⟩ := ex_div x
    rw [sh_div hb, norm_div, div_le_one (norm_pos_iff.2 (ut'_ne_zero hb))] at h
    obtain ⟨q, rfl⟩ := preTilt_dvd_of_norm_untilt_le hb h
    exact ⟨q, by rw [map_mul, mul_div_cancel_left₀ _ (am_ne_zero hb)]⟩

def preTiltEquivRange : PreTilt (ball C) l ≃+* (algebraMap (PreTilt (ball C) l) (TiltField₂ C l)).range :=
  RingEquiv.ofBijective (algebraMap (PreTilt (ball C) l) (TiltField₂ C l)).rangeRestrict
    ⟨fun _ _ h => am_inj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

def phi : (TiltValuationSubring : ValuationSubring (TiltField₂ C l)) →+* PreTilt (ball C) l := (preTiltEquivRange (C := C) (l := l)).symm.toRingHom

theorem am_phi (a : (TiltValuationSubring : ValuationSubring (TiltField₂ C l))) : algebraMap _ (TiltField₂ C l) (phi a) = (a : TiltField₂ C l) := by
  have := congrArg Subtype.val ((preTiltEquivRange (C := C) (l := l)).apply_symm_apply a)
  exact this

def th : WittVector l (TiltValuationSubring : ValuationSubring (TiltField₂ C l)) →+* C :=
  (ball C).subtype.comp ((WittVector.fontaineTheta (ball C) l).comp (WittVector.map phi))

theorem th_teich (a : (TiltValuationSubring : ValuationSubring (TiltField₂ C l))) : th (WittVector.teichmuller l a) = sh (a : TiltField₂ C l) := by
  rw [← am_phi a, sh_am]
  simp [th, WittVector.map_teichmuller, WittVector.fontaineTheta_teichmuller, ut']

theorem th_norm (w : WittVector l (TiltValuationSubring : ValuationSubring (TiltField₂ C l))) : ‖th w‖ ≤ 1 := ball_norm _

instance tiltField_charP : CharP (TiltField₂ C l) l := charP_of_injective_algebraMap am_inj l

theorem perf : Function.Bijective fun a : TiltField₂ C l => a ^ l := by
  refine ⟨fun x y h => frobenius_inj (TiltField₂ C l) l (by simpa [frobenius_def] using h), fun x => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := ex_div x
  refine ⟨algebraMap _ (TiltField₂ C l) (rt 1 a) / algebraMap _ (TiltField₂ C l) (rt 1 b), ?_⟩
  simp only [div_pow, ← map_pow, preTiltRoot_succ_pow 0]
  rfl

end PadicSections.G.TiltConstruction
