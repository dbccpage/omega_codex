import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PadicKummerCharacter

variable {R T : Type} [CommRing R] [Field T] [Algebra R T] {l : ℕ} [Fact l.Prime]

omit [Fact l.Prime] in
theorem root_pow (r : ℕ → T) (hrs : ∀ m, r (m + 1) ^ l = r m) (m : ℕ) :
    r m ^ (l ^ m) = r 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_comm, pow_mul, hrs, ih]

omit [Fact l.Prime] in
theorem fix_of_range (σ : T ≃ₐ[R] T) {y : T} (hy : ∃ c : R, algebraMap R T c = y) : σ y = y := by
  obtain ⟨c, rfl⟩ := hy
  exact σ.commutes c

theorem ex_pow (ζ : ℕ → T) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (l ^ m)) (r : ℕ → T)
    (hr0 : ∀ m, r m ≠ 0) (hrs : ∀ m, r (m + 1) ^ l = r m)
    (hrR : ∃ c : R, algebraMap R T c = r 0) (σ : T ≃ₐ[R] T) (m : ℕ) :
    ∃ i : ℕ, σ (r m) = ζ m ^ i * r m := by
  have h1 : (σ (r m) / r m) ^ (l ^ m) = 1 := by
    rw [div_pow, ← map_pow, root_pow r hrs, fix_of_range σ hrR,
      div_self (by rw [← root_pow r hrs m]; exact pow_ne_zero _ (hr0 m))]
  obtain ⟨i, -, hi⟩ := (hζ m).eq_pow_of_pow_eq_one h1
  exact ⟨i, by rw [hi, div_mul_cancel₀ _ (hr0 m)]⟩

theorem uniq_pow (ζ : ℕ → T) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (l ^ m)) (r : ℕ → T)
    (hr0 : ∀ m, r m ≠ 0) (m i j : ℕ) (h : ζ m ^ i * r m = ζ m ^ j * r m) :
    (i : ZMod (l ^ m)) = (j : ZMod (l ^ m)) := by
  have h' : ζ m ^ i = ζ m ^ j := mul_right_cancel₀ (hr0 m) h
  have hz : ζ m ≠ 0 := (hζ m).ne_zero (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
  have h2 : ζ m ^ ((j : ℤ) - (i : ℤ)) = 1 := by
    rw [zpow_sub₀ hz, zpow_natCast, zpow_natCast, h', div_self (pow_ne_zero _ hz)]
  rw [(hζ m).zpow_eq_one_iff_dvd] at h2
  rw [← Int.cast_natCast (R := ZMod (l ^ m)) i, ← Int.cast_natCast (R := ZMod (l ^ m)) j,
    ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact_mod_cast h2


omit [Fact l.Prime] in
theorem pow_val (ζ : T) (m : ℕ) (hζ : IsPrimitiveRoot ζ (l ^ m)) (n : ℕ) :
    ζ ^ ((n : ZMod (l ^ m)).val) = ζ ^ n := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div n (l ^ m), pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

def kx (ζ r : ℕ → T) (m : ℕ) (σ : T ≃ₐ[R] T) : ZMod (l ^ m) := by
  classical
  exact if h : ∃ i : ℕ, σ (r m) = ζ m ^ i * r m then ((Classical.choose h : ℕ) : ZMod (l ^ m))
    else 0

theorem kummerExponent_eq_of_apply_eq (ζ : ℕ → T) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (l ^ m)) (r : ℕ → T)
    (hr0 : ∀ m, r m ≠ 0) (σ : T ≃ₐ[R] T) (m n : ℕ) (h : σ (r m) = ζ m ^ n * r m) :
    kx (l := l) ζ r m σ = (n : ZMod (l ^ m)) := by
  have he : ∃ i : ℕ, σ (r m) = ζ m ^ i * r m := ⟨n, h⟩
  simp only [kx, dif_pos he]
  exact uniq_pow ζ hζ r hr0 m _ _ ((Classical.choose_spec he).symm.trans h)

theorem apply_eq_pow_kummerExponent_mul (ζ : ℕ → T) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (l ^ m)) (r : ℕ → T)
    (hr0 : ∀ m, r m ≠ 0) (hrs : ∀ m, r (m + 1) ^ l = r m)
    (hrR : ∃ c : R, algebraMap R T c = r 0) (σ : T ≃ₐ[R] T) (m : ℕ) :
    σ (r m) = ζ m ^ (kx (l := l) ζ r m σ).val * r m := by
  obtain ⟨i, hi⟩ := ex_pow ζ hζ r hr0 hrs hrR σ m
  rw [kummerExponent_eq_of_apply_eq ζ hζ r hr0 σ m i hi, pow_val _ m (hζ m), hi]

theorem kummerCharacterLevel_compat (ζ : ℕ → T) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (l ^ m))
    (hζs : ∀ m, ζ (m + 1) ^ l = ζ m) (r : ℕ → T)
    (hr0 : ∀ m, r m ≠ 0) (hrs : ∀ m, r (m + 1) ^ l = r m)
    (hrR : ∃ c : R, algebraMap R T c = r 0) (σ : T ≃ₐ[R] T) (m : ℕ) :
    kx (l := l) ζ r m σ = ((kx (l := l) ζ r (m + 1) σ).val : ZMod (l ^ m)) := by
  apply kummerExponent_eq_of_apply_eq ζ hζ r hr0 σ m
  have h := apply_eq_pow_kummerExponent_mul ζ hζ r hr0 hrs hrR σ (m + 1)
  rw [← hrs m, map_pow, h, mul_pow, ← pow_mul, mul_comm _ l, pow_mul, hζs]

theorem kummerCharacterLevel_pow_dvd (ζ : ℕ → T) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (l ^ m))
    (hζs : ∀ m, ζ (m + 1) ^ l = ζ m) (r : ℕ → T)
    (hr0 : ∀ m, r m ≠ 0) (hrs : ∀ m, r (m + 1) ^ l = r m)
    (hrR : ∃ c : R, algebraMap R T c = r 0) (σ : T ≃ₐ[R] T) (m : ℕ) :
    (l : ℤ) ^ m ∣ (((kx (l := l) ζ r (m + 1) σ).val : ℕ) : ℤ) - (((kx (l := l) ζ r m σ).val : ℕ) : ℤ) := by
  have h := kummerCharacterLevel_compat ζ hζ hζs r hr0 hrs hrR σ m
  have h2 : ((((kx (l := l) ζ r m σ).val : ℕ) : ℤ) : ZMod (l ^ m)) =
      ((((kx (l := l) ζ r (m + 1) σ).val : ℕ) : ℤ) : ZMod (l ^ m)) := by
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
  exact_mod_cast h2

theorem kummerCharacterLevel_mul (ζ : ℕ → T) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (l ^ m))
    (hζR : ∀ m, ∃ c : R, algebraMap R T c = ζ m) (r : ℕ → T)
    (hr0 : ∀ m, r m ≠ 0) (hrs : ∀ m, r (m + 1) ^ l = r m)
    (hrR : ∃ c : R, algebraMap R T c = r 0) (σ τ : T ≃ₐ[R] T) (m : ℕ) :
    kx (l := l) ζ r m (σ * τ) = kx (l := l) ζ r m σ + kx (l := l) ζ r m τ := by
  have h : (σ * τ) (r m) =
      ζ m ^ ((kx (l := l) ζ r m σ).val + (kx (l := l) ζ r m τ).val) * r m := by
    rw [AlgEquiv.mul_apply, apply_eq_pow_kummerExponent_mul ζ hζ r hr0 hrs hrR τ m, map_mul, map_pow,
      fix_of_range σ (hζR m), apply_eq_pow_kummerExponent_mul ζ hζ r hr0 hrs hrR σ m, pow_add]
    ring
  rw [kummerExponent_eq_of_apply_eq ζ hζ r hr0 _ m _ h]
  push_cast
  simp only [ZMod.natCast_zmod_val]

theorem kummerCharacterLevel_one (ζ : ℕ → T) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (l ^ m)) (r : ℕ → T)
    (hr0 : ∀ m, r m ≠ 0) (m : ℕ) : kx (l := l) ζ r m (1 : T ≃ₐ[R] T) = 0 := by
  have h : (1 : T ≃ₐ[R] T) (r m) = ζ m ^ 0 * r m := by simp
  rw [kummerExponent_eq_of_apply_eq ζ hζ r hr0 _ m 0 h, Nat.cast_zero]

def padicKummerCharacter₂ (ζ r : ℕ → T) (σ : T ≃ₐ[R] T) : ℤ_[l] := by
  classical
  exact if h : ∀ m, (l : ℤ) ^ m ∣ (((kx (l := l) ζ r (m + 1) σ).val : ℕ) : ℤ) -
      (((kx (l := l) ζ r m σ).val : ℕ) : ℤ) then
    PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub
      (fun m => (((kx (l := l) ζ r m σ).val : ℕ) : ℤ)) l h)
  else 0

theorem toZModPow_kummerCharacter (ζ : ℕ → T) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (l ^ m))
    (hζs : ∀ m, ζ (m + 1) ^ l = ζ m) (r : ℕ → T)
    (hr0 : ∀ m, r m ≠ 0) (hrs : ∀ m, r (m + 1) ^ l = r m)
    (hrR : ∃ c : R, algebraMap R T c = r 0) (σ : T ≃ₐ[R] T) (m : ℕ) :
    PadicInt.toZModPow m (padicKummerCharacter₂ (l := l) ζ r σ) = kx (l := l) ζ r m σ := by
  have hd := kummerCharacterLevel_pow_dvd ζ hζ hζs r hr0 hrs hrR σ
  simp only [padicKummerCharacter₂, dif_pos hd]
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ hd]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

def kummerCharHom (ζ : ℕ → T) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (l ^ m))
    (hζs : ∀ m, ζ (m + 1) ^ l = ζ m) (hζR : ∀ m, ∃ c : R, algebraMap R T c = ζ m) (r : ℕ → T)
    (hr0 : ∀ m, r m ≠ 0) (hrs : ∀ m, r (m + 1) ^ l = r m)
    (hrR : ∃ c : R, algebraMap R T c = r 0) : (T ≃ₐ[R] T) →* Multiplicative ℤ_[l] where
  toFun σ := Multiplicative.ofAdd (padicKummerCharacter₂ (l := l) ζ r σ)
  map_one' := by
    apply congrArg Multiplicative.ofAdd
    apply PadicInt.ext_of_toZModPow.mp
    intro m
    rw [toZModPow_kummerCharacter ζ hζ hζs r hr0 hrs hrR, kummerCharacterLevel_one ζ hζ r hr0, map_zero]
  map_mul' σ τ := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd (padicKummerCharacter₂ ζ r σ + padicKummerCharacter₂ ζ r τ)
    apply congrArg Multiplicative.ofAdd
    apply PadicInt.ext_of_toZModPow.mp
    intro m
    rw [map_add, toZModPow_kummerCharacter ζ hζ hζs r hr0 hrs hrR, toZModPow_kummerCharacter ζ hζ hζs r hr0 hrs hrR,
      toZModPow_kummerCharacter ζ hζ hζs r hr0 hrs hrR, kummerCharacterLevel_mul ζ hζ hζR r hr0 hrs hrR]

theorem kummerCharHom_apply (ζ : ℕ → T) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (l ^ m))
    (hζs : ∀ m, ζ (m + 1) ^ l = ζ m) (hζR : ∀ m, ∃ c : R, algebraMap R T c = ζ m) (r : ℕ → T)
    (hr0 : ∀ m, r m ≠ 0) (hrs : ∀ m, r (m + 1) ^ l = r m)
    (hrR : ∃ c : R, algebraMap R T c = r 0) (σ : T ≃ₐ[R] T) :
    Multiplicative.toAdd (kummerCharHom ζ hζ hζs hζR r hr0 hrs hrR σ) = padicKummerCharacter₂ (l := l) ζ r σ := rfl

theorem kummerCharHom_spec (ζ : ℕ → T) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (l ^ m))
    (hζs : ∀ m, ζ (m + 1) ^ l = ζ m) (hζR : ∀ m, ∃ c : R, algebraMap R T c = ζ m) (r : ℕ → T)
    (hr0 : ∀ m, r m ≠ 0) (hrs : ∀ m, r (m + 1) ^ l = r m)
    (hrR : ∃ c : R, algebraMap R T c = r 0) (σ : T ≃ₐ[R] T) (m : ℕ) :
    σ (r m) = ζ m ^ (PadicInt.toZModPow m
      (Multiplicative.toAdd (kummerCharHom ζ hζ hζs hζR r hr0 hrs hrR σ))).val * r m := by
  rw [kummerCharHom_apply, toZModPow_kummerCharacter ζ hζ hζs r hr0 hrs hrR]
  exact apply_eq_pow_kummerExponent_mul ζ hζ r hr0 hrs hrR σ m

theorem kummerCharHom_eq (ζ : ℕ → T) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (l ^ m))
    (hζs : ∀ m, ζ (m + 1) ^ l = ζ m) (hζR : ∀ m, ∃ c : R, algebraMap R T c = ζ m) (r : ℕ → T)
    (hr0 : ∀ m, r m ≠ 0) (hrs : ∀ m, r (m + 1) ^ l = r m)
    (hrR : ∃ c : R, algebraMap R T c = r 0) (σ : T ≃ₐ[R] T) (m n : ℕ)
    (h : σ (r m) = ζ m ^ n * r m) :
    PadicInt.toZModPow m (Multiplicative.toAdd (kummerCharHom ζ hζ hζs hζR r hr0 hrs hrR σ)) = n := by
  rw [kummerCharHom_apply, toZModPow_kummerCharacter ζ hζ hζs r hr0 hrs hrR]
  exact kummerExponent_eq_of_apply_eq ζ hζ r hr0 σ m n h

end PadicKummerCharacter
end G
end PadicSections
