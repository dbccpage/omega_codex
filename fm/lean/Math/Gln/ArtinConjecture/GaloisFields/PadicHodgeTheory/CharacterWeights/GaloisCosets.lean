import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamInvariants.Idempotents
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
namespace ArtinGaloisProofs.CharacterWeightGaloisCosets
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem apply_root_eq_pow_of_over {f : ℕ} (R : ArtinGaloisProofs.WeightLogAdditivity.RootOfUnityInTilt p f) {s : Γ p} {τ : ZMod f} (h : Over f s τ) :
    s R.ω = R.ω ^ p ^ τ.val := h _ R.ω_pow

theorem zmod_eq_of_pow {f : ℕ} (f0 : 0 < f) (R : ArtinGaloisProofs.WeightLogAdditivity.RootOfUnityInTilt p f) (a b : ZMod f)
    (h : R.ω ^ p ^ a.val = R.ω ^ p ^ b.val) : a = b := by
  have : NeZero f := ⟨f0.ne'⟩
  have key : R.ω ^ p ^ (a.val + (f - b.val)) = R.ω := by
    rw [pow_add, pow_mul, h, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (ZMod.val_lt _).le, R.ω_pow]
  have k1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 ((R.mod' f0 _).1 key)
  rw [Nat.cast_add, Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, Nat.cast_zero] at k1
  linear_combination k1

theorem over_uniq {f : ℕ} (f0 : 0 < f) {s : Γ p} {τ τ' : ZMod f} (h : Over f s τ) (h' : Over f s τ') : τ = τ' := by
  obtain ⟨R⟩ := ArtinGaloisProofs.WeightLogAdditivity.nonempty_rootOfUnityInTilt (p := p) f0
  exact zmod_eq_of_pow f0 R _ _ ((apply_root_eq_pow_of_over R h).symm.trans (apply_root_eq_pow_of_over R h'))

theorem over_ex {f : ℕ} (f0 : 0 < f) (τ : ZMod f) : ∃ s : Γ p, Over f s τ := by
  obtain ⟨R⟩ := ArtinGaloisProofs.WeightLogAdditivity.nonempty_rootOfUnityInTilt (p := p) f0
  obtain ⟨d, -, sd, hd⟩ := ArtinGaloisProofs.WeightLogAdditivity.ex_deg R f0
  obtain ⟨g, rfl⟩ := sd τ
  refine ⟨g, fun x hx => ?_⟩
  by_cases x0 : x = 0
  · subst x0
    simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have hN : x ^ R.N = 1 := by
    have e : x ^ (R.N + 1) = x := by rw [R.hN]; exact hx
    rw [pow_succ] at e
    exact (mul_eq_right₀ x0).1 e
  have : NeZero R.N := ⟨R.N0.ne'⟩
  obtain ⟨i, -, rfl⟩ := R.prim.eq_pow_of_pow_eq_one hN
  rw [map_pow, hd g, ← pow_mul, ← pow_mul, mul_comm]

theorem over_mul_zero {f : ℕ} {s g : Γ p} {τ : ZMod f} (hs : Over f s τ) (hg : Over f g 0) : Over f (s * g) τ :=
  fun x hx => by
    have := hg x hx
    simp only [ZMod.val_zero, pow_zero, pow_one] at this
    show s (g x) = _
    rw [this, hs x hx]

end
end ArtinGaloisProofs.CharacterWeightGaloisCosets
