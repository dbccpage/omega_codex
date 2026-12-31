import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KummerRootPowerFixed
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem rootPow (r : ℕ → PadicAlgCl p) (hr : ∀ n, r (n + 1) ^ p = r n) : ∀ n, r n ^ p ^ n = r 0
  | 0 => by simp
  | n + 1 => by rw [pow_succ', pow_mul, hr n, rootPow r hr n]

theorem toZModPow_pow_eq_one (e : ℤ_[p]) (he : (p : ℤ_[p]) ∣ e - 1) (n : ℕ) :
    PadicInt.toZModPow n (e ^ p ^ n) = 1 := by
  have h := dvd_sub_pow_of_dvd_sub he n
  rw [one_pow] at h
  have h2 : (p : ℤ_[p]) ^ n ∣ e ^ p ^ n - 1 := (pow_dvd_pow _ (Nat.le_succ n)).trans h
  have h3 : e ^ p ^ n - 1 ∈ RingHom.ker (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)) := by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact h2
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h3
  exact h3

theorem fix_root (τ : PadicAbsoluteGaloisGroup₂ p) (n : ℕ) (hτ : PadicInt.toZModPow n (epsL τ : ℤ_[p]) = 1)
    (η : PadicAlgCl p) (hη : η ^ p ^ n = 1) : τ η = η := by
  have h := cyclotomicCharacter.spec (L := PadicAlgCl p) p (n := n)
    (MulSemiringAction.toRingAut (PadicAbsoluteGaloisGroup₂ p) (PadicAlgCl p) τ) η hη
  have h' : τ η = η ^ (PadicInt.toZModPow n (epsL τ : ℤ_[p])).val := h
  rw [hτ, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hη, pow_one] at h'
  exact h'

theorem powFix (L : PField p) (hmu : ∀ s ∈ L.fixingSubgroup, (p : ℤ_[p]) ∣ epsL s - 1)
    (r : ℕ → PadicAlgCl p) (hr0 : r 0 ∈ L) (hr : ∀ n, r (n + 1) ^ p = r n)
    (g : PadicAbsoluteGaloisGroup₂ p) (hg : g ∈ L.fixingSubgroup) (n : ℕ) : (g ^ p ^ (2 * n)) (r n) = r n := by
  have hx : r n ^ p ^ n = r 0 := rootPow r hr n
  have hg2 : g ^ p ^ (2 * n) = (g ^ p ^ n) ^ p ^ n := by rw [← pow_mul, ← pow_add, two_mul]
  have hmem : g ^ p ^ n ∈ L.fixingSubgroup := Subgroup.pow_mem _ hg _
  have heps : PadicInt.toZModPow n (epsL (g ^ p ^ n) : ℤ_[p]) = 1 := by
    rw [map_pow, Units.val_pow_eq_pow_val]; exact toZModPow_pow_eq_one _ (hmu g hg) n
  rw [hg2]
  generalize g ^ p ^ n = τ at hmem heps
  have hfix0 : τ (r 0) = r 0 := (IntermediateField.mem_fixingSubgroup_iff L τ).1 hmem _ hr0
  by_cases h0 : r n = 0
  · rw [h0, map_zero]
  have h00 : r 0 ≠ 0 := hx ▸ pow_ne_zero _ h0
  obtain ⟨η, hηdef⟩ : ∃ η, η = τ (r n) / r n := ⟨_, rfl⟩
  have hτx : τ (r n) = η * r n := by rw [hηdef, div_mul_cancel₀ _ h0]
  have hη : η ^ p ^ n = 1 := by
    rw [hηdef, div_pow, ← map_pow, hx, hfix0, div_self h00]
  have hτη : τ η = η := fix_root τ n heps η hη
  have key : ∀ k : ℕ, (τ ^ k) (r n) = η ^ k * r n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hτη, hτx, pow_succ]; ring
  rw [key, hη, one_mul]

end ArtinAllFieldsProofs.KummerRootPowerFixed
