import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalLifting.Unramified
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.WildInertia
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalAuxiliaryPrimes
open CharactersWithLocalConditions AutomorphyLiftingStatement

variable {p : ℕ} [hp : Fact p.Prime]

theorem eps_eq (g : G) (m : ℕ) (h : ∀ (k : ℕ) (z : Qb), z ^ p ^ k = 1 → g z = z ^ m) :
    (WeilDeligneTheory.padicCyclotomicCharacter₃ p g).val = m := by
  obtain ⟨ζ, hζ, -⟩ := WeilDeligneTheory.exists_zeta (l := p)
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  have hk : 0 < p ^ k := pow_pos hp.out.pos k
  have h1 := WeilDeligneTheory.padicCyclotomicCharacter_spec g (hζ k).pow_eq_one
  rw [h k _ (hζ k).pow_eq_one, ← pow_mod_of (hζ k).pow_eq_one m] at h1
  have h2 := (hζ k).pow_inj (Nat.mod_lt _ hk) (ZMod.val_lt _) h1
  have : NeZero (p ^ k) := ⟨hk.ne'⟩
  rw [map_natCast]
  apply ZMod.val_injective
  rw [← h2, ZMod.val_natCast]

theorem prime_pow_not_mem_of_not_mem {P : Ideal Zb} (hP : P.IsMaximal) (hpP : (p : Zb) ∉ P) (k : ℕ) : ((p ^ k : ℕ) : Zb) ∉ P := by
  rw [Nat.cast_pow]; exact fun h => hpP (hP.isPrime.mem_of_pow_mem _ h)

theorem cyclotomicCharacter_inertia_eq_one₂ {P : Ideal Zb} (hP : P.IsMaximal) (hpP : (p : Zb) ∉ P) {g : G} (hg : g ∈ Ine P) :
    (WeilDeligneTheory.padicCyclotomicCharacter₃ p g).val = 1 := by
  have := hP
  have := eps_eq g 1 fun k z hz => by
    rw [pow_one]; exact WeilDeligneTheory.inertia_fixes_rootOfUnity₄ (prime_pow_not_mem_of_not_mem hP hpP k) hz hg
  simpa using this

theorem fix_loc {F : Fld} {P : Ideal Zb} (hF : FiniteDimensional ℚ F) (hP : P.IsMaximal)
    (hpP : (p : Zb) ∉ P) {φ : G} (hφ : IsFrob F P φ) {n : ℕ} (hq : GaloisComparison.qq F P ≡ 1 [MOD p ^ n])
    {g : G} (hg : g ∈ loc F P) {z : Qb} (hz : z ^ p ^ n = 1) : g z = z := by
  have := hP
  have hN := AutomorphyLiftingStatement.fd_cyc (pow_pos hp.out.pos n)
  obtain ⟨a, σ, u, hσ, hu, huN, rfl⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul hF hP hφ _ hN g hg
  have hzN : z ∈ AutomorphyLiftingStatement.cyc (p ^ n) := IntermediateField.subset_adjoin _ _ hz
  have hfr : ∀ b : ℕ, (φ ^ b) z = z := fun b => by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [pow_succ, AlgEquiv.mul_apply, WeilDeligneTheory.frob_root (prime_pow_not_mem_of_not_mem hP hpP n) hz hφ, ← pow_mod_of hz, hq,
        pow_mod_of hz, pow_one, ih]
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 huN z hzN, hfr, WeilDeligneTheory.inertia_fixes_rootOfUnity₄ (prime_pow_not_mem_of_not_mem hP hpP n) hz hσ.1]

theorem eps_loc {F : Fld} {P : Ideal Zb} (hF : FiniteDimensional ℚ F) (hP : P.IsMaximal)
    (hpP : (p : Zb) ∉ P) {φ : G} (hφ : IsFrob F P φ) {n : ℕ} (hq : GaloisComparison.qq F P ≡ 1 [MOD p ^ n])
    {g : G} (hg : g ∈ loc F P) : PadicInt.toZModPow n (WeilDeligneTheory.padicCyclotomicCharacter₃ p g).val = 1 := by
  obtain ⟨ζ, hζ, -⟩ := WeilDeligneTheory.exists_zeta (l := p)
  have hk : 0 < p ^ n := pow_pos hp.out.pos n
  have h1 := WeilDeligneTheory.padicCyclotomicCharacter_spec g (hζ n).pow_eq_one
  rw [fix_loc hF hP hpP hφ hq hg (hζ n).pow_eq_one] at h1
  have h2 := (hζ n).pow_inj (Nat.mod_lt 1 hk) (ZMod.val_lt _) (by rw [pow_mod_of (hζ n).pow_eq_one, pow_one]; exact h1)
  have : NeZero (p ^ n) := ⟨hk.ne'⟩
  apply ZMod.val_injective
  rw [← h2, ZMod.val_one_eq_one_mod]

end ArtinGaloisProofs.LocalAuxiliaryPrimes
