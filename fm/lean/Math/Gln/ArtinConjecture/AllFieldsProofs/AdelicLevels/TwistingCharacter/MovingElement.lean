import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.CyclotomicFields
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantTwistingCharacter.RootFixingElement
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

theorem norm_root (B : L.Base p) : ‖B.j B.root‖ = 1 := by
  have hd : ¬ p ∣ B.d₀ := fun h => B.inert (by rw [(ZMod.natCast_eq_zero_iff _ _).2 h, neg_zero]; exact IsSquare.zero)
  have e : B.j B.root ^ 2 = -(B.d₀ : PadicAlgCl p) := by rw [← map_pow, B.root_sq, map_neg, map_natCast]
  have n : ‖(B.d₀ : PadicAlgCl p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hd)
  have := congrArg norm e
  rw [norm_pow, norm_neg, n] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

theorem norm_two (B : L.Base p) : ‖(2 : PadicAlgCl p)‖ = 1 := by
  rw [← map_ofNat (algebraMap ℚ_[p] (PadicAlgCl p)) 2, norm_algebraMap']
  have := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).2 B.odd)
  simpa using this

theorem fixes_root (B : L.Base p) {s : PadicHodge.Γ p} (h : PadicHodge.Deg s 0 0) : s (B.j B.root) = B.j B.root := by
  obtain ⟨g, -, hg⟩ := B.dec₀_spec s
  rcases B.root_cases g with e | e
  · rw [← hg, e]
  · exfalso
    have := h (B.j B.root) (norm_root B).le
    rw [← hg, e, map_neg] at this
    simp only [pow_zero, pow_one] at this
    rw [show -B.j B.root - B.j B.root = -(2 * B.j B.root) by ring, norm_neg, norm_mul, norm_two B, norm_root B, one_mul] at this
    exact lt_irrefl _ this

theorem exists_inertia_moving_primitiveRoot (B : L.Base p) : ∃ s : PadicHodge.Γ p, s (B.j B.root) = B.j B.root ∧
    ∀ ζ : Qb, IsPrimitiveRoot ζ p → B.toZ.loc 1 s ζ ≠ ζ := by
  have h2 : IsUnit ((2 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    ((Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).2 B.odd))
  obtain ⟨g, hg, e⟩ := Cheb.padicCyclotomicCharacter_surjOn_inertia (B.toZ.char_inducedPlace 1) h2.unit
  obtain ⟨s, rfl⟩ := (B.toZ.mem_D_inducedPlace 1).1 ((B.toZ.inducedPlace 1).I_le_D hg)
  have d : PadicHodge.Deg s 0 0 := (B.toZ.loc_mem_I 1 s).1 hg
  refine ⟨s, fixes_root B d, fun ζ hζ e' => ?_⟩
  have sp := cyclotomicCharacter.spec p (n := 1) (MulSemiringAction.toRingAut GQ Qb (B.toZ.loc 1 s)) ζ (by rw [pow_one]; exact hζ.pow_eq_one)
  have e2 : (cyclotomicCharacter Qb p (MulSemiringAction.toRingAut GQ Qb (B.toZ.loc 1 s)) : ℤ_[p]) = ((2 : ℕ) : ℤ_[p]) := by
    exact congrArg Units.val e
  rw [e2, map_natCast, ZMod.val_natCast, pow_one] at sp
  have sp' : ζ = ζ ^ (2 % p) := e'.symm.trans sp
  rw [Nat.mod_eq_of_lt (by have := B.seven_le; omega)] at sp'
  have := mul_left_cancel₀ (hζ.ne_zero (Fact.out : p.Prime).ne_zero) (show ζ * 1 = ζ * ζ by rw [mul_one, ← sq]; exact sp')
  exact hζ.ne_one (Fact.out : p.Prime).one_lt this.symm

end ArtinAllFieldsProofs.DeterminantTwistingCharacter.RootFixingElement
