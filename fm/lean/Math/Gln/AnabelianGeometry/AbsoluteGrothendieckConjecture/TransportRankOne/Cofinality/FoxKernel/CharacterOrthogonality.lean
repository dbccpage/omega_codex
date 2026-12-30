import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.TorsionPointValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.TransportRankOne.Cof
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SecondMomentDistributions.MM

variable {p : ℕ} [Fact p.Prime]

theorem eps_pow_prime_pow_eq_one (k : ℕ) : eps p k ^ p ^ k = 1 := isCompatibleRootsOfUnity_pow_eq_one AbsoluteGrothendieck.TransportRankOne.Fl.isCompatibleRootsOfUnity_eps₂ k

theorem eps_pow_mod_prime_pow (k n : ℕ) : eps p k ^ (n % p ^ k) = eps p k ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n (p ^ k)]
  rw [pow_add, pow_mul, eps_pow_prime_pow_eq_one, one_pow, one_mul]

noncomputable def rootOfUnityAddChar (k : ℕ) : AddChar (ZMod (p ^ k)) ℂ_[p] where
  toFun m := eps p k ^ m.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [ZMod.val_add, eps_pow_mod_prime_pow, pow_add]

theorem zmodCharacter_apply (k : ℕ) (m : ZMod (p ^ k)) : rootOfUnityAddChar k m = eps p k ^ m.val := rfl

theorem zmodCharacter_mul (k : ℕ) (a b : ZMod (p ^ k)) : rootOfUnityAddChar k (a * b) = rootOfUnityAddChar k a ^ b.val := by
  rw [zmodCharacter_apply, zmodCharacter_apply, ZMod.val_mul, eps_pow_mod_prime_pow, pow_mul]

theorem zmodCharacter_sum (k : ℕ) {ι : Type} (s : Finset ι) (f : ι → ZMod (p ^ k)) :
    rootOfUnityAddChar k (∑ i ∈ s, f i) = ∏ i ∈ s, rootOfUnityAddChar k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem zmodCharacter_ne_one (k : ℕ) (x : ZMod (p ^ k)) (hx : x ≠ 0) : rootOfUnityAddChar k x ≠ 1 := by
  intro h
  rw [zmodCharacter_apply, (isCompatibleRootsOfUnity_isPrimitiveRoot AbsoluteGrothendieck.TransportRankOne.Fl.isCompatibleRootsOfUnity_eps₂ k).pow_eq_one_iff_dvd] at h
  exact hx ((ZMod.val_eq_zero x).1 (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt x)))

theorem sum_zmodCharacter_mul_eq_zero (k : ℕ) (x : ZMod (p ^ k)) (hx : x ≠ 0) : ∑ u : ZMod (p ^ k), rootOfUnityAddChar k (u * x) = 0 := by
  let ψ : AddChar (ZMod (p ^ k)) ℂ_[p] := (rootOfUnityAddChar k).compAddMonoidHom (AddMonoidHom.mulRight x)
  have hψ : ψ ≠ 1 := fun h => by
    have e := DFunLike.congr_fun h 1
    have e2 : ψ 1 = rootOfUnityAddChar k x := by
      show rootOfUnityAddChar k (1 * x) = rootOfUnityAddChar k x
      rw [one_mul]
    rw [e2, AddChar.one_apply] at e
    exact zmodCharacter_ne_one k x hx e
  exact AddChar.sum_eq_zero_of_ne_one hψ

theorem zmodPow_character_orthogonality {h k : ℕ} (x : Fin h → ZMod (p ^ k)) :
    ∑ t : Fin h → ZMod (p ^ k), rootOfUnityAddChar k (∑ i, t i * x i) = if x = 0 then ((p ^ k : ℕ) : ℂ_[p]) ^ h else 0 := by
  classical
  simp_rw [zmodCharacter_sum]
  rw [← Fintype.prod_sum (fun i u => rootOfUnityAddChar k (u * x i))]
  split_ifs with hx
  · subst hx
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sum_zmodCharacter_mul_eq_zero k (x i) hi)

end AbsoluteGrothendieck.TransportRankOne.Cof
