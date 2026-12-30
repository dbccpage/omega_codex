import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.Places
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace RootsDivisorTransport

def zr {k : Type} [Field k] (ζ : k) (r : k → k) : ℕ → k
  | 0 => 1
  | 1 => ζ
  | (n + 2) => r (zr ζ r (n + 1))

theorem roots_exist {k : Type} [Field k] (hk : IsAlgClosed k) {l : ℕ} (hl : l.Prime)
    (hl0 : (l : k) ≠ 0) : ∃ z : ℕ → k, PadicSections.G.twRoots k l z := by
  have := hk
  have : NeZero (l : k) := ⟨hl0⟩
  obtain ⟨ζ, hζ⟩ := (HasEnoughRootsOfUnity.prim : ∃ m : k, IsPrimitiveRoot m l)
  have hroot : ∀ x : k, ∃ y : k, y ^ l = x := fun x => IsAlgClosed.exists_pow_nat_eq x hl.pos
  choose r hr using hroot
  have hz1 : ∀ a, zr ζ r (a + 1) ^ l = zr ζ r a := by
    intro a
    cases a with
    | zero => exact hζ.pow_eq_one
    | succ n => exact hr _
  have hprim : ∀ a, IsPrimitiveRoot (zr ζ r a) (l ^ a) := by
    intro a
    induction a with
    | zero => simpa [zr] using IsPrimitiveRoot.one
    | succ a ih =>
      cases a with
      | zero => simpa [zr] using hζ
      | succ b =>
        rw [IsPrimitiveRoot.iff_orderOf] at ih ⊢
        have h1 : zr ζ r (b + 2) ^ (l ^ (b + 2)) = 1 := by
          rw [pow_succ' l (b + 1), pow_mul, hz1, ← ih, pow_orderOf_eq_one]
        obtain ⟨j, hj, hjo⟩ := (Nat.dvd_prime_pow hl).1 (orderOf_dvd_of_pow_eq_one h1)
        by_contra hne
        have hj' : j ≤ b + 1 := by
          rcases Nat.lt_or_ge j (b + 2) with h | h
          · omega
          · exact absurd (hjo.trans (by rw [le_antisymm hj h])) hne
        have h2 : zr ζ r (b + 2) ^ (l ^ (b + 1)) = 1 := by
          have : orderOf (zr ζ r (b + 2)) ∣ l ^ (b + 1) := hjo ▸ pow_dvd_pow l hj'
          exact orderOf_dvd_iff_pow_eq_one.1 this
        have h3 : zr ζ r (b + 1) ^ (l ^ b) = 1 := by
          rw [← hz1 (b + 1), ← pow_mul, ← pow_succ']
          exact h2
        have h4 := orderOf_dvd_of_pow_eq_one h3
        rw [ih] at h4
        have := (Nat.pow_dvd_pow_iff_le_right hl.one_lt).1 h4
        omega
  exact ⟨zr ζ r, fun a => ⟨hprim a, hz1 a⟩⟩

section Tr

variable {K X Y : Type} [Field K] [Field X] [Field Y] [Algebra K X] [Algebra K Y]
  (eF : X ≃+* Y) (h : ∀ c, eF (algebraMap K X c) = algebraMap K Y (RingEquiv.refl K c))

theorem isDivOf_tr (f : X) (D : HDiv K X) (hD : IsDivOf K X f D) :
    IsDivOf K Y (eF f) (Finsupp.mapDomain (UnivB.pmap (RingEquiv.refl K) eF h) D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ := UnivB.pmap_surj (RingEquiv.refl K) eF h W
  have ht' := (UnivB.isUnif_iff (RingEquiv.refl K) eF h V t).1 ht
  have hV := hD V _ ht'
  rw [Finsupp.mapDomain_apply_of_injective (UnivB.pmap_inj (RingEquiv.refl K) eF h)]
  rw [← map_zpow₀] at hV ⊢
  apply le_antisymm
  · rw [UnivB.vle_iff, RingEquiv.symm_apply_apply, map_zpow₀, hV, map_zpow₀]
  · rw [UnivB.vle_iff, RingEquiv.symm_apply_apply, map_zpow₀, hV, map_zpow₀]

theorem mapDomain_dvd (D : HDiv K X) (n : ℤ) (hn : ∀ V, n ∣ D V) (W : HPlace K Y) :
    n ∣ (Finsupp.mapDomain (UnivB.pmap (RingEquiv.refl K) eF h) D) W := by
  obtain ⟨V, rfl⟩ := UnivB.pmap_surj (RingEquiv.refl K) eF h W
  rw [Finsupp.mapDomain_apply_of_injective (UnivB.pmap_inj (RingEquiv.refl K) eF h)]
  exact hn V

end Tr

end RootsDivisorTransport

end PadicSections.G.Mv
