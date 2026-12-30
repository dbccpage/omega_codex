import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.ClassCountStatements

noncomputable section

namespace PadicSections
namespace G
namespace SchmidtOrbitPhase

variable {X : Type}

def zpowOrbitSetoid (τ : Equiv.Perm X) : Setoid X where
  r x y := ∃ k : ℤ, (τ ^ k) y = x
  iseqv := {
    refl := fun x => ⟨0, by simp⟩
    symm := fun {x y} ⟨k, hk⟩ => ⟨-k, by rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_add]; simp⟩
    trans := fun {x y z} ⟨k, hk⟩ ⟨l, hl⟩ => ⟨k + l, by rw [zpow_add, Equiv.Perm.mul_apply, hl, hk]⟩ }

def rep (τ : Equiv.Perm X) (x : X) : X := @Quotient.out X (zpowOrbitSetoid τ) (Quotient.mk'' x)

theorem rep_spec (τ : Equiv.Perm X) (x : X) : ∃ k : ℤ, (τ ^ k) (rep τ x) = x := by
  obtain ⟨k, hk⟩ := @Quotient.mk_out' X (zpowOrbitSetoid τ) x
  exact ⟨-k, by rw [rep, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add]; simp⟩

theorem rep_tau (τ : Equiv.Perm X) (x : X) : rep τ (τ x) = rep τ x := by
  unfold rep
  congr 1
  exact @Quotient.sound' X (zpowOrbitSetoid τ) _ _ ⟨1, by simp⟩

theorem cyc {τ : Equiv.Perm X} {δ : ℕ} (hper : ∀ (x : X) (j : ℕ), 0 < j → (τ ^ j) x = x → δ ∣ j)
    {r : X} {a b : ℤ} (h : (τ ^ a) r = (τ ^ b) r) : (a : ZMod δ) = b := by
  have h1 : (τ ^ (-a + b)) r = r := by
    rw [zpow_add, Equiv.Perm.mul_apply, ← h, ← Equiv.Perm.mul_apply, ← zpow_add]; simp
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (-a + b)
  · rw [hn, zpow_natCast] at h1
    rcases Nat.eq_zero_or_pos n with h0 | hp
    · rw [show b - a = 0 by omega]; exact dvd_zero _
    · rw [show b - a = (n : ℤ) by omega]; exact Int.natCast_dvd_natCast.2 (hper r n hp h1)
  · rw [hn] at h1
    have h2 : (τ ^ n) r = r := by
      conv_lhs => rw [← h1]
      rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero,
        Equiv.Perm.one_apply]
    rcases Nat.eq_zero_or_pos n with h0 | hp
    · rw [show b - a = 0 by omega]; exact dvd_zero _
    · rw [show b - a = -(n : ℤ) by omega, dvd_neg]; exact Int.natCast_dvd_natCast.2 (hper r n hp h2)

theorem phase (τ : Equiv.Perm X) (δ : ℕ) (hper : ∀ (x : X) (j : ℕ), 0 < j → (τ ^ j) x = x → δ ∣ j) :
    ∃ φ : X → ZMod δ, ∀ x, φ (τ x) = φ x + 1 := by
  refine ⟨fun x => (((rep_spec τ x).choose : ℤ) : ZMod δ), fun x => ?_⟩
  have e1 := (rep_spec τ (τ x)).choose_spec
  have e2 := (rep_spec τ x).choose_spec
  simp only
  generalize (rep_spec τ (τ x)).choose = k1 at e1 ⊢
  generalize (rep_spec τ x).choose = k2 at e2 ⊢
  rw [rep_tau] at e1
  have e3 : (τ ^ k1) (rep τ x) = (τ ^ (1 + k2)) (rep τ x) := by
    rw [zpow_add, Equiv.Perm.mul_apply, e2, zpow_one]; exact e1
  have := cyc hper e3
  push_cast at this
  rw [this, add_comm]

end SchmidtOrbitPhase
end G
end PadicSections
