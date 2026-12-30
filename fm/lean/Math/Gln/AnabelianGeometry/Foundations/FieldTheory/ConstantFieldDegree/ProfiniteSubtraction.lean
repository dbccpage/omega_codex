import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.Arithmetic

noncomputable section

namespace PadicSections
namespace G

theorem castHom_eq_natCast_val {m n : ℕ+} (h : (m : ℕ) ∣ n) (x : ZMod n) :
    ZMod.castHom h (ZMod m) x = ((x.val : ℕ) : ZMod m) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem profiniteInteger_exists_mul_of_eq_zero (b : ProfiniteInteger) (d : ℕ) (hd : 0 < d) (hb : b.1 ⟨d, hd⟩ = 0) :
    ∃ a : ProfiniteInteger, b = ProfiniteInteger.mul (ProfiniteInteger.ofNat d) a := by
  let dn : ℕ+ → ℕ+ := fun n => ⟨d * n, Nat.mul_pos hd n.pos⟩
  let v : ℕ+ → ℕ := fun n => (b.1 (dn n)).val
  have F1 : ∀ n, d ∣ v n := by
    intro n
    have h := b.2 ⟨d, hd⟩ (dn n) (Dvd.intro _ rfl)
    simp only [ZMod.castHom_apply, ZMod.cast_eq_val, hb] at h
    exact (ZMod.natCast_eq_zero_iff _ _).mp h
  have F2 : ∀ m n : ℕ+, (m : ℕ) ∣ n → v n ≡ v m [MOD d * m] := by
    intro m n hmn
    have h : ZMod.castHom (show ((dn m : ℕ)) ∣ (dn n : ℕ) from Nat.mul_dvd_mul_left d hmn)
        (ZMod (dn m)) (b.1 (dn n)) = b.1 (dn m) := b.2 _ _ _
    rw [castHom_eq_natCast_val] at h
    have h2 : (((b.1 (dn m)).val : ℕ) : ZMod (dn m)) = b.1 (dn m) := ZMod.natCast_zmod_val _
    rw [← h2] at h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  refine ⟨⟨fun n => ((v n / d : ℕ) : ZMod n), ?_⟩, ?_⟩
  · intro m n hmn
    rw [map_natCast]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    have h := F2 m n hmn
    rw [← Nat.mul_div_cancel' (F1 n), ← Nat.mul_div_cancel' (F1 m)] at h
    exact Nat.ModEq.mul_left_cancel' hd.ne' h
  · apply Subtype.ext
    funext n
    show b.1 n = (d : ZMod n) * ((v n / d : ℕ) : ZMod n)
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (F1 n)]
    have h : ZMod.castHom (show ((n : ℕ)) ∣ (dn n : ℕ) from Dvd.intro_left _ rfl)
        (ZMod n) (b.1 (dn n)) = b.1 n := b.2 _ _ _
    rw [castHom_eq_natCast_val] at h
    exact h.symm

def natSubProfinite (k : ℕ) (b : ProfiniteInteger) : ProfiniteInteger := ⟨fun n => (k : ZMod n) - b.1 n, fun m n h => by
  rw [map_sub, map_natCast, b.2 m n h]⟩

theorem add_natSubProfinite (k : ℕ) (b : ProfiniteInteger) : ProfiniteInteger.add b (natSubProfinite k b) = ProfiniteInteger.ofNat k := by
  apply Subtype.ext
  funext n
  show b.1 n + ((k : ZMod n) - b.1 n) = (k : ZMod n)
  ring

end G
end PadicSections

end
