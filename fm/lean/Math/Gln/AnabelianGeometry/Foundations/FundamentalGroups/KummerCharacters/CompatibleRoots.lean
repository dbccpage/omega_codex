import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleRootSequence

variable {T : Type} [Field T] {l : ℕ}

theorem step (hl : 0 < l) (ζ : ℕ → T) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (l ^ m))
    (hζs : ∀ m, ζ (m + 1) ^ l = ζ m) (F : T) (hF : F ≠ 0) (m : ℕ) (s : T)
    (hs : s ^ (l ^ m) = F) (y : T) (hy : y ^ (l ^ (m + 1)) = F) :
    ∃ s' : T, s' ^ l = s ∧ s' ^ (l ^ (m + 1)) = F := by
  have hy0 : y ≠ 0 := fun h => hF (by rw [← hy, h, zero_pow (pow_ne_zero _ hl.ne')])
  have hs0 : s ≠ 0 := fun h => hF (by rw [← hs, h, zero_pow (pow_ne_zero _ hl.ne')])
  have h1 : (y ^ l / s) ^ (l ^ m) = 1 := by
    rw [div_pow, ← pow_mul, ← pow_succ', hy, hs, div_self hF]
  haveI : NeZero (l ^ m) := ⟨pow_ne_zero _ hl.ne'⟩
  obtain ⟨i, -, hi⟩ := (hζ m).eq_pow_of_pow_eq_one h1
  have hsl : (y / ζ (m + 1) ^ i) ^ l = s := by
    rw [div_pow, ← pow_mul, mul_comm i l, pow_mul, hζs, hi,
      div_div_cancel₀ (pow_ne_zero _ hy0)]
  refine ⟨y / ζ (m + 1) ^ i, hsl, ?_⟩
  rw [pow_succ', pow_mul, hsl, hs]

theorem seq (hl : 0 < l) (ζ : ℕ → T) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (l ^ m))
    (hζs : ∀ m, ζ (m + 1) ^ l = ζ m) (F : T) (hF : F ≠ 0)
    (hroot : ∀ m, ∃ y : T, y ^ (l ^ m) = F) :
    ∃ r : ℕ → T, r 0 = F ∧ (∀ m, r (m + 1) ^ l = r m) ∧ ∀ m, r m ≠ 0 := by
  have hst : ∀ m (s : {s : T // s ^ (l ^ m) = F}),
      ∃ s' : T, s' ^ l = s.1 ∧ s' ^ (l ^ (m + 1)) = F := fun m s =>
    step hl ζ hζ hζs F hF m s.1 s.2 (hroot (m + 1)).choose (hroot (m + 1)).choose_spec
  let rr : (m : ℕ) → {s : T // s ^ (l ^ m) = F} := fun m => Nat.rec
    (motive := fun m => {s : T // s ^ (l ^ m) = F}) ⟨F, by simp⟩
    (fun m s => ⟨(hst m s).choose, (hst m s).choose_spec.2⟩) m
  refine ⟨fun m => (rr m).1, rfl, fun m => (hst m (rr m)).choose_spec.1, fun m h => hF ?_⟩
  rw [← (rr m).2]
  simp only at h
  rw [h, zero_pow (pow_ne_zero _ hl.ne')]

end CompatibleRootSequence
end G
end PadicSections
