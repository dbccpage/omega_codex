import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.TraceStatements

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem compatible_roots_pow_pow (p : ℕ) (ε : ℕ → k) (h : ∀ a : ℕ, ε (a + 1) ^ p = ε a) (a c : ℕ) :
    ε (a + c) ^ (p ^ c) = ε a := by
  induction c with
  | zero => simp
  | succ c ih => rw [← add_assoc, pow_succ', pow_mul, h, ih]

theorem placeStabiliserProP_of_markedIsomorphismsStable (h : StabilityStatement k F) : PlaceStabiliserProP k F := by
  intro p _ M _ _ _ _ _ ε O V t hP hε hO ht
  have hp : p.Prime := Fact.out
  have hlog : ∀ a, Nat.log p (p ^ a) = a := fun a => Nat.log_pow hp.one_lt a
  have hA : ∀ E : IntermediateField F M, FiniteDimensional F E → IsGalois F E →
      ∀ d : ℕ, d ∣ Module.finrank F E → d ∈ {m | ∃ a : ℕ, m = p ^ a} := by
    intro E hE hG d hd
    haveI := hE
    haveI := hG
    have hi := IntermediateField.finrank_eq_fixingSubgroup_index M E
    obtain ⟨n, hn⟩ := hP E.fixingSubgroup (IntermediateField.fixingSubgroup_isOpen E) inferInstance
    rw [hi, hn] at hd
    obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    exact ⟨b, rfl⟩
  have hB : ∀ m ∈ {m | ∃ a : ℕ, m = p ^ a}, IsPrimitiveRoot (ε (Nat.log p m)) m := by
    rintro m ⟨a, rfl⟩
    show IsPrimitiveRoot (ε (Nat.log p (p ^ a))) (p ^ a)
    rw [hlog]
    exact (hε a).1
  have hC : ∀ m n : ℕ, m ∈ {m | ∃ a : ℕ, m = p ^ a} → m * n ∈ {m | ∃ a : ℕ, m = p ^ a} →
      ε (Nat.log p (m * n)) ^ n = ε (Nat.log p m) := by
    rintro m n ⟨a, rfl⟩ ⟨b, hb⟩
    have hn : n ∣ p ^ b := ⟨p ^ a, by rw [← hb]; ring⟩
    obtain ⟨c, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hn
    show ε (Nat.log p (p ^ a * p ^ c)) ^ p ^ c = ε (Nat.log p (p ^ a))
    rw [← pow_add, hlog, hlog]
    exact compatible_roots_pow_pow p ε (fun a => (hε a).2) a c
  obtain ⟨ν, h1, h2⟩ := h M {m | ∃ a : ℕ, m = p ^ a} (fun m => ε (Nat.log p m)) O V t hA hB hC hO ht
  refine ⟨ν, h1, fun s a hs => ?_⟩
  have := h2 s (p ^ a) hs
  rw [hlog] at this
  exact this

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
