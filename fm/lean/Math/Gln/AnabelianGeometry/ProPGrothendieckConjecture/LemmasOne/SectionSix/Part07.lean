import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part06

namespace ProPGrothendieck.ProPGrothendieckLemmas
theorem r_two {k K Z Z' E I I' : Type} [Field k] [Field K] [CharZero K] [AddCommGroup Z] [Module k Z] [AddCommGroup Z'] [Module k Z'] [AddCommGroup E] [Module k E] {J : I → Z →ₗ[k] E} {J' : I' → E →ₗ[k] Z'}
    (L : Z' →+ K) {z : Z} {A B : I' → K} {p q : I → K} (f : ∀ i j, L (J' j (J i z)) = A j * q i - B j * p i) (d : ∀ i i', q i * p i' - p i * q i' = 0) (Q : Fin 2 → E →ₗ[k] E) (ac : ∀ e, Q 0 (Q 1 e) = -Q 1 (Q 0 e))
    (sq : ∃ m : Fin 2 → ℤ, ∀ i, m i ≠ 0 ∧ ∀ e, Q i (Q i e) = m i • e) (X : AddSubgroup (Z →ₗ[k] E)) (x : ∀ j ∈ X, ∀ t, Q t ∘ₗ j ∈ X) (s : ∀ j ∈ X, ∃ N : ℤ, N ≠ 0 ∧ N • j ∈ AddSubgroup.closure (Set.range J)) {u : E →ₗ[k] Z'}
    (a : ∃ N : ℤ, N ≠ 0 ∧ N • u ∈ AddSubgroup.closure (Set.range J')) (a' : ∀ t, ∃ N : ℤ, N ≠ 0 ∧ N • u ∘ₗ Q t ∈ AddSubgroup.closure (Set.range J')) {j} (o : j ∈ X) : L (u (j z)) = 0 := by
  by_contra w
  obtain ⟨c, hc⟩ := sq
  refine w (r_ac (L.comp u.toAddMonoidHom) (fun t => Q t) c (fun t => L (u (Q t (j z))) / L (u (j z))) {e | ∃ j ∈ X, j z = e} (fun t => ⟨(hc t).1, ?_⟩) ac _ ⟨_, o, rfl⟩)
  rintro _ ⟨j', o', rfl⟩
  refine ⟨⟨_, x j' o' t, rfl⟩, (hc t).2 _, ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff w]
  exact r_par (L := L) (L' := L) (fun i j => ⟨f i j, f i j⟩) (fun i j => ⟨f i j, f i j⟩) d (a' t) a (s j' o') (s j o)
end ProPGrothendieck.ProPGrothendieckLemmas
