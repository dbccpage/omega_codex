import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.SplitPrime.NormaliserStatements

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen.A
open ProPGrothendieck.RestrictedRamification
theorem map_iterate_prime_pow_eq_of_pGroup {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (z : Q ≃ₜ* Q) (h : ∀ φ ∈ ContinuousCharactersModN p Q, ∀ u, φ (z u) = φ u) (n : ℕ) :
    ∀ (P : Type) [Group P], Nat.card P = p ^ n → ∀ f : Q →* P, IsOpen (f.ker : Set Q) → ∀ u, f (z^[p ^ n] u) = f u := by
  induction n with
  | zero =>
    intro P _ e f _ u
    exact (Nat.card_eq_one_iff_unique.1 e).1.elim _ _
  | succ n ih =>
    intro P _ e f o u
    have : Finite P := Nat.finite_of_card_ne_zero (e ▸ pow_ne_zero _ hp.out.ne_zero)
    obtain ⟨k, k0, l⟩ := IsPGroup.card_center_eq_prime_pow e n.succ_pos
    obtain ⟨c, c1⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center P) p (l ▸ dvd_pow_self p k0.ne')
    have m : Subgroup.zpowers c.1 ≤ Subgroup.center P := Subgroup.zpowers_le.2 c.2
    have a : Nat.card (Subgroup.zpowers c.1) = p := by rw [Nat.card_zpowers, Subgroup.orderOf_coe, c1]
    generalize Subgroup.zpowers c.1 = C at m a
    have : C.Normal := ⟨fun x i g => by rwa [Subgroup.mem_center_iff.1 (m i) g, mul_inv_cancel_right]⟩
    have q := ih (P ⧸ C) (Nat.eq_of_mul_eq_mul_right hp.out.pos (by rw [← pow_succ, ← e, C.card_eq_card_quotient_mul_card_subgroup, a])) ((QuotientGroup.mk' C).comp f)
      (Subgroup.isOpen_mono (fun x i => by simp [MonoidHom.mem_ker.1 i]) o)
    have r : ∀ u, (f u)⁻¹ * f (z^[p ^ n] u) ∈ C := fun u => QuotientGroup.eq.1 (q u).symm
    let δ : Q →* C := MonoidHom.mk' (fun u => ⟨_, r u⟩) fun x y => Subtype.ext (by
      have := Subgroup.mem_center_iff.1 (m (r x)) (f y)⁻¹
      simp only [iterate_map_mul, map_mul, mul_inv_rev, Subgroup.coe_mul]
      rw [← mul_assoc (_ * _) (f y)⁻¹, ← this]
      simp only [mul_assoc])
    let ε : C ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq a (by simp)
    have s := h (ε.toMonoidHom.comp δ) (Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
      ((o.inter (o.preimage ((map_continuous z).iterate (p ^ n)))).mem_nhds ⟨one_mem _, by simp [iterate_map_one]⟩) fun x i => by
        have : δ x = 1 := Subtype.ext (inv_mul_eq_one.2 (i.1.trans (Eq.symm i.2)))
        simp [this]))
    have t : ∀ j u, δ (z^[j] u) = δ u := fun j u => by
      induction j with
      | zero => rfl
      | succ j i => rw [Function.iterate_succ_apply', ← i]; exact ε.injective (s _)
    have w : ∀ j, f (z^[p ^ n * j] u) = f u * (δ u ^ j).1 := fun j => by
      induction j with
      | zero => simp
      | succ j i => rw [mul_add_one, add_comm, Function.iterate_add_apply, pow_succ, Subgroup.coe_mul, ← mul_assoc, ← i, ← t (p ^ n * j) u]; exact (mul_inv_cancel_left _ _).symm
    rw [pow_succ, w, ← a, pow_card_eq_one', Subgroup.coe_one, mul_one]
theorem mapsTrivialOnCharacters_holds : MapsTrivialOnCharacters := fun _ _ _ _ _ _ _ i _ z h V =>
  let ⟨k, e⟩ := i V
  ⟨k, fun u => QuotientGroup.eq.1 (map_iterate_prime_pow_eq_of_pGroup z h k _ e (QuotientGroup.mk' V.toSubgroup) (by rw [QuotientGroup.ker_mk']; exact V.isOpen) u).symm⟩
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen.A
