import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements

namespace ProPGrothendieck.Birational₂
theorem exists_iterate_fixesPowerRootsOfUnity {l : ℕ} {Ω : Type} [Field Ω] {g : Ω ≃+* Ω} (f : HasFiniteOrbits g) (c : FixesPowerRootsOfUnity l g) (k : ℕ) : ∃ h : Ω ≃+* Ω, ⇑h = g^[k] ∧ HasFiniteOrbits h ∧ FixesPowerRootsOfUnity l h ∧ ∀ V, PreservesValuationSubring₂ V g → PreservesValuationSubring₂ V h := by
  obtain ⟨h, e, v⟩ : ∃ h : Ω ≃+* Ω, ⇑h = g^[k] ∧ ∀ V, PreservesValuationSubring₂ V g → PreservesValuationSubring₂ V h := by
    induction k with
    | zero => exact ⟨.refl _, rfl, fun _ _ _ => .rfl⟩
    | succ k ih => exact ih.elim fun h a => ⟨g.trans h, congrArg (· ∘ g) a.1, fun V b x => (a.2 V b _).trans (b x)⟩
  refine ⟨h, e, fun a => (f a).imp fun m b => ⟨b.1, ?_⟩, fun n z b => e ▸ Function.iterate_fixed (c n z b) k, v⟩
  rw [e, ← Function.iterate_mul, mul_comm, Function.iterate_mul]
  exact Function.iterate_fixed b.2 k
theorem t1_of (hy : RootFixingSubgroupProperties) (hr : RootFixingNearOne) : T1 := by
  intro l hl Ω _ _ _ g V f c ke v1 W un w1
  have l0 := hl.out.ne_zero
  have key : ∀ a, IsUnitAwayFromPrime l V a → W.valuation a < 1 → IterateFixesPowerRoots l g a := by
    rintro a ⟨M, -, m, a0⟩ w
    by_contra o
    obtain ⟨n, -, r, r0, b, rfl, e1, e2⟩ := (hy l Ω g V f c _).2.2.2 o 0 1 one_pos
    obtain ⟨h, e, f', c', k'⟩ := exists_iterate_fixesPowerRootsOfUnity f c (1 * r)
    rw [← e] at e1 e2
    have b0 : b ≠ 0 := fun z => a0 (by rw [z, zero_pow (pow_ne_zero _ l0)])
    have wb : W.valuation (b ^ l) < 1 := by rwa [map_pow, pow_lt_one_iff (by positivity)] at w ⊢
    have vb : V.valuation (l ^ M * b⁻¹) ≤ 1 := by
      rw [← pow_le_one_iff (pow_ne_zero n l0), ← map_pow, mul_pow, inv_pow, ← mul_pow_sub_one (pow_ne_zero n l0) ((l : Ω) ^ M), mul_right_comm, V.valuation_le_one_iff]
      exact mul_mem m (pow_mem (pow_mem (natCast_mem _ _) _) _)
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ l + (l : Ω) ^ (M * l + 3)) hl.out.pos
    have u : W.valuation (b ^ l + (l : Ω) ^ (M * l + 3)) = 1 := by
      rw [Valuation.map_add_eq_of_lt_right _ (by simpa [w1] using wb)]; simp [w1]
    have fx : h (b ^ l + (l : Ω) ^ (M * l + 3)) = b ^ l + (l : Ω) ^ (M * l + 3) := by rw [map_add, e1, map_pow h (l : Ω), map_natCast]
    have hd' := (hy l Ω h V f' c' _).2.2.1 fx (e ▸ ((hy l Ω g V f c _).2.1 _ (by omega)).2.2 (un _ u)) 1 d (by rwa [pow_one])
    have d0 : d ≠ 0 := fun z => by rw [← hd, z, zero_pow l0] at u; simp at u
    have := (hr l Ω h V f' c' (k' V ke)).1 (d / b) (by rw [div_pow, map_div₀, e1, hd, fx]) (by
      have p2 : 0 < V.valuation ((l : Ω) ^ 2) := zero_lt_iff.2 (by simpa using l0)
      rw [div_pow, hd, show (b ^ l + (l : Ω) ^ (M * l + 3)) / b ^ l - 1 = l ^ 2 * ((l ^ M * b⁻¹) ^ l * l) by rw [mul_pow, inv_pow]; field_simp; ring, map_mul, map_mul, map_pow _ _ l]
      exact mul_lt_of_lt_one_right p2 ((mul_le_of_le_one_left' (pow_le_one' vb l)).trans_lt v1))
    rw [map_div₀, hd', div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' d0, inv_inj] at this
    exact e2 this
  intro a ha
  rcases lt_trichotomy (W.valuation a) 1 with w | w | w
  · exact key a ha w
  · exact un a w
  obtain ⟨M, m1, m2, a0⟩ := ha
  simpa using (hy l Ω g V f c 1).1 _ (un 1 (map_one _)) (key a⁻¹ ⟨M, m2, by rwa [inv_inv], inv_ne_zero a0⟩ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ w))
end ProPGrothendieck.Birational₂
