import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.Counting.OrdersAtPrimes

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂.H
open NumberField ProPGrothendieck.MeasureValuedCocycles Finset
theorem exists_quotient_by_powers_card_eq_card_ker (l : ℕ) [Fact l.Prime] (U : Type) [CommGroup U] [Finite U] : ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module (ZMod l) Q) (π : U →* Multiplicative Q), Function.Surjective π ∧
    (∀ u, π u = 1 ↔ ∃ y, y ^ l = u) ∧ Nat.card Q = Nat.card (powMonoidHom l : U →* U).ker :=
  ⟨Additive (U ⧸ (powMonoidHom l : U →* U).range), inferInstance, AddCommGroup.zmodModule fun y => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      exact (QuotientGroup.eq_one_iff (y ^ l)).2 ⟨y, rfl⟩, QuotientGroup.mk' _, QuotientGroup.mk'_surjective _, QuotientGroup.eq_one_iff, mul_right_cancel₀ (Nat.card_pos (α := (powMonoidHom l : U →* U).range)).ne'
    ((Subgroup.index_mul_card _).trans (by rw [← Subgroup.index_ker, Subgroup.card_mul_index]))⟩
theorem fewRayCharacters_of_UC (uc : RootsOfUnityInQuotientBound) : FewRayCharacters := by
  classical
  intro l hl K _ _ _ ⟨ζ, z⟩ Ω _ _ _
  have l0 : (l : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hl.out.ne_zero
  have key : ∀ M ≥ 3 * l, {d : Ideal (𝓞 K) → Multiplicative (ZMod l) | TrivialOffCoprimeMaximal l d ∧ IsTrivialOnRay (l ^ (M + 1)) d}.encard ≤ (l : ℕ∞) ^ sz l K * (X1 l K Ω).encard := fun M hM => by
    obtain ⟨T, t1, t2⟩ := exists_primes_determining_ideal_character (l := l) (K := K)
    obtain ⟨x, x1, x2⟩ := exists_hasPrimeFactorsIn_independent_mod_powers z T fun q o => (t1 q o).1
    obtain ⟨g, g1, g2⟩ := exists_character_family_stabilizer_le_ker (Ω := Ω) z.toInteger_isPrimitiveRoot (fun i => (x1 i).1) x2
    have c1 := uc l K ⟨ζ, z⟩ (M + 1) (hM.trans M.le_succ)
    obtain ⟨A, hA⟩ : ∃ A, A = Ideal.span {(l : 𝓞 K) ^ (M + 1)} := ⟨_, rfl⟩
    rw [← hA] at c1
    have := Ideal.finiteQuotientOfFreeOfNeBot A (by simp [hA, l0])
    obtain ⟨v, vm, vl⟩ := gal_place K l
    have : Nontrivial (𝓞 K ⧸ A) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top vm.ne_top (hA ▸ (Ideal.span_singleton_le_iff_mem _).2 (v.pow_mem_of_mem vl _ M.succ_pos)))
    obtain ⟨Q, _, _, π, p1, p2, p3⟩ := exists_quotient_by_powers_card_eq_card_ker l (𝓞 K ⧸ A)ˣ
    have : Finite Q := .of_surjective _ p1
    have un : ∀ ν : 𝓞 K, IsNonzeroCoprimeIdeal l (Ideal.span {ν}) → IsUnit (Ideal.Quotient.mk A ν) := fun ν c => by
      obtain ⟨a, b, e⟩ := ((Ideal.sup_eq_top_iff_isCoprime _ _).1 c.2).pow_right (n := M + 1)
      exact .of_mul_eq_one_right (Ideal.Quotient.mk A a) (Ideal.Quotient.eq.2 (hA ▸ Ideal.mem_span_singleton.2 ⟨-b, by linear_combination e⟩))
    have n0 : ∀ ν, IsUnit (Ideal.Quotient.mk A ν) → Ideal.span {ν} ≠ ⊥ := fun ν u e => u.ne_zero (by rw [Ideal.span_singleton_eq_bot.1 e, map_zero])
    have : ∀ d : Ideal (𝓞 K) → Multiplicative (ZMod l), ∃ χ : Q →+ ZMod l, IsTrivialOnRay (l ^ (M + 1)) d → ∀ ν (u : (𝓞 K ⧸ A)ˣ), u = Ideal.Quotient.mk A ν → χ (π u).toAdd = (om d (Ideal.span {ν})).toAdd := fun d => by
      by_cases r : IsTrivialOnRay (l ^ (M + 1)) d
      swap
      · exact ⟨0, fun h => (r h).elim⟩
      have mu : ∀ a b, IsUnit (Ideal.Quotient.mk A a) → IsUnit (Ideal.Quotient.mk A b) → om d (Ideal.span {a * b}) = om d (Ideal.span {a}) * om d (Ideal.span {b}) := fun a b x y => by
        rw [← Ideal.span_singleton_mul_span_singleton, idealExtension_mul₂ d (n0 a x) (n0 b y)]
      have ou : ∀ u : (𝓞 K ⧸ A)ˣ, IsUnit (Ideal.Quotient.mk A u.1.out) := fun u => (Ideal.Quotient.mk_out u.1).symm ▸ u.isUnit
      have k : ∀ ν (u : (𝓞 K ⧸ A)ˣ), u = Ideal.Quotient.mk A ν → om d (Ideal.span {ν}) = (om d (Ideal.span {u⁻¹.1.out}))⁻¹ := fun ν u e => eq_inv_of_mul_eq_one_left (by
        have f : Ideal.Quotient.mk A (ν * u⁻¹.1.out) = Ideal.Quotient.mk A 1 := by rw [map_mul, Ideal.Quotient.mk_out, ← e, u.mul_inv, map_one]
        rw [← mu _ _ (e ▸ u.isUnit) (ou _)]
        exact r _ (fun o => zero_ne_one (by rwa [o, map_zero, map_one] at f)) (Nat.cast_pow (α := 𝓞 K) l _ ▸ Ideal.mem_span_singleton.1 (hA.le (Ideal.Quotient.eq.1 f))))
      let c : (𝓞 K ⧸ A)ˣ →* Multiplicative (ZMod l) := .mk' (fun u => om d (Ideal.span {u.1.out})) fun a b => by
        rw [← mu _ _ (ou a) (ou b), k _ (a * b) (Ideal.Quotient.mk_out _).symm, k (a.1.out * b.1.out) (a * b) (by rw [map_mul, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, Units.val_mul])]
      exact ⟨AddMonoidHom.toMultiplicative.symm (π.liftOfSurjective p1 ⟨c, fun u o => let ⟨y, e⟩ := (p2 u).1 o; e ▸ (map_pow c y l).trans (by simpa using pow_card_eq_one' (x := c y))⟩), fun _ ν u e =>
        congrArg Multiplicative.toAdd ((π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv p1) _ u).trans ((k _ u (Ideal.Quotient.mk_out _).symm).trans (k ν u e).symm))⟩
    choose χ hχ using this
    have xc : ∀ i, IsNonzeroCoprimeIdeal l (Ideal.span {x i}) := fun i => idealCoprime_iff.2 ⟨by simpa using (x1 i).1, fun q m o => (idealCoprime_iff_notMem_of_isMaximal m).1 (t1 q ((x1 i).2 q m ((Ideal.span_singleton_le_iff_mem _).1 o))).2⟩
    have := pow_card_mul_encard_le (fun i => (xo l T (Ideal.span {x i}), (π (un _ (xc i)).unit).toAdd)) (A := X1 l K Ω) (B := {d | TrivialOffCoprimeMaximal l d ∧ IsTrivialOnRay (l ^ (M + 1)) d}) (fun d => (xf T d).coprod (-χ d))
      (fun d a d' b e => t2 d d' a.1 b.1 (apply_eq_of_xf_eq (AddMonoidHom.ext fun y => by simpa using DFunLike.congr_fun e (y, 0))) fun ν c =>
        (hχ d a.2 ν (un ν c).unit rfl).symm.trans (Eq.trans (by simpa using DFunLike.congr_fun e (0, (π (un ν c).unit).toAdd)) (hχ d' b.2 ν _ rfl)))
      (fun d a i => add_neg_eq_zero.2 ((xf_xo_eq_om fun v m o => .inl ((x1 i).2 v m ((Ideal.span_singleton_le_iff_mem _).1 o))).trans (hχ d a.2 _ _ rfl).symm)) g g1 fun a o => by
        obtain ⟨y, e⟩ := (p2 (∏ i, (un _ (xc i)).unit ^ (a i).val)⁻¹).1 (by
          rw [map_inv, inv_eq_one]; simpa [Prod.snd_sum, ← toAdd_pow, ← toAdd_prod] using congrArg Prod.snd o)
        refine ⟨(g2 a _ rfl).1 T (fun v m s => .inl ((Ti_prod_pow x1 _).2 v m s)) ((xo_span_prod_pow T (fun i => (x1 i).1) _).trans (by simpa [Prod.fst_sum] using congrArg Prod.fst o)), (g2 a _ rfl).2 y.1.out
          ((pow_dvd_pow _ (by have := hl.out.pos; omega)).trans (Ideal.mem_span_singleton.1 (hA.le (Ideal.Quotient.eq.1 ?_))))⟩
        simpa using congrArg Units.val (mul_eq_one_iff_inv_eq.2 e.symm)
    have c2 : Nat.card Q ≤ _ := p3.trans_le ((Nat.card_le_card_of_injective (fun u => ⟨u.1.1, congrArg Units.val u.2⟩) fun a b e => Subtype.ext (Units.ext (congrArg Subtype.val e))).trans c1)
    rw [Fintype.card_fin, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := T), Fintype.card_coe] at this
    refine enat_le_of_pow_mul_le_pow_mul (this.trans ((mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ c2)) _).trans_eq ?_))
    push_cast; ring
  refine le_of_not_gt fun n => ?_
  obtain ⟨t, s, e⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt n)
  have f := (Set.encard_ne_top_iff.1 (e ▸ WithTop.add_ne_top.2 ⟨n.ne_top, ENat.one_ne_top⟩)).to_subtype
  choose M hM using fun d : t => (s d.2).2
  obtain ⟨N, h⟩ := Finite.bddAbove_range M
  exact ((ENat.add_one_le_iff n.ne_top).1 (e.ge.trans ((key (N + 3 * l) le_add_self).trans' (Set.encard_le_encard fun d o => ⟨(s o).1, fun ν a b => hM ⟨d, o⟩ ν a
    ((Nat.cast_dvd_cast (pow_dvd_pow l (by have := h ⟨⟨d, o⟩, rfl⟩; omega))).trans b)⟩)))).false
end ProPGrothendieck.NumberFieldCase₂.H
