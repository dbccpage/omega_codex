import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.DivisionAlgebraModel.ModelSteps

open NumberField IsDedekindDomain Polynomial SteinbergForms.Hasse

namespace GeneralLinearForms.JacquetLanglandsSteinberg

theorem sq_root {E : Type} [Field E] [Algebra ℚ E] (g : Gal(E/ℚ)) {x : E} {a : ℕ} (h : x ^ 2 = -a) : g x = x ∨ g x = -x :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, h, map_neg, map_natCast])

theorem frob_root {E : Type} [Field E] [NumberField E] {ℓ a : ℕ} [hl : Fact ℓ.Prime] {σ : Gal(E/ℚ)} (hσ : IsFrobenius ℓ σ) {x : E} (h : x ^ 2 = -a)
    (e : ℓ ≡ 1 [MOD 4 * a]) : σ x = x := by
  refine (sq_root σ h).resolve_right fun hx => ?_
  have o : Odd ℓ := Nat.odd_iff.2 (e.of_dvd ⟨2 * a, by ring⟩)
  have j : legendreSym ℓ (-a) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right _ o, Int.natAbs_neg, Int.natAbs_natCast, e, ← Int.natAbs_natCast a, ← Int.natAbs_neg,
      Int.natAbs_neg, Int.natAbs_natCast, ← show (-(a : ℤ)).natAbs = a by simp]
    simpa using (jacobiSym.mod_right (-a) odd_one).symm
  have d : (ℓ : ℤ) ∣ (-a) ^ (ℓ / 2) - 1 := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (by rw [← j, legendreSym.eq_pow]; simp)
  obtain ⟨m, hm⟩ := d
  obtain ⟨v, hv⟩ := exists_over E ℓ
  let X : 𝓞 E := ⟨x, IsIntegral.of_pow two_pos (by rw [h]; exact (isIntegral_natCast ..).neg)⟩
  have hX : X ^ 2 = -a := Subtype.ext h
  have hm' : (-a : 𝓞 E) ^ (ℓ / 2) - 1 = ℓ * m := by simpa using congrArg (Int.cast : ℤ → 𝓞 E) hm
  have := hσ.mem hv X
  rw [show σ • X = -X from Subtype.ext hx, ← Nat.two_mul_div_two_add_one_of_odd o, pow_succ, pow_mul, hX, eq_add_of_sub_eq hm'] at this
  refine notMem_of_coprime (p := ℓ) (q := 4 * a) (Nat.coprime_of_mul_modEq_one 1 (by simpa using e)) hv ?_
  convert add_mem (v.asIdeal.mul_mem_left (2 * X) this) (v.asIdeal.mul_mem_left (2 * m * X ^ 2) hv) using 1
  push_cast; linear_combination (4 : 𝓞 E) * hX

theorem s_primes (k : Type) [Field k] [NumberField k] : St_primes k := by
  rintro ⟨-, x, y, a, b, ha, hb, hx, hy, top⟩
  have top' : Algebra.adjoin ℚ {x, y} = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z _ => Algebra.IsAlgebraic.isAlgebraic z, top]; rfl
  have ext : ∀ {E : Type} [Field E] [Algebra ℚ E] (f g : k →ₐ[ℚ] E), f x = g x → f y = g y → f = g := fun f g h h' =>
    AlgHom.ext_of_adjoin_eq_top top' (by rintro _ (rfl | rfl) <;> assumption)
  have sp : ∀ {z : k} {c : ℕ}, z ^ 2 = -c → ((minpoly ℚ z).map (algebraMap ℚ k)).Splits := fun {z c} h => by
    have : (X ^ 2 + C (c : ℚ)).map (algebraMap ℚ k) = (X - C z) * (X - C (-z)) := by
      rw [show (X - C z) * (X - C (-z)) = X ^ 2 - C (z ^ 2) by simp; ring, h]; simp
    refine Splits.of_dvd ((Splits.X_sub_C z).mul (Splits.X_sub_C (-z))) (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) ?_
    rw [← this]; exact Polynomial.map_dvd _ (minpoly.dvd _ _ (by simp [h]))
  have : Normal ℚ k := ⟨fun z => IntermediateField.splits_of_mem_adjoin ℚ k (S := {x, y})
    (by rintro _ (rfl | rfl); exacts [⟨Algebra.IsIntegral.isIntegral _, sp hx⟩, ⟨Algebra.IsIntegral.isIntegral _, sp hy⟩]) (top ▸ trivial)⟩
  have c : ∀ (g h : Gal(k/ℚ)) {z : k} {c : ℕ}, z ^ 2 = -c → (g * h) z = (h * g) z := fun g h z c e => by
    rcases sq_root g e with i | i <;> rcases sq_root h e with j | j <;> simp [i, j]
  have : IsAbelianGalois ℚ k := { is_comm.comm g h := AlgEquiv.coe_toAlgHom_injective (ext _ _ (c g h hx) (c g h hy)) }
  refine ⟨this, fun n hn => Set.infinite_of_forall_exists_gt fun N => ?_⟩
  obtain ⟨r, hr, lr, er⟩ := Nat.exists_prime_gt_modEq_one (k := n) (4 * (a * b)) (by omega)
  have := Fact.mk hr
  obtain ⟨E, _, _, _, ζ, _, hζ, -⟩ := exists_cyclotomic k r
  obtain ⟨N', hN⟩ := exists_noInertia E
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
  have co : (4 * (a * b)).Coprime r := (Nat.coprime_of_lt_prime (by positivity) lr hr).symm
  obtain ⟨c, c1, c2⟩ := Nat.chineseRemainder co 1 g.val.val
  obtain ⟨ℓ, hl, pl, el⟩ := Nat.forall_exists_prime_gt_and_modEq (max N N') (q := 4 * (a * b) * r) (a := c) (by have := hr.pos; positivity)
    (.mul_right (c1.gcd_eq.trans (by simp)) (c2.gcd_eq.trans (ZMod.val_coe_unit_coprime g)))
  have := Fact.mk pl
  have e1 := (el.of_mul_right _).trans c1
  have e2 := (el.of_mul_left _).trans c2
  obtain ⟨v, hv⟩ := exists_rat (p := ℓ)
  obtain ⟨σ, hσ⟩ := (hN ℓ (by omega) pl).exists_isFrobenius hv
  have fx : ∀ {z : k} {c : ℕ}, z ^ 2 = -c → c ∣ a * b → σ (algebraMap k E z) = algebraMap k E z := fun h d =>
    frob_root hσ (by rw [← map_pow, h, map_neg, map_natCast]) (e1.of_dvd (mul_dvd_mul_left _ d))
  let τ : Gal(E/k) := { σ with commutes' := fun z => DFunLike.congr_fun (ext (σ.toAlgHom.comp (algebraMap k E).toRatAlgHom) (algebraMap k E).toRatAlgHom
    (fx hx (dvd_mul_right ..)) (fx hy (dvd_mul_left ..))) z }
  have hτ : IsFrobenius ℓ τ := hσ
  have t : hζ.autToPow k τ = g := autToPow_eq hζ (a := ℓ) (by simpa using (ZMod.natCast_eq_natCast_iff ..).2 e2.symm)
    (by simpa using hτ.root (e2.gcd_eq.trans (ZMod.val_coe_unit_coprime g)) hζ.pow_eq_one)
  have og : n ∣ orderOf g := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]; exact (Nat.modEq_iff_dvd' hr.pos).1 er.symm
  obtain ⟨I, -⟩ := exists_inertField (n := n) ((powMonoidHom (orderOf g / n)).comp (hζ.autToPow k)) hτ
    (by simpa [t] using orderOf_pow_orderOf_div (orderOf_pos g).ne' og) fun h => by
      obtain ⟨j, hj⟩ := hg (hζ.autToPow k h)
      exact ⟨j, by simp only [MonoidHom.comp_apply, t, ← hj, map_zpow]⟩
  exact ⟨ℓ, ⟨pl, ⟨I⟩⟩, by omega⟩

end GeneralLinearForms.JacquetLanglandsSteinberg
