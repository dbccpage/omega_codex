import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup IntermediateField
theorem z0_per {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] (y : Ω ≃ₐ[F] Ω) (S : Finset Ω) : ∃ m > 0, ∀ x ∈ S, (y ^ m) x = x := by
  obtain ⟨a, b, o, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (t := {f : S → Ω | ∀ s, f s ∈ (minpoly F s.1).rootSet Ω}) (f := fun (n : ℕ) (s : S) => (y ^ n) s.1) (fun n s =>
    Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩)
    (Set.Finite.pi' fun s : S => (minpoly F s.1).rootSet_finite Ω)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt o
  refine ⟨m + 1, m.succ_pos, fun x h => (y ^ a).injective ?_⟩
  rw [← AlgEquiv.mul_apply, ← pow_add, ← add_assoc]
  exact (congrFun e ⟨x, h⟩).symm
theorem z0_key (kf : KummerCharacterExists₂) (si : ProLInertiaElementsExist) {X : Fd} {c : X.Ω ≃+* X.Ω} {S : Finset X.Ω} (h : ∀ g ∈ Ge X.F, (∀ x ∈ S, g x = x) → ∀ x, c (g x) = g (c x)) {U V x} (v : X.IsTranscendenceBasisValuation U V ![x]) (l : ℕ) [hl : Fact l.Prime] :
    ∃ φ : X.Ω → ℚ_[l], φ x ≠ 0 ∧ ∀ a ≠ 0, (φ a = 0 ↔ V.valuation a = 1) ∧ φ (c a) = (cyclotomicCharacter X.Ω l c : ℤ_[l]) * φ a ∧ (∀ b ≠ 0, φ (a * b) = φ a + φ b) ∧ ∀ n : ℤ, φ (a ^ n) = n * φ a := by
  have : CharZero X.F := charZero_of_injective_algebraMap (algebraMap X.L X.F).injective
  have : IsAlgClosure X.F X.Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨f, k⟩ := kf l X.F X.Ω
  obtain ⟨y, y1, y2⟩ := si X U V 1 _ v l hl.out
  have ge : y 0 ∈ Ge X.F := (_root_.mem_fixingSubgroup_iff _).2 fun z (m : IsAlgebraic X.L z) => sub_eq_zero.1 (by_contra fun n : y 0 z - z ≠ 0 => by
    have a : IsAlgebraic X.L (y 0 z - z)⁻¹ := ((m.algHom ((y 0).restrictScalars X.L).toAlgHom).sub m).inv
    have := (V.valuation_le_one_iff _).2 (v.1 _ (a.tower_top _))
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero V.valuation).2 n))] at this
    exact ((y1 0).1 z (v.1 _ (m.tower_top _))).not_ge this)
  have cy : ∀ g ∈ Ge X.F, FixesPowerRootsOfUnity l g := fun g m n z o => (_root_.mem_fixingSubgroup_iff _).1 m z (IsAlgebraic.of_pow (pow_pos hl.out.pos n) (o ▸ isAlgebraic_one))
  obtain ⟨m, m0, hm⟩ := z0_per (y 0) S
  have c0 := cy _ ge
  let F : X.Ωˣ →* Multiplicative ℚ_[l] := .mk' (fun u => .ofAdd (f (y 0) u)) fun a b => congrArg Multiplicative.ofAdd (k.mul _ _ _ c0 a.ne_zero b.ne_zero)
  refine ⟨f (y 0), mt (k.ker _ _ c0).1 (y1 0).2.2.1, fun a n => ⟨(k.ker _ _ c0).trans (Fin.forall_fin_one.symm.trans (y2 a n)), ?_, fun b => k.mul _ _ _ c0 n, fun i => ?_⟩⟩
  · have := k.cj _ _ c a (cy _ (pow_mem ge m)) (h _ (pow_mem ge m) hm)
    rw [k.pow _ _ _ c0, k.pow _ _ _ c0, mul_left_comm] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 m0.ne') this
  · simpa [F] using congrArg Multiplicative.toAdd (map_zpow F (Units.mk0 a n) i)
theorem z0_of (_hy : RootFixingSubgroupProperties) (kf : KummerCharacterExists₂) (rs : ResidueFieldValueGroupDimension) (si : ProLInertiaElementsExist) (ex : ValuationRefinementAndExistence) : Z0 := by
  intro X c S h
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap X.L X.Ω).injective
  obtain ⟨x, tx⟩ : ∃ x : X.Ω, Transcendental X.L x := (trdeg_ne_zero_iff.1 X.tr).transcendental.elim fun x t => ⟨x, fun a => t (isAlgebraic_iff.2 a)⟩
  have t0 : ∀ {x : X.Ω}, Transcendental X.L x → x ≠ 0 := fun t o => t (o ▸ isAlgebraic_zero)
  have c0 : ∀ {x : X.Ω}, x ≠ 0 → c x ≠ 0 := fun o => (map_ne_zero c).2 o
  obtain ⟨ε, e1, e2⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ((cyclotomicCharacter X.Ω 2 c : ℤ_[2]) : ℚ_[2]) = ε := by
    obtain ⟨U, V, v⟩ := ex.2 X x tx
    obtain ⟨n, n0, b, e⟩ := (rs X U V 1 _ v).2.1 (c x) (c0 (t0 tx))
    simp only [Fin.prod_univ_one, Matrix.cons_val_fin_one] at e
    generalize b 0 = b at e
    have k : ∀ (l : ℕ) [Fact l.Prime], ((n : ℤ) : ℚ_[l]) * (cyclotomicCharacter X.Ω l c : ℤ_[l]) = b := fun l _ => by
      obtain ⟨φ, f0, f⟩ := z0_key kf si h v l
      have a := zpow_ne_zero n (c0 (t0 tx))
      have d := zpow_ne_zero (-b) (t0 tx)
      have := (f _ (mul_ne_zero a d)).1.2 (by rw [map_mul, zpow_natCast, e, ← map_mul, ← zpow_add₀ (t0 tx), add_neg_cancel, zpow_zero, map_one])
      rw [(f _ a).2.2.1 _ d, (f _ (c0 (t0 tx))).2.2.2, (f _ (t0 tx)).2.2.2, (f _ (t0 tx)).2.1, Int.cast_neg] at this
      exact mul_right_cancel₀ f0 (by linear_combination this)
    have d : ∀ l j : ℕ, l.Prime → (l ^ j ∣ n ↔ l ^ j ∣ b.natAbs) := fun l j hl => by
      have := Fact.mk hl
      have := congrArg norm (k l)
      rw [norm_mul, PadicInt.padic_norm_e_of_padicInt, PadicInt.norm_units, mul_one] at this
      rw [← Int.natCast_dvd_natCast, ← Int.natCast_dvd, Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd, ← Padic.norm_int_le_pow_iff_dvd, this]
    have e : n = b.natAbs := Nat.dvd_antisymm ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun l j hl => (d l j hl).1) ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun l j hl => (d l j hl).2)
    have z : ((n : ℤ) : ℚ_[2]) ≠ 0 := by simpa using n0.ne'
    have := k 2
    rcases Int.natAbs_eq_iff.1 e.symm with rfl | rfl
    · exact ⟨1, .inl rfl, mul_left_cancel₀ z (by simpa using this)⟩
    · exact ⟨-1, .inr rfl, mul_left_cancel₀ z (by simpa using this)⟩
  have al : ∀ a ≠ 0, IsAlgebraic X.L (c a * a ^ (-ε)) := fun a n => by_contra fun t => by
    obtain ⟨U, V, v⟩ := ex.2 X _ t
    obtain ⟨φ, f0, f⟩ := z0_key kf si h v 2
    exact f0 (by rw [(f _ (c0 n)).2.2.1 _ (zpow_ne_zero _ n), (f _ n).2.2.2, (f _ n).2.1, e2, Int.cast_neg]; ring)
  have t1 : ∀ {x : X.Ω}, Transcendental X.L x → x + 1 ≠ 0 := fun t o => t (eq_neg_of_add_eq_zero_left o ▸ isAlgebraic_one.neg)
  have cv : ∀ {u w : X.Ω}, IsAlgebraic X.L u → w = u → IsAlgebraic X.L w := fun a e => e ▸ a
  rcases e1 with rfl | rfl
  · simp only [zpow_neg_one] at al
    have k : ∀ x, Transcendental X.L x → c x = x := fun x t => by_contra fun n => t (by
      have a := al x (t0 t)
      have b := al _ (t1 t)
      have := t0 t
      have := t1 t
      have := sub_ne_zero.2 (Ne.symm n)
      refine cv ((isAlgebraic_one.sub b).mul (b.sub a).inv) ?_
      rw [map_add, map_one, show (c x + 1) * (x + 1)⁻¹ - c x * x⁻¹ = (x - c x) / (x * (x + 1)) by field_simp; ring]
      field_simp
      ring)
    refine RingEquiv.ext fun a => by_contra fun n => ?_
    have := k (a + x) fun o => tx (by simpa using o.sub (not_not.1 fun t => n (k a t)))
    rw [map_add, k x tx, add_left_inj] at this
    exact n this
  · simp only [neg_neg, zpow_one] at al
    have a := al x (t0 tx)
    have b : IsAlgebraic X.L (c x + x) := by
      refine cv (((al _ (t1 tx)).sub a).sub isAlgebraic_one) ?_
      rw [map_add, map_one]
      ring
    have d : IsAlgebraic X.L (c x - x) := .of_pow two_pos (cv ((b.pow 2).sub ((isAlgebraic_natCast 4).mul a)) (by push_cast; ring))
    exact (tx (cv ((b.sub d).mul (isAlgebraic_natCast 2).inv) (by push_cast; field_simp; ring))).elim
end ProPGrothendieck.Birational₂
